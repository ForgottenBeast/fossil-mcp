//! The `search_wiki` tool against a fake issuer and a fake sidecar.
mod common;
mod fake_http;

use common::{FakeFossil, bound};
use fake_http::{Fake, Reply, Req};
use fossil_mcp::server::types::{ErrorCode, SearchWikiArgs, SearchWikiResponse};
use fossil_mcp::{BacklinksConfig, FossilWiki};
use rmcp::handler::server::wrapper::Parameters;
use serde_json::{Value, json};
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::time::Duration;

const PRIVATE_PEM: &str = include_str!("fixtures/test-rsa-private.pem");
const FP: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

struct Env {
    fossil: FakeFossil,
    issuer: Fake,
    sidecar: Fake,
    key_file: PathBuf,
}

fn hit(i: usize) -> Value {
    json!({"page":format!("Garden/P{i}"),"chunk_index":i,"section":"Moisture",
           "score":0.9 - (i as f64) / 100.0,"snippet":format!("snippet {i}")})
}

fn answer(n: usize) -> Value {
    json!({"schema_version":"search.v1","repo_id":"repo1","status":"current",
           "checked_at":"2026-11-23T12:00:00Z","generation":17,"embedder_fingerprint":FP,
           "query_chars":5,"chunks_dropped":1,
           "results":(0..n).map(hit).collect::<Vec<_>>()})
}

fn env(sidecar: impl Fn(&Req, usize) -> Reply + Send + Sync + 'static) -> Env {
    let fossil = FakeFossil::new();
    let key_file = fossil.dir.path().join("SENTINEL-PATH-key.json");
    std::fs::write(
        &key_file,
        json!({"type":"serviceaccount","keyId":"k1","key":PRIVATE_PEM,"userId":"u1"}).to_string(),
    )
    .unwrap();
    std::fs::set_permissions(&key_file, std::fs::Permissions::from_mode(0o600)).unwrap();
    Env {
        fossil,
        issuer: Fake::start(|_, idx| {
            Reply::json(
                200,
                json!({"access_token": format!("tok{}", idx + 1), "expires_in": 3600}),
            )
        }),
        sidecar: Fake::start(sidecar),
        key_file,
    }
}

async fn wiki(e: &Env, timeout_ms: u64) -> FossilWiki {
    let cfg = BacklinksConfig {
        url: e.sidecar.url(),
        issuer: e.issuer.url(),
        key_file: e.key_file.clone(),
        audience_scopes: vec!["urn:zitadel:iam:org:project:id:42:aud".into()],
        timeout: Duration::from_millis(timeout_ms),
    };
    bound(&e.fossil, move |c| c.backlinks = Some(cfg)).await
}

async fn call(w: &FossilWiki, q: &str, limit: Option<u32>) -> Result<SearchWikiResponse, String> {
    w.search_wiki(Parameters(SearchWikiArgs {
        query: q.into(),
        limit,
    }))
    .await
    .map(|j| j.0)
}

fn code(e: ErrorCode) -> String {
    serde_json::to_value(e)
        .unwrap()
        .as_str()
        .unwrap()
        .to_string()
}

fn assert_code(r: Result<SearchWikiResponse, String>, want: ErrorCode) -> String {
    let err = r.expect_err("must fail");
    assert!(
        err.starts_with(&format!("{}: ", code(want))),
        "want {want:?}, got {err}"
    );
    err
}

#[tokio::test]
async fn returns_ranked_results_with_provenance() {
    let e = env(|_, _| Reply::json(200, answer(3)));
    let w = wiki(&e, 5000).await;
    let r = call(&w, "compost", None).await.unwrap();
    assert_eq!(r.schema_version, "search.v1");
    assert_eq!(r.repo_id, "repo1");
    assert_eq!(r.status, "current");
    assert_eq!(r.generation, 17);
    assert_eq!(r.embedder_fingerprint, FP);
    assert_eq!(r.chunks_dropped, 1);
    assert_eq!(r.checked_at, "2026-11-23T12:00:00Z");
    let pages: Vec<&str> = r.results.iter().map(|h| h.page.as_str()).collect();
    assert_eq!(pages, ["Garden/P0", "Garden/P1", "Garden/P2"]);
    assert_eq!(r.results[1].snippet, "snippet 1");
    assert_eq!(r.results[1].section.as_deref(), Some("Moisture"));
    assert_eq!(r.results[1].chunk_index, 1);
    assert!(r.results[0].score > r.results[2].score);
}

#[tokio::test]
async fn request_shape_encodes_the_query_and_sends_the_bearer() {
    let e = env(|_, _| Reply::json(200, answer(0)));
    let w = wiki(&e, 5000).await;
    call(&w, "compost", None).await.unwrap();
    let q = "a&limit=50 b=c#d+é%";
    call(&w, q, Some(7)).await.unwrap();
    let reqs = e.sidecar.requests();
    assert_eq!(reqs[0].method, "GET");
    assert_eq!(reqs[0].target, "/v1/search?q=compost&limit=10");
    assert_eq!(
        reqs[1].target,
        "/v1/search?q=a%26limit%3D50%20b%3Dc%23d%2B%C3%A9%25&limit=7"
    );
    assert_eq!(reqs[1].header("authorization"), Some("Bearer tok1"));
    assert_eq!(e.issuer.count(), 1, "one token for both calls");
}

#[tokio::test]
async fn invalid_arguments_never_reach_the_network() {
    let e = env(|_, _| Reply::json(200, answer(0)));
    let w = wiki(&e, 5000).await;
    for (q, l) in [
        ("", None),
        ("  \t\n", None),
        (&"a".repeat(1001), None),
        (&"€".repeat(334), None),
        ("ok", Some(0)),
        ("ok", Some(51)),
    ] {
        assert_code(call(&w, q, l).await, ErrorCode::InvalidArgument);
    }
    assert_eq!(e.issuer.count() + e.sidecar.count(), 0);
    // The bounds themselves are accepted.
    call(&w, &"a".repeat(1000), Some(50)).await.unwrap();
}

#[test]
fn unknown_input_fields_are_rejected() {
    for field in ["token", "url", "repo_id", "repo"] {
        let j = format!(r#"{{"query":"q","{field}":"SENTINEL"}}"#);
        let err = serde_json::from_str::<SearchWikiArgs>(&j)
            .unwrap_err()
            .to_string();
        assert!(!err.contains("SENTINEL"), "{err}");
    }
    let a: SearchWikiArgs = serde_json::from_str(r#"{"query":"q"}"#).unwrap();
    assert_eq!(a.limit, None);
}

#[tokio::test]
async fn sidecar_statuses_map_to_fixed_codes() {
    let cases: [(u16, ErrorCode); 6] = [
        (400, ErrorCode::InvalidArgument),
        (403, ErrorCode::BacklinksForbidden),
        (404, ErrorCode::SearchDisabled),
        (500, ErrorCode::BacklinksUnreachable),
        (502, ErrorCode::BacklinksUnreachable),
        (302, ErrorCode::BadResponse),
    ];
    for (status, want) in cases {
        let e = env(move |_, _| Reply::json(status, json!({"error":{"code":"X"}})));
        let w = wiki(&e, 5000).await;
        assert_code(call(&w, "q", None).await, want);
        assert_eq!(e.sidecar.count(), 1, "{status}: no retry");
    }
}

#[tokio::test]
async fn unavailable_index_carries_its_status() {
    for st in ["updating", "unavailable", "overloaded"] {
        let body = json!({"schema_version":"search.v1","repo_id":"repo1","status":st,
            "checked_at":null,"generation":0,"results":[],
            "error":{"code":"SEARCH_UNAVAILABLE"}});
        let e = env(move |_, _| Reply::json(503, body.clone()));
        let w = wiki(&e, 5000).await;
        let err = assert_code(call(&w, "q", None).await, ErrorCode::SearchUnavailable);
        assert!(err.contains(st), "{err}");
    }
    let e = env(|_, _| Reply::json(503, json!({"status":"SENTINEL-STATUS"})));
    let w = wiki(&e, 5000).await;
    let err = assert_code(call(&w, "q", None).await, ErrorCode::SearchUnavailable);
    assert!(!err.contains("SENTINEL"), "{err}");
    // 503 without any body is still the same typed error.
    let e = env(|_, _| Reply::Full {
        status: 503,
        body: Vec::new(),
    });
    let w = wiki(&e, 5000).await;
    assert_code(call(&w, "q", None).await, ErrorCode::SearchUnavailable);
}

#[tokio::test]
async fn rejected_token_is_refreshed_once_then_auth_failed() {
    let e = env(|_, _| Reply::json(401, json!({"error":{"code":"UNAUTHENTICATED"}})));
    let w = wiki(&e, 5000).await;
    assert_code(call(&w, "q", None).await, ErrorCode::BacklinksAuthFailed);
    assert_eq!(e.sidecar.count(), 2, "exactly one retry");
    assert_eq!(e.issuer.count(), 2, "exactly one forced refresh");

    // A refresh that fixes it succeeds.
    let e = env(|r, _| {
        if r.header("authorization") == Some("Bearer tok1") {
            Reply::json(401, json!({}))
        } else {
            Reply::json(200, answer(1))
        }
    });
    let w = wiki(&e, 5000).await;
    assert_eq!(call(&w, "q", None).await.unwrap().results.len(), 1);
}

#[tokio::test]
async fn bad_sidecar_documents_are_bad_response() {
    let mut wrong_version = answer(1);
    wrong_version["schema_version"] = json!("search.v2");
    let mut not_current = answer(1);
    not_current["status"] = json!("updating");
    let mut too_many = answer(3);
    too_many["generation"] = json!(1);
    let mut no_fp = answer(1);
    no_fp
        .as_object_mut()
        .unwrap()
        .remove("embedder_fingerprint");
    let mut bad_hit = answer(1);
    bad_hit["results"][0]["score"] = json!("high");
    for doc in [
        wrong_version,
        not_current,
        no_fp,
        bad_hit,
        json!("string"),
        json!([]),
    ] {
        let e = env(move |_, _| Reply::json(200, doc.clone()));
        let w = wiki(&e, 5000).await;
        assert_code(call(&w, "q", None).await, ErrorCode::BadResponse);
    }
    // More results than the requested limit.
    let e = env(move |_, _| Reply::json(200, too_many.clone()));
    let w = wiki(&e, 5000).await;
    assert_code(call(&w, "q", Some(2)).await, ErrorCode::BadResponse);
    // Malformed JSON.
    let e = env(|_, _| Reply::Full {
        status: 200,
        body: b"{\"schema_version\": \"search.v1\", ".to_vec(),
    });
    let w = wiki(&e, 5000).await;
    assert_code(call(&w, "q", None).await, ErrorCode::BadResponse);
}

#[tokio::test]
async fn repo_id_mismatch_is_surfaced_without_echoing_it() {
    let mut body = answer(1);
    body["repo_id"] = json!("the-other-wiki");
    let e = env(move |_, _| Reply::json(200, body.clone()));
    let w = wiki(&e, 5000).await;
    let err = assert_code(call(&w, "q", None).await, ErrorCode::BacklinksRepoMismatch);
    assert!(!err.contains("the-other-wiki"), "{err}");
}

#[tokio::test]
async fn oversized_body_is_bad_response_well_below_the_backlinks_cap() {
    // 2 MiB is far below the backlinks cap (8 MiB) but over the search cap.
    let e = env(|_, _| Reply::Full {
        status: 200,
        body: vec![b'a'; 2 * 1024 * 1024],
    });
    let w = wiki(&e, 10_000).await;
    assert_code(call(&w, "q", None).await, ErrorCode::BadResponse);
}

#[tokio::test]
async fn slow_body_times_out() {
    let e = env(|_, _| Reply::Stall {
        status: 200,
        stall: Duration::from_secs(5),
    });
    let w = wiki(&e, 1000).await;
    let t = std::time::Instant::now();
    assert_code(call(&w, "q", None).await, ErrorCode::Timeout);
    assert!(t.elapsed() < Duration::from_secs(4), "{:?}", t.elapsed());
}

#[tokio::test]
async fn errors_never_contain_the_query_token_or_key_path() {
    let q = "SENTINEL-QUERY-TEXT";
    for status in [400, 401, 403, 404, 500, 503, 302] {
        let e = env(move |_, _| Reply::json(status, json!({"echo":"SENTINEL-QUERY-TEXT"})));
        let w = wiki(&e, 5000).await;
        let err = call(&w, q, None).await.expect_err("fails");
        for s in [q, "tok1", "SENTINEL-PATH", "BEGIN"] {
            assert!(!err.contains(s), "{status}: {err}");
        }
    }
}

#[tokio::test]
async fn without_the_flag_group_the_call_is_refused_locally() {
    let fossil = FakeFossil::new();
    let w = bound(&fossil, |_| {}).await;
    assert_code(call(&w, "q", None).await, ErrorCode::SearchDisabled);
}

#[tokio::test]
async fn server_shaped_long_snippet_and_heading_pass_through_the_tool() {
    // 160 graphemes of an emoji plus a combining mark (960 bytes) and a
    // 2400-byte heading: legitimate sidecar output (search.ex lines 40, 183, 205).
    let snippet = "😀\u{301}".repeat(160);
    let heading = "Überschrift ".repeat(200);
    let mut body = answer(1);
    body["results"][0]["snippet"] = json!(snippet);
    body["results"][0]["section"] = json!(heading);
    let e = env(move |_, _| Reply::json(200, body.clone()));
    let w = wiki(&e, 5000).await;
    let r = call(&w, "q", None).await.unwrap();
    assert_eq!(r.results[0].snippet, snippet);
    assert_eq!(r.results[0].section.as_deref(), Some(heading.as_str()));
}
