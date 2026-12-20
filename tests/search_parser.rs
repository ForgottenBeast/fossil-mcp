//! `search.v1` parsing and query encoding: pure functions, property tested.
use fossil_mcp::server::backlinks::search::{
    MAX_LIMIT, MAX_QUERY_BYTES, SCHEMA_VERSION, parse_search, search_path, valid_query,
};
use fossil_mcp::server::types::ErrorCode;
use proptest::prelude::*;
use serde_json::{Value, json};

const FP: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn doc(results: Value) -> Value {
    json!({"schema_version":"search.v1","repo_id":"maison","status":"current",
           "checked_at":"2026-11-23T12:00:00Z","generation":17,"embedder_fingerprint":FP,
           "query_chars":23,"chunks_dropped":0,"results":results})
}

fn hit(i: usize) -> Value {
    json!({"page":format!("Garden/P{i}"),"chunk_index":i,"section":"Moisture",
           "score":0.5,"snippet":"some text"})
}

fn bytes(v: &Value) -> Vec<u8> {
    v.to_string().into_bytes()
}

fn is_bad(r: Result<impl std::fmt::Debug, fossil_mcp::server::backlinks::Failure>) -> bool {
    matches!(r, Err(f) if f.code == ErrorCode::BadResponse)
}

#[test]
fn constants_match_the_server_contract() {
    // custom_fossil FossilTools.Search: @max_query_bytes 1_000, @max_limit 50.
    assert_eq!(SCHEMA_VERSION, "search.v1");
    assert_eq!(MAX_QUERY_BYTES, 1000);
    assert_eq!(MAX_LIMIT, 50);
}

#[test]
fn parses_the_documented_example() {
    let d = doc(
        json!([{"page":"Garden/Compost","chunk_index":2,"section":"Moisture",
        "score":0.6123,"snippet":"text"}]),
    );
    let a = parse_search(&bytes(&d), 10).unwrap();
    assert_eq!(a.repo_id, "maison");
    assert_eq!(a.generation, 17);
    assert_eq!(a.embedder_fingerprint, FP);
    assert_eq!(a.query_chars, 23);
    assert_eq!(a.chunks_dropped, 0);
    assert_eq!(a.results.len(), 1);
    let h = &a.results[0];
    assert_eq!(
        (h.page.as_str(), h.chunk_index, h.section.as_deref()),
        ("Garden/Compost", 2, Some("Moisture"))
    );
    assert!((h.score - 0.6123).abs() < 1e-9);
    assert_eq!(h.snippet, "text");
}

#[test]
fn section_may_be_null_or_absent() {
    let mut h = hit(0);
    h["section"] = Value::Null;
    assert!(
        parse_search(&bytes(&doc(json!([h]))), 10).unwrap().results[0]
            .section
            .is_none()
    );
    let mut h = hit(0);
    h.as_object_mut().unwrap().remove("section");
    assert!(parse_search(&bytes(&doc(json!([h]))), 10).is_ok());
}

#[test]
fn unknown_additive_fields_are_ignored() {
    let mut d = doc(json!([hit(0)]));
    d["future"] = json!(1);
    assert!(parse_search(&bytes(&d), 10).is_ok());
}

type Mutation = (&'static str, fn(&mut Value));

#[test]
fn rejects_each_violation() {
    let mut cases: Vec<(&str, Value)> = Vec::new();
    let mut v = doc(json!([]));
    v["schema_version"] = json!("search.v2");
    cases.push(("version", v));
    let mut v = doc(json!([]));
    v["status"] = json!("updating");
    cases.push(("status", v));
    let mut v = doc(json!([]));
    v["checked_at"] = json!("yesterday");
    cases.push(("checked_at", v));
    let mut v = doc(json!([]));
    v["embedder_fingerprint"] = json!("abc");
    cases.push(("fingerprint", v));
    let mut v = doc(json!([]));
    v["repo_id"] = json!("x".repeat(65));
    cases.push(("repo_id", v));
    let mut v = doc(json!([]));
    v["query_chars"] = json!(1001);
    cases.push(("query_chars", v));
    let mut v = doc(json!([]));
    v.as_object_mut().unwrap().remove("generation");
    cases.push(("generation", v));
    cases.push(("too many", doc(json!([hit(0), hit(1), hit(2)]))));
    let mutations: [Mutation; 9] = [
        ("empty page", |h: &mut Value| h["page"] = json!("")),
        ("long page", |h: &mut Value| {
            h["page"] = json!("p".repeat(257))
        }),
        ("score high", |h: &mut Value| h["score"] = json!(1.5)),
        ("score low", |h: &mut Value| h["score"] = json!(-1.5)),
        ("score text", |h: &mut Value| h["score"] = json!("0.5")),
        ("chunk neg", |h: &mut Value| h["chunk_index"] = json!(-1)),
        ("long snippet", |h: &mut Value| {
            h["snippet"] = json!("s".repeat(641))
        }),
        ("long section", |h: &mut Value| {
            h["section"] = json!("s".repeat(513))
        }),
        ("no snippet", |h: &mut Value| {
            h.as_object_mut().unwrap().remove("snippet");
        }),
    ];
    for (name, mutate) in mutations {
        let mut h = hit(0);
        mutate(&mut h);
        cases.push((name, doc(json!([h]))));
    }
    for (name, v) in cases {
        assert!(
            is_bad(parse_search(&bytes(&v), 2)),
            "{name} must be rejected"
        );
    }
    for raw in [&b""[..], b"<html>", b"null", b"[]", b"\"s\"", b"{"] {
        assert!(is_bad(parse_search(raw, 10)), "{raw:?}");
    }
}

#[test]
fn results_beyond_the_requested_limit_are_rejected() {
    let d = doc(json!([hit(0), hit(1)]));
    assert!(parse_search(&bytes(&d), 2).is_ok());
    assert!(is_bad(parse_search(&bytes(&d), 1)));
}

#[test]
fn query_validation_matches_the_server() {
    assert!(valid_query("a"));
    assert!(valid_query(&"a".repeat(1000)));
    assert!(!valid_query(""));
    assert!(!valid_query("   \t\n"));
    assert!(!valid_query(&"a".repeat(1001)));
    // Bytes, not characters: 334 three-byte characters are 1002 bytes.
    assert!(!valid_query(&"€".repeat(334)));
    assert!(valid_query(&"€".repeat(333)));
}

/// Decode `%XX` as the server's `URI.query_decoder` would (`+` is a space).
fn decode(s: &str) -> String {
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'%' => {
                out.push(u8::from_str_radix(&s[i + 1..i + 3], 16).unwrap());
                i += 3;
            }
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            c => {
                out.push(c);
                i += 1;
            }
        }
    }
    String::from_utf8(out).unwrap()
}

#[test]
fn path_encodes_reserved_characters() {
    let p = search_path("a&b=c#d+e é?", 7);
    assert_eq!(p, "/v1/search?q=a%26b%3Dc%23d%2Be%20%C3%A9%3F&limit=7");
}

proptest! {
    #[test]
    fn path_round_trips_any_query(q in ".{1,300}", limit in 1u32..=50) {
        let p = search_path(&q, limit);
        let rest = p.strip_prefix("/v1/search?q=").unwrap();
        let (enc, lim) = rest.rsplit_once("&limit=").unwrap();
        prop_assert_eq!(lim, limit.to_string());
        prop_assert!(enc.bytes().all(|b| b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'.' | b'_' | b'~' | b'%')));
        prop_assert_eq!(decode(enc), q);
        // Exactly two parameters, whatever the query holds.
        prop_assert_eq!(p.matches('&').count(), 1);
        prop_assert_eq!(p.matches('?').count(), 1);
    }

    #[test]
    fn valid_query_is_bytes_in_range_and_not_blank(q in ".{0,400}") {
        let want = !q.is_empty() && q.len() <= 1000 && !q.trim().is_empty();
        prop_assert_eq!(valid_query(&q), want);
    }

    #[test]
    fn parser_never_panics_on_arbitrary_bytes(b in proptest::collection::vec(any::<u8>(), 0..2048), limit in 1u32..=50) {
        let _ = parse_search(&b, limit);
    }

    #[test]
    fn parser_accepts_every_well_formed_document(
        n in 0usize..=50,
        gen_ in any::<u64>(),
        chunks in any::<u32>(),
        score in -1.0f64..=1.0,
        page in "[^\\x00]{1,60}",
        snippet in ".{0,160}",
        section in proptest::option::of(".{0,100}"),
    ) {
        let results: Vec<Value> = (0..n).map(|_| json!({
            "page": page, "chunk_index": chunks, "section": section,
            "score": score, "snippet": snippet})).collect();
        let mut d = doc(Value::Array(results));
        d["generation"] = json!(gen_);
        let a = parse_search(&bytes(&d), 50).unwrap();
        prop_assert_eq!(a.results.len(), n);
        prop_assert_eq!(a.generation, gen_);
        for h in &a.results {
            prop_assert_eq!(&h.page, &page);
            prop_assert_eq!(h.chunk_index, chunks);
            prop_assert_eq!(&h.snippet, &snippet);
            prop_assert_eq!(&h.section, &section);
        }
    }

    #[test]
    fn any_other_schema_version_is_rejected(v in ".{0,20}") {
        prop_assume!(v != "search.v1");
        let mut d = doc(json!([hit(0)]));
        d["schema_version"] = json!(v);
        prop_assert!(is_bad(parse_search(&bytes(&d), 10)));
    }

    #[test]
    fn more_results_than_limit_is_rejected(n in 2usize..=50, extra in 1usize..=10) {
        let limit = (n as u32).min(50);
        let results: Vec<Value> = (0..(n + extra).min(60)).map(hit).collect();
        let d = doc(Value::Array(results.clone()));
        let r = parse_search(&bytes(&d), limit);
        prop_assert_eq!(r.is_err(), results.len() > limit as usize);
    }
}

// The sidecar bounds snippets in GRAPHEMES, not bytes, and does not bound
// headings at all (custom_fossil origin/master, fossil_tools/lib/fossil_tools/
// search.ex: `@snippet_chars 160` line 40, `String.slice(0, @snippet_chars)`
// line 205, `section: r.heading || ""` line 183). A legitimate answer can
// therefore be far over any per-field byte cap; only the body cap bounds it.

#[test]
fn a_160_grapheme_snippet_of_4_byte_characters_with_combining_marks_is_accepted() {
    // "😀" (4 bytes) + U+0301 (2 bytes) is one grapheme of 6 bytes: 960 bytes.
    let snippet = "😀\u{301}".repeat(160);
    assert!(snippet.len() > 640);
    let d = doc(json!([{"page":"P","chunk_index":0,"section":"","score":0.5,"snippet":snippet}]));
    let a = parse_search(&bytes(&d), 10).unwrap();
    assert_eq!(a.results[0].snippet, snippet);
}

#[test]
fn a_zwj_family_snippet_of_160_graphemes_is_accepted() {
    // One family emoji is 25 bytes and one grapheme: 4000 bytes in all.
    let snippet = "👨\u{200d}👩\u{200d}👧\u{200d}👦".repeat(160);
    assert!(snippet.len() > 3000);
    let d = doc(json!([{"page":"P","chunk_index":0,"section":null,"score":0.5,"snippet":snippet}]));
    assert!(parse_search(&bytes(&d), 10).is_ok());
}

#[test]
fn a_long_heading_is_accepted_and_an_empty_section_too() {
    // The sidecar sends "" when a chunk has no heading, and keeps headings whole.
    let heading = format!("# {}", "Überschrift ".repeat(300));
    assert!(heading.len() > 2000);
    let d = doc(json!([
        {"page":"A","chunk_index":0,"section":heading,"score":0.5,"snippet":"s"},
        {"page":"B","chunk_index":1,"section":"","score":0.4,"snippet":""}
    ]));
    let a = parse_search(&bytes(&d), 10).unwrap();
    assert_eq!(a.results[0].section.as_deref(), Some(heading.as_str()));
    assert_eq!(a.results[1].section.as_deref(), Some(""));
}

proptest! {
    #[test]
    fn server_shaped_text_of_any_byte_length_is_accepted(
        snippet in "(\\PC\\p{Mn}{0,8}){0,160}",
        section in "\\PC{0,3000}",
    ) {
        let d = doc(json!([{"page":"P","chunk_index":0,"section":section,
                            "score":0.0,"snippet":snippet}]));
        let a = parse_search(&bytes(&d), 10).unwrap();
        prop_assert_eq!(&a.results[0].snippet, &snippet);
        prop_assert_eq!(a.results[0].section.as_deref(), Some(section.as_str()));
    }
}
