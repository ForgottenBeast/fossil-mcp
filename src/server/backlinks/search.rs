//! The `search.v1` side of the sidecar: query bounds, request path and a
//! strict parser for the answer. Pure functions, no I/O.
//!
//! The bounds mirror `FossilTools.Search` in the sidecar (custom_fossil,
//! `fossil_tools/lib/fossil_tools/search.ex`): `@max_query_bytes 1_000`,
//! `@max_limit 50`, default limit 10, snippets of at most 160 characters.
//! The request is refused here when the sidecar would refuse it, so a
//! rejected query never leaves the process.
//!
//! `section` and `snippet` have no per-field size cap on purpose: the sidecar
//! cuts a snippet to 160 graphemes (`@snippet_chars`, search.ex line 40, applied
//! by `String.slice` at line 205), which is unbounded in bytes, and sends a
//! heading whole and uncapped (`section: r.heading || ""`, line 183). Memory
//! is bounded by [`MAX_SEARCH_RESPONSE_BYTES`] alone.
//!
//! Parsing is strict about everything this client reads (version, status,
//! types, sizes, ranges, result count) and ignores fields it does not know,
//! so an additive change inside `search.v1` does not break callers.

use super::{Failure, is_rfc3339, percent_encode};
use crate::server::types::{ErrorCode, MAX_PAGE_NAME_BYTES, WikiSearchHit};
use serde::Deserialize;

/// The only schema this client understands.
pub const SCHEMA_VERSION: &str = "search.v1";
/// Longest accepted query in bytes (the sidecar's `@max_query_bytes`).
pub const MAX_QUERY_BYTES: usize = 1000;
/// Largest `limit` (the sidecar's `@max_limit`).
pub const MAX_LIMIT: u32 = 50;
/// `limit` when the caller gives none (the sidecar's default).
pub const DEFAULT_LIMIT: u32 = 10;
/// Largest accepted search response. 50 results of at most ~1.4 KiB of
/// fields each are far below it; anything bigger is not a `search.v1` answer.
pub const MAX_SEARCH_RESPONSE_BYTES: usize = 512 * 1024;
/// Scores are cosine similarities of normalised vectors; the slack absorbs
/// float rounding on the sidecar.
const SCORE_SLACK: f64 = 1e-3;

/// A validated `search.v1` answer.
#[derive(Debug, Clone, PartialEq)]
pub struct SearchAnswer {
    /// The sidecar's repository id.
    pub repo_id: String,
    /// Sidecar-side check time (RFC 3339).
    pub checked_at: String,
    /// Semantic index generation.
    pub generation: u64,
    /// SHA-256 hex of the embedder runtime and index parameters.
    pub embedder_fingerprint: String,
    /// Characters in the query as the sidecar counted them.
    pub query_chars: u64,
    /// Chunks the embedder rejected while indexing.
    pub chunks_dropped: u64,
    /// Best chunk per page, best first.
    pub results: Vec<WikiSearchHit>,
}

/// Whether the sidecar would accept `q`: 1 to [`MAX_QUERY_BYTES`] bytes and
/// not blank. (`&str` is already valid UTF-8.)
pub fn valid_query(q: &str) -> bool {
    q.len() <= MAX_QUERY_BYTES && !q.trim().is_empty()
}

/// Request target for a validated query: the query is percent-encoded, so
/// no byte of it can add, end or rename a parameter.
pub fn search_path(q: &str, limit: u32) -> String {
    format!("/v1/search?q={}&limit={limit}", percent_encode(q))
}

#[derive(Deserialize)]
struct Wire {
    schema_version: String,
    repo_id: String,
    status: String,
    checked_at: String,
    generation: u64,
    embedder_fingerprint: String,
    query_chars: u64,
    chunks_dropped: u64,
    results: Vec<WireHit>,
}

#[derive(Deserialize)]
struct WireHit {
    page: String,
    chunk_index: u32,
    #[serde(default)]
    section: Option<String>,
    score: f64,
    snippet: String,
}

/// Parse and validate a 200 body requested with `limit`.
///
/// Every violation is [`ErrorCode::BadResponse`]; nothing from the body is
/// carried into the error.
pub fn parse_search(body: &[u8], limit: u32) -> Result<SearchAnswer, Failure> {
    let bad = || Failure::from(ErrorCode::BadResponse);
    let w: Wire = serde_json::from_slice(body).map_err(|_| bad())?;
    if w.schema_version != SCHEMA_VERSION
        || w.status != "current"
        || w.checked_at.len() > 64
        || !is_rfc3339(&w.checked_at)
        || w.repo_id.len() > 64
        || w.embedder_fingerprint.len() != 64
        || !w
            .embedder_fingerprint
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
        || w.query_chars > MAX_QUERY_BYTES as u64
        || w.results.len() > limit as usize
        || w.results.iter().any(|h| !valid_hit(h))
    {
        return Err(bad());
    }
    Ok(SearchAnswer {
        repo_id: w.repo_id,
        checked_at: w.checked_at,
        generation: w.generation,
        embedder_fingerprint: w.embedder_fingerprint,
        query_chars: w.query_chars,
        chunks_dropped: w.chunks_dropped,
        results: w
            .results
            .into_iter()
            .map(|h| WikiSearchHit {
                page: h.page,
                chunk_index: h.chunk_index,
                section: h.section,
                score: h.score,
                snippet: h.snippet,
            })
            .collect(),
    })
}

fn valid_hit(h: &WireHit) -> bool {
    !h.page.is_empty()
        && h.page.len() <= MAX_PAGE_NAME_BYTES
        && h.score.is_finite()
        && h.score.abs() <= 1.0 + SCORE_SLACK
}
