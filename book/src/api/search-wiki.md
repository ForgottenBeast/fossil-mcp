# search_wiki

Semantic search over the wiki, answered by the repository's sidecar (`GET /v1/search`,
`search.v1`). It returns the best-matching chunk of each page, ranked best first, so an agent
can pick a page and read it with [`read_wiki_page`](./read-wiki-page.md). Read-only,
idempotent, open-world.

The tool shares everything with [`wiki_backlinks`](./wiki-backlinks.md): it exists only when the
same flag group is given, uses the same Zitadel machine-user token (one token cache per
server, one refresh and retry on a 401), the same sidecar origin, TLS rules and
`--backlinks-timeout-ms` deadline. No extra flag. Without the flag group the tool is **absent**
from the catalog. The sidecar must run with `SEARCH_ENABLED=true`; otherwise the route does
not exist and the tool answers `search_disabled`.

## Parameters

| name | type | notes |
|---|---|---|
| `query` | string, required | 1-1000 **bytes** of UTF-8, not blank. 1000 is the sidecar's own bound (`@max_query_bytes` in `FossilTools.Search`), so a query the sidecar would refuse is refused locally and never sent. |
| `limit` | integer, optional | 1-50, default 10 (the sidecar's bounds) |

Unknown fields are rejected. The query is percent-encoded into the request; it is never logged
and never appears in an error.

## Response

```json
{
  "schema_version": "search.v1",
  "repo_id": "notes",
  "status": "current",
  "checked_at": "2026-11-23T12:00:00Z",
  "generation": 17,
  "embedder_fingerprint": "<64 hex>",
  "query_chars": 7,
  "chunks_dropped": 0,
  "results": [
    { "page": "Garden/Compost", "chunk_index": 2, "section": "Moisture",
      "score": 0.6123, "snippet": "start of the chunk text" }
  ]
}
```

- `results` is the sidecar's order (best first), at most one entry per page, at most `limit`.
- `score` is a cosine similarity (higher is better; at most 1.001 in absolute value, to absorb rounding). `snippet` is at most 160
  characters (graphemes; any byte length); `section` is empty or `null` when the chunk has no heading.
- Provenance: the index is semantic (embeddings); `embedder_fingerprint` is the SHA-256 of the
  embedder runtime and index parameters, `generation` the index generation. Two answers with
  the same fingerprint are comparable. `chunks_dropped` counts chunks the embedder rejected as
  too long while indexing: text in them cannot be found.
- `repo_id` is the local `--repo-id`. A sidecar answering for another repository is
  `backlinks_repo_mismatch`.

## Contract enforced by the client

The answer is accepted only if it is a `search.v1` document with `status` `current`, a valid
RFC 3339 `checked_at`, a 64-hex `embedder_fingerprint`, `query_chars` at most 1000, at most
`limit` results, each with a page name of 1-256 bytes, a finite `score` with |score| at most 1.001 and
no per-field cap on `snippet` or `section`: the sidecar cuts snippets to 160 graphemes (unbounded in
bytes) and sends headings whole, so only the 512 KiB body cap bounds them. Anything else, any other
`schema_version` (including a future `search.v2`), malformed JSON, or a body over 512 KiB is
`bad_response`. Fields the client does not know are ignored, so an additive change inside
`search.v1` does not break it.

## Errors

Fixed codes with fixed messages, never including a token, key, path, query or response body:

| code | when |
|---|---|
| `invalid_argument` | query empty, blank or over 1000 bytes; `limit` outside 1-50; sidecar 400 |
| `search_unavailable` | sidecar 503: the message carries the status `updating`, `unavailable` or `overloaded`. Retry shortly. The lexical index must be current and the semantic index built for the same heads and fresh, so this is normal right after a page changes, and also while the embedder is down. |
| `search_disabled` | the server has no backlinks flag group, or the sidecar answers 404 (`SEARCH_ENABLED` off) |
| `backlinks_auth_failed` | 401 after one token refresh, or the issuer refused the grant (operator: key, audience) |
| `backlinks_forbidden` | 403: the machine user is not on the sidecar's allowlist |
| `backlinks_unreachable` | connect/TLS failure or sidecar 5xx other than 503 |
| `timeout` | the call exceeded `--backlinks-timeout-ms` |
| `bad_response` | see the contract above |
| `backlinks_repo_mismatch` | the URL points at another wiki's sidecar |
| `credential_unavailable` | key file unreadable or unsafe |

Fossil's own user database is unrelated to this authentication: Zitadel guards only the sidecar.
