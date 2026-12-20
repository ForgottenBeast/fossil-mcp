# Changelog

All notable changes to this project are documented here. The project follows
[Semantic Versioning](https://semver.org/). While `0.y.z`, a breaking change bumps MINOR and
everything else PATCH.

## [Unreleased]

## [0.2.0] - 2026-12-20

First release since `0.1.0`: the bind-at-startup contract (breaking, hence MINOR), receipts,
`wiki_backlinks` and `search_wiki`.

### Breaking
- `--repo-id` and `-R` are mandatory; the repository is fixed at startup. The
  `FOSSIL_REPO` environment fallback and the `configure_repository` tool are removed.
- `authenticate_wiki` and the original `search_wiki` are removed (a different `search_wiki` is added below), with all model-facing
  password / api_key / session_token fields and the HTTP client (`reqwest`).
- `write_wiki_page` now takes `{operation_id, page_name, content, mimetype?, publication?}`
  and returns a typed receipt. `skip_sync`, `force_write`, `success` and `sync_status`
  are gone; unknown request fields are rejected.
- `read_wiki_page` returns the page `revision` and exact content (no trailing-newline trim).
- Writes are disabled unless `--allow-local-writes --state-dir` is given; sync needs
  `--allow-repository-sync`.
- Library: `FossilWiki::new(Option<PathBuf>)` is replaced by `FossilWiki::bind(WikiConfig)`.

### Added
- `wiki_backlinks`: read-only, paginated list of the pages that link to a page, served by
  the repository's backlinks sidecar. The tool exists only when the whole flag group is
  given (`--backlinks-url`, `--backlinks-issuer`, `--backlinks-key-file`, at least one
  `--backlinks-audience-scope`; optional `--backlinks-timeout-ms`, default 10000, 1000-60000).
  The sidecar origin and issuer are fixed at startup (https; plain http only for `127.0.0.1`
  and `[::1]`). Authentication is a Zitadel JWT-profile machine-user token: the RSA key is read
  from the key file on every refresh (regular file, no symlink, at most 16 KiB, no access for
  others), the token is cached in memory, a sidecar 401 triggers exactly one refresh and one
  retry, and neither the token, the key nor the path appears in tool output, errors or logs.
  New error codes: `cursor_stale`, `backlinks_unavailable`, `backlinks_forbidden`,
  `backlinks_repo_mismatch`, `backlinks_auth_failed`, `backlinks_unreachable`,
  `credential_unavailable`. The server gains an HTTP client again (`hyper` 1.x over `tokio-rustls` with ring and
  WebPKI roots, no OpenSSL; no redirects, no proxy environment, bodies capped while reading),
  `ring` (RS256 signing of the assertion, so the `rsa` crate and
  RUSTSEC-2023-0071 are not in the lockfile), `rustls-pki-types` (PEM) and `zeroize`.
  The key file is checked once at startup (a missing, unsafe or unparseable file stops the
  server with a pathless message) and still read again on every refresh. Token responses
  with `expires_in` of 60 s or less are `backlinks_auth_failed`. `checked_at` must be a valid
  RFC 3339 timestamp. `timeout` and `bad_response` from the backlinks path carry
  backlinks-specific fixed messages (codes unchanged). The assertion, the form body (the
  same buffer is the request body, no second copy), the `Bearer` header value and token
  response bodies are held in wiping buffers; hyper's own write buffer and the PEM decoder's
  scratch inside `rustls-pki-types` are not reachable and remain an accepted gap. The blocking
  HTTP client no longer panics when called from inside a tokio runtime: it runs on a scoped
  thread there. No HTTP crate in the build can log request bytes: the client
  is hyper without its unstable `tracing` feature and rustls without `logging` (a replaced
  `ureq` wrote raw request bytes, including the bearer, at TRACE through `log`, which a
  downstream `release_max_level_trace` would have turned back on; tests pin the lockfile and
  capture every `log` record and `tracing` event under a release build). The decoded
  private-key DER and the access token are wiped on every exit, including a response whose
  `expires_in` is malformed. The test RSA key under
  `tests/fixtures` is a labelled throwaway.
  Library: `WikiConfig::backlinks: Option<BacklinksConfig>`.
- `search_wiki`: read-only semantic search, a ranked list of pages with `score`, `snippet`,
  `section` and the index provenance (`generation`, `embedder_fingerprint`), answered by the
  sidecar's `GET /v1/search` (`search.v1`; the sidecar needs `SEARCH_ENABLED=true`). Parameters:
  `query` (1-1000 bytes, the sidecar's bound) and `limit` (1-50, default 10). It exists only with
  the `wiki_backlinks` flag group and shares its client: one token cache, one refresh and retry on
  a 401, same TLS, origin and deadline rules; no new flag or dependency. The query is
  percent-encoded and appears in no log or error. The answer is parsed strictly (`schema_version`
  `search.v1` only, `status` `current`, typed fields, at most `limit` results; no per-field size cap
  on `snippet` or `section`, which the sidecar leaves unbounded in bytes) and
  the body is capped at 512 KiB (the backlinks cap stays 8 MiB; the HTTP client takes a cap per
  call). New error codes: `search_unavailable` (503; the message carries `updating`,
  `unavailable` or `overloaded`) and `search_disabled` (sidecar 404, or the tool called without
  the flag group). Book page `api/search-wiki.md`.
- `wiki_operation_status`, `wiki_reconcile_operation`, private receipt journal.
- Bounded subprocess runner; tests with throwaway repositories, fake-fossil fault
  injection, property tests, black-box stdio tests; `doCheck = true` and `checks.slice1`.
- MCP tool annotations: reads and status are read-only; write and reconcile are
  destructive (visible page content is replaced), idempotent and open-world.

### Fixed
- Page content no longer passes through a predictable shared `/tmp` file.
- Sync is no longer reported as success when fossil exits 0 against an unreachable or
  wrong-project peer.

- Receipts are bound to the repository, not only the alias: each journal record keeps
  the Fossil project code and canonical path and is replayed or reconciled only against
  that repository (`journal_repository_mismatch` otherwise). Replay, status and
  every reconcile also verify the recorded artifact exists in the bound repository, so a
  restore from an older snapshot yields `journal_repository_mismatch`, never `committed`.
  The state-directory `LOCK` serialises writers sharing that directory only; it does
  not coordinate two processes using different state directories on one repository.
- Publication reconcile combines the retry with the prior receipt: an inconclusive retry
  (no remote, zero round trips, spawn failure) keeps `unknown`; only a confirmed sync
  resolves it. Remote presence of the artifact is not checked.
- The committed revision is attributed by content among every revision of the page
  created after a blob-id baseline read just before the commit (neither `fossil wiki
  create` nor `commit` prints the new artifact id on 2.27 or 2.28): the single one whose
  wiki body equals the written bytes wins, provided every candidate was read and parsed.
  A candidate whose read fails (nonzero exit, timeout, output cap) or whose W card does
  not parse gives `revision_unresolved`, never a skip, as do zero or several matches
  (including a same-bytes writer racing our commit). Another writer's revision can be
  returned only if it is the sole readable same-bytes revision after the baseline, and
  only if blob ids stay monotonic (a purge or restore mid-write can break that). No baseline means no commit (`preflight_failed`).
- Every `fossil` child runs in its own process group and the whole group is killed when the
  call ends (exit, deadline, output overflow, cancellation), so forked descendants no longer
  outlive it. The leader is watched through a pidfd and reaped only after the group was
  signalled, so a recycled pid is never signalled (Linux 5.3+).

### Security
- Child output, paths and content never reach tool errors.
- Revision attribution runs one constant SQL query; page names are never interpolated into
  SQL (the page is matched in Rust against the hex-decoded tag name).

### Documentation
- `CLAUDE.md` documents the receipt API instead of `skip_sync` / `force_write`.
- TLA+ reports are retired; `TLA_SPECIFICATION.md` carries the invariant-to-test table.

### Known gaps
- No lost-update protection (revision is observed, not enforced); remote authority is a
  separate gate. Search results are only as fresh as the sidecar's semantic index: right after a
  page changes `search_wiki` answers `search_unavailable` until it is rebuilt.
