# Audit records / 审计记录

## 2026-12-26 · SC06

| Check | Scope | Result |
|---|---|---|
| [Layout](../tools/check_layout.py) | All 236 Lean sources, pinned SC04 adapter hash and local links in 37 Markdown files | Passed |
| [Lean replay](SC06/logs/SC06-local-replay.log) | 234 entries in the [replay manifest](../proofs/replay_manifest.json) and six hash-checked SC05 upstream inputs | Exit 0 with warnings treated as errors |
| [Axiom reports](SC06/logs/SC06-local-replay.log) | 626 distinct declarations queried with `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound` occurred |
| [Finite checks](SC06/logs/SC06-certificates.log) | 38 JSON certificates, the six-row priority search, shell separation, local splitting and pentagon tests | Passed |

The replay used Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The two SC04 source files are outside the default replay. The original Lean 4.30.0 verification is recorded separately below. The [asymptotic formula for independent copies](../docs/SC06PowerRate.md) still relies on a written argument in addition to the finite checks.

## Records by stage

- [SC04-pinned](SC04-pinned/) contains the original 166-module verification record, fixed-version provenance, and the local unconditional quadratic adapter log (Lean 4.30.0).
- [SC06/logs](SC06/logs/) contains the newest complete Lean 4.36.0 local replays and historical finite search summaries.
- [SC06/certificates](SC06/certificates/) contains exact finite JSON certificates, independently verified by python experiments/verify_all.py from the repository root.

The files record what was actually checked; earlier logs are retained for provenance. Solver output without an independent certificate is not evidence of a universal mathematical theorem.
