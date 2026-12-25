# Audit records / 审计记录

- [SC04-pinned](SC04-pinned/) contains the original 166-module verification record, fixed-version provenance, and the local unconditional quadratic adapter log (Lean 4.30.0).
- [SC06/logs](SC06/logs/) contains the newest complete Lean 4.36.0 local replays and historical finite search summaries.
- [SC06/certificates](SC06/certificates/) contains exact finite JSON certificates, independently verified by python experiments/verify_all.py from the repository root.

The files record what was actually checked; earlier logs are retained for provenance. Solver output without an independent certificate is not evidence of a universal mathematical theorem.