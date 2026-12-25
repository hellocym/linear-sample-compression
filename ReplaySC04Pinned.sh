#!/usr/bin/env bash
# Reproduce Li v1.0.0 + Zhou--Rong--Lin v1 and the project adapter.
# Third-party sources are downloaded to .sc04-replay, never vendored here.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK="${SC04_WORKDIR:-"$ROOT/.sc04-replay"}"
mkdir -p "$WORK"
WORK="$(cd "$WORK" && pwd)"
AUDIT="$ROOT/proofs/SC04-quadratic/SC04LocalProjectPinned.lean"
LI="$WORK/Entropy-estimates-v1.0.0.zip"
ANC="$WORK/zhou-2612.25653v1-anc"
mkdir -p "$ANC"

fetch_checked() {
  local url="$1" file="$2" expected="$3"
  if [[ ! -f "$file" ]]; then
    curl -fLsS --retry 2 "$url" -o "$file"
  fi
  printf '%s  %s\n' "$expected" "$file" | sha256sum -c -
}

fetch_checked 'https://zenodo.org/api/records/25236907/files/Entropy-estimates-v1.0.0.zip/content' "$LI" 'a3cac690b3a56a1b30d972255b1c456996b4d048a86ab944eb2e325d369cb3d5'
while read -r name hash; do
  fetch_checked "https://arxiv.org/src/2612.25653v1/anc/$name" "$ANC/$name" "$hash"
done <<'HASHES'
CapAudit.lean 09c3e2b6a03e651520d427ba4193380c8970322be2235956ef5eb1c2332f4c68
Combine.lean 9c9f1673bbe00d095c07104f176b4a55c5746da7986ac62a83d691f63c2518ef
Fallback.lean d2f0221d9bcfe81ab63ef8d41eb566b6f673ccacff54614b44d9d7c5e61476f0
HallCode.lean 11195b793a4e3070b8443b950985d7215d20cf2185b10428ae61e0f7fb1db6a2
LengthCap.lean 3722b37ebf17186e78268b62165b7c45110ba39dfe4f4f26afae17e9bf73b363
LengthSensitive.lean 6a2b5642776f9621a5c23e724f58aafad829ee7495e8a0889cc30e056b5ff52d
LiCap.lean 4900f40f8fe689e991e309312b9d870200c722a69ce4e351bf2057bc1f88e86f
README.md 04ec34e9e48297e13c52ebf27a98568754dc05477231e4dfcbda5a1a93823d55
Switches.lean 4085fad822883c61ef22f5152dc98083bbbb3e95218df05f6b8cb6ec448a2f40
Targets.lean 9cb1278462b2094d83a1e15c95b8ce1e7f71d3d96dd0948f109dfb71e6f3010d
TwoSchemes.lean 8af627db2753190ec155433d7cd26bc43e5d2f42ee2723b86ee6ec4ed741f817
Unordered.lean 999e50bf5d5e0896943dc4e08515ad65b8c15c49ac67447cc813d98c083d2ed2
verify.py d56c9de7b5c06b9d96b1a712b03339f3e7e6874393346de62c26ea4b900c9038
HASHES

[[ -f "$AUDIT" ]]
printf '%s  %s\n' '80723745554b75da17071339ba401426ed7b2185473f1ee204b7aeffb714b1ea' "$AUDIT" | sha256sum -c -
if [[ ! -d "$WORK/Entropy-estimates-v1.0.0" ]]; then unzip -q "$LI" -d "$WORK"; fi
cd "$WORK/Entropy-estimates-v1.0.0/lean"
lean --version | tee "$WORK/lean-version.txt"
grep -q 'version 4\.30\.0,' "$WORK/lean-version.txt"
python3 verify.py --checksums

# Download only direct Mathlib imports and their transitive dependencies.
mapfile -t imports < <(grep -hE '^import Mathlib\.' src/*.lean audit/*.lean "$ANC/"*.lean "$AUDIT" | awk '{print $2}' | sort -u)
lake exe cache get "${imports[@]}"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 'c5ea00351c28e24afc9f0f84379aa41082b1188f'

RUNDIR="$(mktemp -d "$WORK/run.XXXXXXXX")"
mkdir -p "$RUNDIR/tmp"
export TMPDIR="$RUNDIR/tmp" JOBS="${JOBS:-4}"
ORIG="$RUNDIR/original-joint-replay.log"
LOCAL="$RUNDIR/local-project-pinned.log"

# The public verifier creates and deletes its own temporary .olean directory.
# Run our adapter as soon as AtMost and Unordered have finished in that directory.
(lake env python3 "$ANC/verify.py" "$LI" 2>&1 | tee "$ORIG") &
job=$!
oleans=''
while kill -0 "$job" 2>/dev/null; do
  if [[ -f "$ORIG" ]] && grep -q '^Checked AtMost$' "$ORIG" && grep -q '^Checked Unordered$' "$ORIG"; then
    oleans="$(find "$TMPDIR" -maxdepth 2 -name AtMost.olean -printf '%h\n' | head -n1)"
    if [[ -n "$oleans" && -s "$oleans/Unordered.olean" ]]; then break; fi
  fi
  sleep 2
done
local_status=1
if [[ -n "$oleans" && -s "$oleans/AtMost.olean" && -s "$oleans/Unordered.olean" ]]; then
  if lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true "$2"' _ "$oleans" "$AUDIT" | tee "$LOCAL"; then
    local_status=0
  fi
fi
wait "$job"
[[ "$local_status" -eq 0 ]]
grep -q 'Verified project replay (166 modules)' "$ORIG"
grep -q 'All three expanded targets accepted.' "$ORIG"
grep -q 'li_quadratic_with_bits.*depends on axioms' "$LOCAL"
grep -q 'li_quadratic_no_bits.*depends on axioms' "$LOCAL"
if grep -q 'sorryAx' "$ORIG" "$LOCAL"; then echo 'Unexpected sorryAx in verification output' >&2; exit 1; fi
printf 'Original joint replay and local unconditional quadratic targets verified.\nLogs: %s\n' "$RUNDIR"
