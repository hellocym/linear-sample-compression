#!/usr/bin/env python3
"""Replay all standalone local theorems under Lean 4.36.0."""
import argparse
import pathlib
import re
import subprocess
from fetch_upstream import SHA256, verified

ROOT = pathlib.Path(__file__).resolve().parent
FILES = [
    "SampleCompression.lean",
    "SampleCompressionAudit.lean",
    "SampleCompressionCombinatorial.lean",
    "SampleCompressionSideInformation.lean",
    "SampleCompressionSideInformationPartial.lean",
    "SampleCompressionCompactness.lean",
    "SampleCompressionFiniteTransport.lean",
    "SampleCompressionUpstreamAdapter.lean",
    "SampleCompressionVCOne.lean",
    "SampleCompressionSeedResearch.lean",
    "SampleCompressionDimensionHalving.lean",
    "SampleCompressionHalvingFinite.lean",
    "SampleCompressionAdaptivePool.lean",
    "SampleCompressionAdaptivePoolObstruction.lean",
    "SampleCompressionHalvingRemainder.lean",
    "SampleCompressionWeakPool.lean",
    "SampleCompressionLocalTrace.lean",
    "SampleCompressionTraceSelector.lean",
    "SampleCompressionVCOneWeakTrace.lean",
    "SampleCompressionSmallSupportWeakTrace.lean",
    "SampleCompressionGreedyWeakTrace.lean",
    "SampleCompressionCertifiedBlocks.lean",
    "SampleCompressionCertifiedStarObstruction.lean",
    "SampleCompressionSparseTrace.lean",
    "SampleCompressionDualFrequency.lean",
    "SampleCompressionWeightedTraceTests.lean",
    "SampleCompressionPullbackTrace.lean",
    "SampleCompressionReplicatedPrimalDualObstruction.lean",
    "SampleCompressionIrredundantTrace.lean",
    "SampleCompressionSelectablePullback.lean",
    "SampleCompressionSmallPool.lean",
    "SampleCompressionSmallBudgetObstruction.lean",
    "SampleCompressionPriorityGap.lean",
    "SampleCompressionProductTrace.lean",
    "SampleCompressionSmallExactGap.lean",
    "SampleCompressionCommonSubseed.lean",
    "SampleCompressionOrientedLearner.lean",
    "SampleCompressionSubseedObstruction.lean",
    "SampleCompressionProperSubseed.lean",
    "SampleCompressionListGap.lean",
    "SampleCompressionSparseLearner.lean",
    "SampleCompressionPairOverlap.lean",
    "SampleCompressionSparseLearnerTight.lean",
    "SampleCompressionLineLikeLearner.lean",
    "SampleCompressionProperEnsemble.lean",
    "SampleCompressionStrongLaw.lean",
    "SampleCompressionMassObstruction.lean",
    "SampleCompressionPriorLaw.lean",
    "SampleCompressionPriorMenu.lean",
]
RENAMES = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
           "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right"}

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--lean-project", type=pathlib.Path, default=ROOT)
    p.add_argument("--upstream-dir", type=pathlib.Path, default=ROOT / "SC05Upstream20261225")
    args = p.parse_args()
    lines = []
    for name, digest in SHA256.items():
        path = args.upstream_dir / name
        verified(path, digest)
        source = path.read_text(encoding="utf-8")
        for old, new in RENAMES.items():
            source = re.sub(r"\b" + old + r"\b", new, source)
        source = source.replace("Mathlib.Data.Prod.Lex", "Mathlib.Order.Prod.Lex.Basic")
        lines.extend(source.splitlines())
    for name in FILES:
        lines.extend((ROOT / name).read_text(encoding="utf-8").splitlines())
    imports = list(dict.fromkeys(line for line in lines if line.startswith("import Mathlib")))
    body = [line for line in lines if not line.startswith("import ")]
    combined = "\n".join(imports + body) + "\n"
    completed = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=combined.encode("utf-8"), cwd=args.lean_project, check=False)
    raise SystemExit(completed.returncode)

if __name__ == "__main__":
    main()

