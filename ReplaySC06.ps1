param(
  [string]$ProjectRoot = $PSScriptRoot,
  [string]$UpstreamDir = (Join-Path $PSScriptRoot 'SC05Upstream20261225'),
  [string]$LeanProject = $PSScriptRoot
)
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new()
# Original source: https://arxiv.org/src/2612.25653v1/anc
# Check pre-normalization SHA-256, preserve raw source files.
$expected = [ordered]@{
  'HallCode.lean' = '11195b793a4e3070b8443b950985d7215d20cf2185b10428ae61e0f7fb1db6a2'
  'Switches.lean' = '4085fad822883c61ef22f5152dc98083bbbb3e95218df05f6b8cb6ec448a2f40'
  'Fallback.lean' = 'd2f0221d9bcfe81ab63ef8d41eb566b6f673ccacff54614b44d9d7c5e61476f0'
  'Combine.lean' = '9c9f1673bbe00d095c07104f176b4a55c5746da7986ac62a83d691f63c2518ef'
  'TwoSchemes.lean' = '8af627db2753190ec155433d7cd26bc43e5d2f42ee2723b86ee6ec4ed741f817'
  'Unordered.lean' = '999e50bf5d5e0896943dc4e08515ad65b8c15c49ac67447cc813d98c083d2ed2'
}
$all = @()
foreach ($f in $expected.Keys) {
  $p = Join-Path $UpstreamDir $f
  if ((Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash -ne $expected[$f]) {
    throw "Original source hash mismatch: $f"
  }
  # Lean/Mathlib 4.30 to 4.36 compatibility: name substitutions only.
  $all += Get-Content -LiteralPath $p -Encoding utf8 | ForEach-Object {
    $_ -creplace '\bif_pos\b','ite_eq_left' -creplace '\bif_neg\b','ite_eq_right' -creplace '\bdif_pos\b','dite_eq_left' -creplace '\bdif_neg\b','dite_eq_right' -replace 'Mathlib.Data.Prod.Lex','Mathlib.Order.Prod.Lex.Basic'
  }
}
foreach ($f in @('SampleCompression.lean','SampleCompressionCombinatorial.lean','SampleCompressionSideInformation.lean','SampleCompressionCompactness.lean','SampleCompressionFiniteTransport.lean','SampleCompressionUpstreamAdapter.lean','SampleCompressionVCOne.lean','SampleCompressionSeedResearch.lean','SampleCompressionDimensionHalving.lean','SampleCompressionHalvingFinite.lean','SampleCompressionAdaptivePool.lean','SampleCompressionAdaptivePoolObstruction.lean','SampleCompressionHalvingRemainder.lean','SampleCompressionWeakPool.lean','SampleCompressionLocalTrace.lean','SampleCompressionTraceSelector.lean','SampleCompressionVCOneWeakTrace.lean','SampleCompressionSmallSupportWeakTrace.lean','SampleCompressionGreedyWeakTrace.lean','SampleCompressionCertifiedBlocks.lean','SampleCompressionCertifiedStarObstruction.lean','SampleCompressionSparseTrace.lean','SampleCompressionDualFrequency.lean','SampleCompressionWeightedTraceTests.lean','SampleCompressionPullbackTrace.lean','SampleCompressionReplicatedPrimalDualObstruction.lean','SampleCompressionIrredundantTrace.lean','SampleCompressionSelectablePullback.lean','SampleCompressionSmallPool.lean','SampleCompressionSmallBudgetObstruction.lean','SampleCompressionPriorityGap.lean','SampleCompressionProductTrace.lean','SampleCompressionSmallExactGap.lean','SampleCompressionCommonSubseed.lean','SampleCompressionOrientedLearner.lean','SampleCompressionSubseedObstruction.lean','SampleCompressionProperSubseed.lean','SampleCompressionListGap.lean','SampleCompressionSparseLearner.lean','SampleCompressionPairOverlap.lean','SampleCompressionSparseLearnerTight.lean','SampleCompressionLineLikeLearner.lean','SampleCompressionProperEnsemble.lean','SampleCompressionStrongLaw.lean','SampleCompressionMassObstruction.lean','SampleCompressionPriorLaw.lean','SampleCompressionPriorMenu.lean')) {
  $all += Get-Content -LiteralPath (Join-Path $ProjectRoot $f) -Encoding utf8
}
# Concatenate declarations in dependency order, retaining all Mathlib imports.
$imports = ($all | Where-Object {$_ -like 'import Mathlib*'} | Select-Object -Unique) -join [Environment]::NewLine
$body = ($all | Where-Object {$_ -notlike 'import *'}) -join [Environment]::NewLine
Push-Location -LiteralPath $LeanProject
try {
  ($imports + [Environment]::NewLine + $body) | lake env lean --stdin -DwarningAsError=true
  if ($LASTEXITCODE -ne 0) { throw "Lean replay failed with exit $LASTEXITCODE" }
} finally {
  Pop-Location
}
