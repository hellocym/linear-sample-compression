param(
  [string]$ProjectRoot=$PSScriptRoot,
  [string]$LeanProject=$PSScriptRoot
)
$ErrorActionPreference='Stop'
[Console]::OutputEncoding=[System.Text.UTF8Encoding]::new()
$all=@()
foreach($f in @('HallCode.lean','Switches.lean','Fallback.lean','Combine.lean','TwoSchemes.lean','Unordered.lean')) {
  $all += Get-Content -LiteralPath (Join-Path (Join-Path $ProjectRoot 'SC05Upstream20261225') $f) -Encoding utf8 | ForEach-Object { $_ -creplace '\bif_pos\b','ite_eq_left' -creplace '\bif_neg\b','ite_eq_right' -creplace '\bdif_pos\b','dite_eq_left' -creplace '\bdif_neg\b','dite_eq_right' -replace 'Mathlib.Data.Prod.Lex','Mathlib.Order.Prod.Lex.Basic' }
}
$all += Get-Content -LiteralPath (Join-Path $ProjectRoot 'SC04LiOriginal\Entropy-estimates-v1.0.0\lean\src\Compactness.lean') -Encoding utf8 | ForEach-Object { $_ -creplace '\bSampleCompression\b','LiSampleCompression' -creplace '\bif_pos\b','ite_eq_left' -creplace '\bif_neg\b','ite_eq_right' -creplace '\bdif_pos\b','dite_eq_left' -creplace '\bdif_neg\b','dite_eq_right' }
foreach($f in @('SampleCompression.lean','SampleCompressionCombinatorial.lean','SampleCompressionSideInformation.lean','SampleCompressionCompactness.lean','SampleCompressionFiniteTransport.lean','SampleCompressionUpstreamAdapter.lean','SampleCompressionLiAdapterConditional.lean')) {
  $all += Get-Content -LiteralPath (Join-Path $ProjectRoot $f) -Encoding utf8
}
$imports=($all | Where-Object {$_ -like 'import Mathlib*'} | Select-Object -Unique) -join [Environment]::NewLine
$body=($all | Where-Object {$_ -notlike 'import *'}) -join [Environment]::NewLine
Push-Location -LiteralPath $LeanProject
try {
  ($imports+[Environment]::NewLine+$body) | lake env lean --stdin -DwarningAsError=true
  if ($LASTEXITCODE -ne 0) {throw "Lean replay failed with exit $LASTEXITCODE"}
} finally {Pop-Location}
