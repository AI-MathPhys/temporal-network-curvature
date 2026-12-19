param([string]$Kind,[string]$Raw,[string]$Out)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Decode.cs') -CompilerOptions '/optimize+'
$match=if ($Kind -eq 'mawi') {'202409011400.pcap.gz'} else {'12302019.NASDAQ_ITCH50.gz'}
$inputFiles=@(Get-ChildItem -LiteralPath $Raw -Recurse -File -Filter $match)
if ($inputFiles.Count -ne 1) {throw "Expected a unique source $match"}
$target=Join-Path (Resolve-Path $Out).Path "$Kind.bin"
if (!(Test-Path -LiteralPath $target)) {[AtlasDecoder]::Decode($Kind,$inputFiles[0].FullName,$target)}
Get-Content -LiteralPath "$target.json"
