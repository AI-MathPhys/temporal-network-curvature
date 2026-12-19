param([string]$Raw,[string]$Out)
$ErrorActionPreference='Stop'
Add-Type -Path (Join-Path $PSScriptRoot 'Mrt.cs') -CompilerOptions '/optimize+'
$archives=@(Get-ChildItem -LiteralPath $Raw -File -Recurse -Filter 'updates.20250901.*.gz'| Sort-Object Name)
if ($archives.Count -ne 288){throw 'Unexpected RRC00 coverage'}
$dest=New-Item -ItemType Directory -Force -Path (Join-Path $Out 'mrt')
foreach($archive in $archives) {
    [AtlasMrt]::Run($archive.FullName,(Join-Path $dest.FullName ($archive.BaseName+'.bin')))
}
