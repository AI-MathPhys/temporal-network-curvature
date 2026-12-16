<# Run in PowerShell after creating a read-only DigitalOcean token. No rentals.
   No token is stored in the script, the repository or command history. #>
[CmdletBinding()]
param([switch]$ReadAccount)
$ErrorActionPreference = 'Stop'
$interpreter = Join-Path $PSScriptRoot '.venv/Scripts/python.exe'
Push-Location -LiteralPath (Join-Path $PSScriptRoot 'source')
try {
    $argumentsForCheck = @('-m','experiments.distributed_gossipsub.digitalocean.access')
    if ($ReadAccount) {
        $argumentsForCheck += '--read-account'
    }
    & $interpreter @argumentsForCheck
    if ($LASTEXITCODE -ne 0) { throw 'The account check did not complete.' }
} finally {
    Pop-Location
}
