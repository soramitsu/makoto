# Invoke from PowerShell to provision a local provider for this session.
[CmdletBinding()]
param(
    [ValidateSet("x86_64", "aarch64")][string]$Architecture,
    [string]$Python = "python",
    [switch]$Offline,
    [switch]$Check
)
$ErrorActionPreference = "Stop"
if (-not $Architecture) {
    $Architecture = switch ([Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString()) {
        "Arm64" { "aarch64" }
        "X64" { "x86_64" }
        default { throw "Requires Windows x64 or ARM64." }
    }
}
$buildArgs = @("--architecture", $Architecture)
if ($Check) { $buildArgs += "--check" }
$sourceArgs = @()
if ($Offline) { $sourceArgs += "--offline" }
& $Python -B (Join-Path $PSScriptRoot "build.py") @buildArgs @sourceArgs
if ($LASTEXITCODE) { throw "Windows provider build failed" }
& $Python -B (Join-Path $PSScriptRoot "stage.py") @buildArgs
if ($LASTEXITCODE) { throw "Windows bridge staging failed" }
if (-not $Check) {
    & $Python -B (Join-Path $PSScriptRoot "stage.py") @buildArgs --check
    if ($LASTEXITCODE) { throw "Windows bridge reconstruction failed" }
}
$env:MAKOTO_WINDOWS_CRYPTO = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot "..\..\target\windows-crypto\$Architecture")).Path
Write-Host "Using $env:MAKOTO_WINDOWS_CRYPTO for this PowerShell session."
