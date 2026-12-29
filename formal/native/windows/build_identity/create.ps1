#requires -Version 7.4
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [ValidateSet('x86_64','aarch64')] [string] $Architecture,
    [Parameter(Mandatory)] [string] $Directory,
    [string] $Kamotsu = $env:KAMOTSU
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
if (!$Kamotsu) { $Kamotsu = 'kamotsu' }
$work = [IO.Directory]::CreateTempSubdirectory('windows-manifest-').FullName
try {
    Copy-Item "$PSScriptRoot/src" -Destination $work -Recurse
    Copy-Item "$PSScriptRoot/Kamotsu.toml" -Destination $work
    & $Kamotsu --package $work build
    $bin = "$work/target/debug/build_identity"
    if ($IsWindows) { $bin += '.exe' }
    & $bin create $Architecture $Directory > $null
} finally {
    Remove-Item -LiteralPath $work -Recurse -Force
}
