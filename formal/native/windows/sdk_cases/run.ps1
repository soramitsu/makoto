#requires -Version 7.4
# Use byte-preserving redirection for the generated C probes.
[CmdletBinding()]
param(
    [Parameter(Mandatory)] [ValidateSet('x86_64','aarch64')] [string] $Architecture,
    [string] $Clang = 'C:/Program Files/LLVM/bin/clang.exe',
    [string] $Kamotsu = $env:KAMOTSU
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$root = (Resolve-Path "$PSScriptRoot/../../../..").Path
if (!$Kamotsu) { $Kamotsu = "$root/target/makoto/bin/kamotsu.exe" }
$src = "$root/crates/makoto-cgen/src"
$windows = "$src/recipe/windows"
$Clang = (Resolve-Path -LiteralPath $Clang).Path

function Invoke-Probe([string] $Side) {
    & $bin $Side $windows $PSScriptRoot > "$work/$Side.c"
    $info = [Diagnostics.ProcessStartInfo]::new($Clang)
    $info.UseShellExecute = $false
    foreach ($name in 'CPATH','C_INCLUDE_PATH','INCLUDE') {
        [void] $info.Environment.Remove($name)
    }
    $options = @('--no-default-config', "--target=$Architecture-pc-windows-msvc",
        '-std=c11', '-x', 'c', "$work/$Side.c", '-S', '-emit-llvm', '-o', "$work/$Side.ll")
    if ($Side -eq 'local') {
        $options += @('-ffreestanding', '-nostdinc', '-I', "$windows/include",
            '-I', $windows, '-I', $src)
    }
    foreach ($option in $options) { $info.ArgumentList.Add($option) }
    $proc = [Diagnostics.Process]::Start($info)
    try {
        if (!$proc.WaitForExit(120000)) { $proc.Kill($true); throw "Timed out compiling $Side probe" }
        if ($proc.ExitCode -ne 0) { throw "Clang rejected the $Side probe" }
    } finally { $proc.Dispose() }
}

$work = [IO.Directory]::CreateTempSubdirectory('sdk-').FullName
try {
    Copy-Item "$PSScriptRoot/src" -Destination $work -Recurse
    Copy-Item "$PSScriptRoot/Kamotsu.toml" -Destination $work
    & $Kamotsu --package $work build
    $bin = "$work/target/debug/sdk_cases"
    if ($IsWindows) { $bin += '.exe' }
    & $bin policy $windows
    Invoke-Probe local
    Invoke-Probe sdk
    & $bin compare $windows $PSScriptRoot $Architecture "$work/local.ll" "$work/sdk.ll"
} finally { Remove-Item -LiteralPath $work -Recurse -Force }
