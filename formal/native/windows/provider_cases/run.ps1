#requires -Version 7.4
# Native redirection must preserve the provider's exact source bytes.
[CmdletBinding(DefaultParameterSetName='Windows')]
param(
    [Parameter(Mandatory, ParameterSetName='Windows')]
    [ValidateSet('x86_64','aarch64')] [string] $Architecture,
    [Parameter(ParameterSetName='Windows')]
    [string] $Clang = 'C:/Program Files/LLVM/bin/clang.exe',
    [Parameter(Mandatory, ParameterSetName='Sources')] [switch] $SourceOnly,
    [string] $Kamotsu = 'target/makoto/bin/kamotsu.exe',
    [string] $Archive
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$models = Split-Path $PSScriptRoot
$root = (Resolve-Path "$models/../../..").Path
$src = "$root/crates/makoto-cgen/src"
$windows = "$src/recipe/windows"
$pin = (Get-Content -LiteralPath "$windows/providers.json" -Raw | ConvertFrom-Json).openssl
if (!$Archive) { $Archive = "$root/target/windows-crypto/sources/" + (Split-Path $pin.url -Leaf) }
if (!$SourceOnly) {
    $machine = @{ x86_64 = 'x64'; aarch64 = 'arm64' }[$Architecture]
    if (!$IsWindows -or [Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString() -ne $machine) {
        throw "Expected native Windows $Architecture"
    }
    $Clang = (Resolve-Path -LiteralPath $Clang).Path
    $link = Join-Path (Split-Path $Clang) 'lld-link.exe'
}
function Invoke-ProbeTool([string] $Program, [string[]] $Arguments) {
    $info = [Diagnostics.ProcessStartInfo]::new($Program)
    $info.UseShellExecute = $false
    $info.WorkingDirectory = $work
    foreach ($item in $Arguments) { $info.ArgumentList.Add($item) }
    $proc = [Diagnostics.Process]::Start($info)
    try {
        if (!$proc.WaitForExit(30000)) { $proc.Kill($true); throw "$Program timed out" }
        if ($proc.ExitCode -ne 0) { throw "$Program exited with status $($proc.ExitCode)" }
    } finally { $proc.Dispose() }
}

$work = [IO.Directory]::CreateTempSubdirectory('provider-').FullName
try {
    Copy-Item -LiteralPath $Archive -Destination "$work/provider.tar.gz"
    if ((Get-FileHash "$work/provider.tar.gz" -Algorithm SHA256).Hash -ne $pin.sha256) {
        throw 'Wrong OpenSSL archive'
    }
    Copy-Item "$PSScriptRoot/src" -Destination $work -Recurse
    Copy-Item "$PSScriptRoot/Kamotsu.toml" -Destination $work
    & $Kamotsu --package $work build
    $bin = "$work/target/debug/provider_cases"
    if ($IsWindows) { $bin += '.exe' }
    $prefix = "openssl-$($pin.version)"
    tar -xzOf "$work/provider.tar.gz" "$prefix/crypto/chacha/chacha_enc.c" > "$work/chacha.c"
    tar -xzOf "$work/provider.tar.gz" "$prefix/providers/implementations/kdfs/argon2.c" > "$work/argon.c"
    & $bin rounds "$work/chacha.c" "$models/ChaCha.lean" "$src/host_crypto.c"
    & $bin probe "$work/argon.c" "$models/Argon2.lean" "$src/host_crypto.c" "$models/argon2_probe.c" > "$work/test.c"
    if ($SourceOnly) { Write-Host 'Generated the Argon2 probe without running it.'; return }

    Invoke-ProbeTool $Clang @('--no-default-config', "--target=$Architecture-pc-windows-msvc",
        '-O3', '-std=c11', '-ffreestanding', '-nostdinc', '-I', "$windows/include",
        '-Wall', '-Wextra', '-Werror', '-c', 'test.c', '-o', 'test.obj')
    Invoke-ProbeTool $link @('/lib', "/machine:$machine", "/def:$windows/kernel32.def", '/out:kernel32.lib')
    Invoke-ProbeTool $link @("/machine:$machine", '/nodefaultlib', '/entry:probe',
        '/subsystem:console', '/WX', '/out:probe.exe', 'test.obj', 'kernel32.lib')
    Invoke-ProbeTool "$work/probe.exe" @()
    Write-Host "$Architecture Argon2 matched 144 cost cases and 36 permutations"
} finally {
    Remove-Item -LiteralPath $work -Recurse -Force
}
