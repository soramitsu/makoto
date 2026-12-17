#Requires -Version 5.1
# Use the SHA-256 from the trusted build summary, independently of the ZIP.
[CmdletBinding(DefaultParameterSetName = 'Local')]
param(
    [Parameter(Mandatory, ParameterSetName = 'Local')]
    [ValidateNotNullOrEmpty()][string]$FromDir,
    [Parameter(Mandatory, ParameterSetName = 'Remote')]
    [uri]$Uri,
    [Parameter(Mandatory)]
    [ValidatePattern('\A[0-9A-Fa-f]{64}\z')][string]$Sha256,
    [string]$Prefix = (Join-Path $env:LOCALAPPDATA 'Makoto')
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
if ($env:OS -ne 'Windows_NT') { throw 'Run this installer on Windows.' }
switch ([Runtime.InteropServices.RuntimeInformation]::OSArchitecture.ToString()) {
    'X64'   { $cpu = 'x86_64'; $machine = 0x8664 }
    'Arm64' { $cpu = 'aarch64'; $machine = 0xaa64 }
    default { throw 'Makoto requires x64 or ARM64 Windows.' }
}
$target = "$cpu-pc-windows-msvc"
$archive = "makoto-$target.zip"
if ($Uri -and (!$Uri.IsAbsoluteUri -or $Uri.Scheme -ne 'https' -or $Uri.UserInfo)) {
    throw 'Supply a direct HTTPS download URL without credentials.'
}

function Get-StreamDigest([IO.Stream]$Stream) {
    $sha = [Security.Cryptography.SHA256]::Create()
    try { return [BitConverter]::ToString($sha.ComputeHash($Stream)).Replace('-', '') }
    finally { $sha.Dispose() }
}

function Get-ToolDigest([string]$Path) {
    $stream = [IO.File]::OpenRead($Path)
    try { return Get-StreamDigest $stream }
    finally { $stream.Dispose() }
}

function Assert-NativeMachine([string]$Path) {
    $reader = [IO.BinaryReader]::new([IO.File]::OpenRead($Path))
    try {
        if ($reader.ReadUInt16() -ne 0x5a4d) { throw "Missing DOS header in $Path" }
        $reader.BaseStream.Position = 0x3c
        $reader.BaseStream.Position = $reader.ReadUInt32()
        if ($reader.ReadUInt32() -ne 0x4550 -or $reader.ReadUInt16() -ne $machine) {
            throw "Expected a native $cpu executable in $Path"
        }
    } finally { $reader.Dispose() }
}

function Expand-Toolchain([string]$Path, [string]$Destination) {
    Add-Type -AssemblyName System.IO.Compression
    $stream = [IO.File]::OpenRead($Path)
    try {
        if ((Get-StreamDigest $stream) -ne $Sha256) {
            throw 'Makoto archive SHA-256 mismatch.'
        }
        # Hash and unpack the same open file. Never use an archive-supplied
        # pathname or apply archive attributes, links or permissions.
        $stream.Position = 0
        $zip = [IO.Compression.ZipArchive]::new($stream, [IO.Compression.ZipArchiveMode]::Read)
        try {
            $files = 'LICENSE', 'bin/kamotsu.exe', 'bin/makotoc.exe'
            if ($zip.Entries.Count -ne $files.Count) { throw 'Unexpected archive contents.' }
            [IO.Directory]::CreateDirectory((Join-Path $Destination 'bin')) | Out-Null
            foreach ($name in $files) {
                $entry = $zip.GetEntry($name)
                if (!$entry -or $entry.Length -le 0 -or $entry.Length -gt 128MB -or
                    (($entry.ExternalAttributes -shr 16) -band 0xf000) -ne 0x8000) {
                    throw "Missing or invalid archive member $name"
                }
                $path = Join-Path $Destination $name
                $file = [IO.File]::Open($path, [IO.FileMode]::CreateNew)
                try {
                    $inputStream = $entry.Open()
                    try {
                        $buffer = [byte[]]::new(65536)
                        while (($n = $inputStream.Read($buffer, 0, $buffer.Length)) -gt 0) {
                            if ($file.Length + $n -gt $entry.Length) { throw "Oversized $name" }
                            $file.Write($buffer, 0, $n)
                        }
                        if ($file.Length -ne $entry.Length) { throw "Truncated $name" }
                    } finally { $inputStream.Dispose() }
                } finally { $file.Dispose() }
                if ($name.EndsWith('.exe')) { Assert-NativeMachine $path }
            }
        } finally { $zip.Dispose() }
    } finally { $stream.Dispose() }
}

function Test-CompilerProofs([string]$Bin) {
    # Windows PowerShell represents redirected stderr as error records.
    $ErrorActionPreference = 'Continue'
    $kamotsu = Join-Path $Bin 'kamotsu.exe'
    $makotoc = Join-Path $Bin 'makotoc.exe'
    & $kamotsu new probe | Out-Null
    if ($LASTEXITCODE -ne 0) { throw 'Cannot create a Makoto package.' }
    $main = Join-Path $stage 'probe/src/main.mkt'
    foreach ($valid in $true, $false) {
        $source = if ($valid) { 'fn main() { assert 1 == 1; }' }
                  else { 'fn value() -> u8 ensures result == 1 { 2 } fn main() {}' }
        [IO.File]::WriteAllText($main, $source)
        foreach ($tool in $kamotsu, $makotoc) {
            $arguments = if ($tool -eq $kamotsu) { '--package', 'probe', 'check' }
                         else { 'check', 'probe' }
            $log = & $tool @arguments 2>&1
            if ($valid -and $LASTEXITCODE -ne 0) { throw "$tool rejected a valid proof. $log" }
            if (!$valid -and ($LASTEXITCODE -ne 1 -or "$log" -notmatch 'error\[K0201\]')) {
                throw "$tool did not enforce the false contract. $log"
            }
        }
    }
}

# Keep each generation separate. Publishing is a single same-volume rename.
$root = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Prefix)
$root = [IO.Directory]::CreateDirectory($root).FullName.TrimEnd('\')
if ($root.Contains(';') -or $root.Length -le 2) { throw 'Choose a non-root install directory without semicolons.' }
$stage = Join-Path $root ('.install-' + [guid]::NewGuid().ToString('N'))
$slot = Join-Path $root "$target-$($Sha256.ToLowerInvariant())"
$package = Join-Path $stage 'package'
[IO.Directory]::CreateDirectory($stage) | Out-Null
try {
    if ($Uri) {
        $download = Join-Path $stage $archive
        Invoke-WebRequest -UseBasicParsing -Uri $Uri -OutFile $download -MaximumRedirection 0
    } else {
        $download = (Get-Item -LiteralPath (Join-Path $FromDir $archive)).FullName
    }
    Expand-Toolchain $download $package
    Push-Location -LiteralPath $stage
    try { Test-CompilerProofs (Join-Path $package 'bin') }
    finally { Pop-Location }

    if (Test-Path -LiteralPath $slot) {
        # Never run an unverified previous installation, or merge new files into it.
        foreach ($name in '.', 'bin', 'LICENSE', 'bin/kamotsu.exe', 'bin/makotoc.exe') {
            $old = Get-Item -LiteralPath (Join-Path $slot $name) -Force
            if ($old.Attributes -band [IO.FileAttributes]::ReparsePoint) { throw 'Unexpected installation link.' }
            if ($name -eq '.' -or $name -eq 'bin') {
                if (@(Get-ChildItem -LiteralPath $old.FullName -Force).Count -ne 2) {
                    throw 'Unexpected files in the existing installation.'
                }
            } elseif ((Get-ToolDigest $old.FullName) -ne (Get-ToolDigest (Join-Path $package $name))) {
                throw "Modified installation at $slot"
            }
        }
    } else {
        # An image scanner can briefly hold the just-exited probe executable.
        # Retry only the same non-overwriting rename, never merge two installs.
        for ($attempt = 0; ; $attempt++) {
            try {
                [IO.Directory]::Move($package, $slot)
                break
            } catch [UnauthorizedAccessException], [IO.IOException] {
                if ($attempt -ge 20 -or (Test-Path -LiteralPath $slot)) { throw }
                [Threading.Thread]::Sleep(200)
            }
        }
    }
} finally {
    if ([IO.Path]::GetDirectoryName($stage) -eq $root -and
        [IO.Path]::GetFileName($stage) -match '^\.install-[0-9a-f]{32}$') {
        [IO.Directory]::Delete($stage, $true)
    }
}
$bin = Join-Path $slot 'bin'
& (Join-Path $bin 'kamotsu.exe') --version
if ($LASTEXITCODE -ne 0) { throw 'The installed Kamotsu executable could not start.' }
if (($env:Path -split ';')[0] -ne $bin) { $env:Path = "$bin;$env:Path" }
Write-Host "Makoto is available in this PowerShell session. For future sessions, add this directory to your user PATH."
Write-Host $bin
