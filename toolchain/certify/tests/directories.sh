#!/bin/sh
# Scan package directories that hold links, odd names and missing files.
# usage: directories.sh PROGRAM NEW_DIRECTORY
# The packages and expected results are those of crates/ofuda/src/inventory.rs
# at revision ffcb95ce7.
set -eu
program=$1
reader=$program
tmp=$2
mkdir "$tmp"
cd "$tmp"
n=0
windows=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac

package() {
    chmod -R u+rwx p 2>/dev/null || :
    rm -rf p
    mkdir -p p/src p/proofs/codec p/target/release
    printf '[package]\n' > p/Kamotsu.toml
    printf '[policy]\n' > p/Kotowari.toml
    printf 'lock\n' > p/Kamotsu.lock
    printf 'not a source\n' > p/README.md
    printf 'mod codec;\nfn main() {}\n' > p/src/main.mkt
    printf '// spec\n' > p/src/main.spec.mkt
    printf 'pub fn encode() {}\n' > p/src/codec.mkt
    printf 'pub fn encode();\n' > p/src/codec.spec.mkt
    printf 'lemma l() {}\n' > p/src/codec.proof.mkt
    printf junk > p/src/.DS_Store
    printf junk > p/src/notes.txt
    printf -- '-- @goal codec::encode#s0.bounds.1 sha256:00\n' > p/proofs/codec/encode.proof
    printf junk > p/proofs/codec/README
    printf junk > p/proofs/README
    printf generated > p/target/release/x
}

# answer COMMAND ... : the output or the diagnostics must be those on standard
# input, and a command with diagnostics must fail.
answer() {
    cat > want
    n=$((n+1))
    if "$reader" "$@" > out 2> err; then bad=; else bad=1; fi
    sed '/^Makoto runtime check failed$/d;/^$/d' err > diagnostics
    if [ -s diagnostics ]; then
        [ -n "$bad" ] || { echo "directories.sh: case $n reports and succeeds" >&2; exit 1; }
        cat diagnostics >> out
    elif [ -n "$bad" ]; then echo "directories.sh: case $n fails in silence" >&2; exit 1; fi
    cmp want out || { diff want out; echo "directories.sh: case $n: $*" >&2; exit 1; }
}

package
listing='manifest 10 Kamotsu.toml
policy 9 Kotowari.toml
script 45 proofs/codec/encode.proof
module 19 src/codec.mkt
proof 13 src/codec.proof.mkt
spec 17 src/codec.spec.mkt
module 24 src/main.mkt
spec 8 src/main.spec.mkt
lock'
echo "$listing" | answer sources p
# The package itself may be named through a link.
ln -s p linked
echo "$listing" | answer sources linked
"$program" inventory p codec > inventory
"$program" digest source p/Kamotsu.toml > digest
grep -qF "$(cat digest)\",\"path\":\"Kamotsu.toml\",\"role\":\"manifest\"" inventory

rm p/src/codec.spec.mkt
ln -s main.spec.mkt p/src/codec.spec.mkt
answer sources p <<'X'
error[O0403]: `src/codec.spec.mkt` is a symbolic link; sources must be regular files inside the package
X
package
mkdir outside
printf x > outside/encode.proof
rm -r p/proofs/codec
ln -s "$tmp/outside" p/proofs/codec
answer sources p <<'X'
error[O0403]: `proofs/codec` is a symbolic link
X
package
rm p/Kamotsu.toml
ln -s README.md p/Kamotsu.toml
answer sources p <<'X'
error[O0403]: `Kamotsu.toml` is a symbolic link; sources must be regular files inside the package
X
package
mv p/src p/sources
ln -s sources p/src
answer sources p <<'X'
error[O0403]: `src/` is a symbolic link
X
package
mkdir p/src/sub.mkt
rm p/Kotowari.toml p/Kamotsu.lock
# A Windows named pipe is not a filesystem entry.
if [ -n "$windows" ]; then mkdir p/Kotowari.toml; else mkfifo p/Kotowari.toml; fi
mkdir p/Kamotsu.lock
answer sources p <<'X'
error[O0404]: `Kamotsu.lock` is not a regular file
error[O0404]: `Kotowari.toml` is not a regular file
error[O0404]: `src/sub.mkt` is not a regular file
X
package
rm -r p/src p/proofs
printf x > p/src
printf x > p/proofs
answer sources p <<'X'
error[O0404]: `proofs` is not a directory
error[O0404]: `src` is not a directory
X

package
accent=$(printf 'src/caf\303\251.mkt')
printf x > p/src/my-mod.mkt
printf x > p/src/other.MKT
printf x > "p/$accent"
printf x > p/proofs/encode.proof
printf x > p/proofs/codec/extra.PROOF
printf x > p/proofs/codec/bad-item.proof
answer sources p <<X
error[O0408]: \`proofs/encode.proof\`: proof scripts are \`proofs/<module>/<item>.proof\`
error[O0410]: \`proofs/codec/bad-item.proof\`: \`bad-item\` is not an item name
error[O0410]: \`proofs/codec/extra.PROOF\` is not a source path
error[O0410]: \`$accent\` is not an ASCII path; source names derive from ASCII identifiers
error[O0410]: \`src/my-mod.mkt\` does not name a module file (\`src/<module>.mkt\`, \`.spec.mkt\` or \`.proof.mkt\`)
error[O0410]: \`src/other.MKT\` is not a source path
X

# A name in another case is never taken for the one that is declared.
package
rm p/src/codec.mkt
printf x > p/src/Codec.mkt
answer inventory p codec <<'X'
error[O0402]: `src/codec.mkt` is missing
error[O0409]: `src/Codec.mkt` belongs to no declared module (no `mod Codec;` in src/main.mkt)
X
package
mv p/Kamotsu.toml p/x
mv p/x p/KAMOTSU.toml
mv p/src p/x
mv p/x p/Src
answer sources p <<'X'
error[O0402]: `Kamotsu.toml` is missing
error[O0402]: `src` is missing
error[O0409]: `KAMOTSU.toml` differs from `Kamotsu.toml` only by case
error[O0409]: `Src` differs from `src` only by case
X

rm -rf p
mkdir p
answer sources p <<'X'
error[O0402]: `Kamotsu.toml` is missing
error[O0402]: `src` is missing
X
answer sources missing <<'X'
error[O0401]: cannot open the package root: No such file or directory (os error 2)
X
package
answer sources p/Kamotsu.toml <<'X'
error[O0404]: the package root is not a directory
X
if [ -n "$windows" ]; then
    answer sources p/Kamotsu.toml/below <<'X'
error[O0401]: cannot open the package root: No such file or directory (os error 2)
X
else
    answer sources p/Kamotsu.toml/below <<'X'
error[O0401]: cannot open the package root: Not a directory (os error 20)
X
fi
# An elevated Git Bash enables backup and restore privileges. The Windows
# host opens directories with backup semantics, so those privileges can
# defeat a read denial. Drop them in a disposable launcher only. The two
# commands have fixed, space-free arguments and inherit the original streams.
ordinary_reader() {
    OFUDA_READER=$native_reader OFUDA_ARGUMENTS="$*" powershell.exe -NoProfile -NonInteractive -Command '
        $ErrorActionPreference = "Stop"
        Add-Type -Namespace Ofuda -Name Launcher -MemberDefinition @"
[System.Runtime.InteropServices.DllImport("advapi32.dll")]
public static extern bool AdjustTokenPrivileges(IntPtr token, bool disableAll, IntPtr state,
    int size, IntPtr previous, IntPtr returned);
"@
        $identity = [Security.Principal.WindowsIdentity]::GetCurrent(
            [Security.Principal.TokenAccessLevels]"Query, AdjustPrivileges")
        $nullPtr = [IntPtr]::Zero
        if (-not [Ofuda.Launcher]::AdjustTokenPrivileges($identity.Token, $true, $nullPtr, 0, $nullPtr, $nullPtr)) {
            throw "Cannot disable launcher privileges"
        }
        $start = [Diagnostics.ProcessStartInfo]::new($env:OFUDA_READER, $env:OFUDA_ARGUMENTS)
        $start.UseShellExecute = $false
        $child = [Diagnostics.Process]::Start($start)
        $child.WaitForExit()
        exit $child.ExitCode
    '
}
# The Windows host ignores the read bits. Deny only reading data or listing
# entries on each test object, leaving access to its attributes intact.
deny_read() {
    if [ -n "$windows" ]; then
        MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*' icacls.exe "$(cygpath -aw -- "$1")" /deny '*S-1-1-0:(RD)' > /dev/null
    else chmod 000 "$1"; fi
}
restore_read() {
    if [ -n "$windows" ]; then
        MSYS_NO_PATHCONV=1 MSYS2_ARG_CONV_EXCL='*' icacls.exe "$(cygpath -aw -- "$1")" /remove:d '*S-1-1-0' > /dev/null
    else chmod "$2" "$1"; fi
}
# Root can read a file whose mode forbids it.
if [ -n "$windows" ] || [ "$(id -u)" -ne 0 ]; then
    if [ -n "$windows" ]; then
        native_reader=$(cygpath -aw -- "$program")
        reader=ordinary_reader
    fi
    deny_read p/src/codec.mkt
    deny_read p/proofs/codec
    answer sources p <<'X'
error[O0401]: cannot open `proofs/codec`: Permission denied (os error 13)
error[O0401]: cannot read `src/codec.mkt`: Permission denied (os error 13)
X
    restore_read p/src/codec.mkt 644
    restore_read p/proofs/codec 755
    echo "$listing" | answer sources p
    mkdir p/evidence
    deny_read p/evidence
    answer evidence p/evidence <<'X'
error[O0801]: cannot list the evidence bundle: Permission denied (os error 13)
X
    restore_read p/evidence 755
    reader=$program
fi

# The same length with other bytes is another tree.
package
"$program" inventory p codec | tail -1 > before
printf 'mod codec;\nfn main() { }' > p/src/main.mkt
"$program" inventory p codec | tail -1 > after
if cmp -s before after; then echo "directories.sh: an edit keeps the tree digest" >&2; exit 1; fi
echo "directories: $n cases"
