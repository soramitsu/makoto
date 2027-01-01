# One package of the Lean profile, checked by an installed program. Such a
# program finds the Lean verifier in share/makoto beside it, and refuses files
# other than the ones it carries. Without that directory it looks for a
# checkout above it, so the program that driver/build.sh leaves is installed
# here by toolchain/package.sh. The part needs Lean, see lean.sh.
. "$tests/lib.sh"
prefix=${tool%/*}/..
if [ "$mode" != record ] && [ ! -d "$prefix/share/makoto/formal/saniwa" ]; then
    if [ ! -d "$prefix/libexec/makoto" ]; then
        echo "$tool has neither share/makoto nor libexec/makoto beside its directory" > "$log/skipped"
        exit 77
    fi
    place=${log%/*}/installed
    mkdir "$place"
    sh "$tests/../../package.sh" --stages "$prefix" --output "$place/archive" > "$log/package" 2>&1 || { cat "$log/package" >&2; exit 1; }
    tar -xzf "$place"/archive/makoto-*.tar.gz -C "$place"
    tool=$place/bin/kamotsu
    [ -d "$place/share/makoto/formal/saniwa" ] || { echo "installed.sh: package.sh installs no Lean verifier" >&2; exit 1; }
fi
[ -d "$elan" ] || { echo "installed.sh: no Lean installation at $elan" >&2; exit 1; }
export ELAN_HOME=$elan KAMOTSU_JOBS=1 SANIWA_PRODUCER_SECONDS=900
profile=saniwa/0.1
package good good -
file good/src/main.mkt 'fn half(a: u8) -> u8
    ensures result <= 127
{
    a / 2
}

fn main() -> u8 { half(8) }'
cd good
run prove
show Kamotsu.lock
run check
