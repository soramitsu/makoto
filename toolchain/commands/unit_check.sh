#!/bin/sh
# Cases of the package tool that no package reaches (unit_test.mkt).
#   unit_check.sh [COMPILER]    (default target/toolchain/makoto-seed)
# Set PROGRAM to a test program that was built before.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
fail() { echo "unit_check.sh: $*" >&2; exit 1; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/unit-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

tool=${PROGRAM:-$tmp/unit-test}
if [ ! -x "$tool" ]; then
    # The package tool with another main program and another dr_compat. The
    # modules after dr_compat serve only the main program of the tool. The last
    # command of build.sh builds the program.
    script=$(awk '
        sub(/ compat_decide compat$/, " compat_decide") { lines[++n] = $0; $0 = "add commands/stand_in dr_ compat"; found++; skip = 1; lines[++n] = $0 }
        /^tmp=/ { skip = 0 }
        !skip { lines[++n] = $0 }
        END { if (found != 1 || !sub(/commands\/main\.mkt/, "commands/unit_test.mkt", lines[n])) exit 1
              for (i = 1; i <= n; i++) print lines[i] }' \
        toolchain/commands/build.sh) || fail "commands/build.sh has another form"
    sh -c "$script" "$root/toolchain/commands/build.sh" "$compiler" "$tool"
fi
"$tool" select || fail "the selection of standard modules differs"
"$tool" generic || fail "the name of a generic item differs"

# One package of an update has a directory of certificates, which stops the
# command when they contradict each other. Without it the update has a label.
work=$tmp/w log=$tmp/log tests=$root/toolchain/commands/tests
mkdir "$work" "$log" "$tmp/home"
export HOME="$tmp/home" XDG_CACHE_HOME="${tmp:?}/home/cache" KAMOTSU_EVIDENCE_CACHE=off LC_ALL=C TZ=UTC
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
cd "$work"
. "$tests/lib.sh"
profile=makoto-linear/3 bare=yes
publish leaf 1.0.0 leaf
publish leaf 1.1.0 leaf
publish app 1.0.0 app leaf=../leaf
catalog repos/first.toml app-1.0.0 leaf-1.0.0
catalog repos/second.toml app-1.0.0 leaf-1.1.0
mkdir control
cd control
run fetch --catalog ../repos/first.toml --root app
[ "$status" = 0 ] || fail "fetch: $(cat "$log/$step.err")"
cp Kamotsu.sources.lock ../first.lock
run update leaf --catalog ../repos/second.toml --preview
[ "$status" = 0 ] || fail "update: $(cat "$log/$step.err")"
grep -q 'Compatibility leaf 1.0.0 → 1.1.0  unchecked: no certificate' "$log/$step.out" || fail "without certificates: $(cat "$log/$step.out")"
closures=$(sed -n 's/^.*closures sha256:\([0-9a-f]*\) → sha256:\([0-9a-f]*\)$/\1\/\2/p' "$log/$step.out")
[ "${#closures}" = 129 ] || fail "no closures in $(cat "$log/$step.out")"
mkdir -p "../certificates/$closures"
run update leaf --catalog ../repos/second.toml --preview --cert-dir ../certificates
[ "$status" = 1 ] || fail "conflicting certificates: status $status"
printf '%s\n' 'error[K0211]: compatibility certificate rejected: conflicting valid verdicts' > "$tmp/want"
cat "$log/$step.out" "$log/$step.err" | sed -n '/^error/p' | cmp -s "$tmp/want" - ||
    fail "conflicting certificates: $(cat "$log/$step.out" "$log/$step.err")"
! grep -q 'Preview\|Compatibility' "$log/$step.out" || fail "the update goes on after the conflict"
cmp -s Kamotsu.sources.lock ../first.lock || fail "the lock changed"
echo "commands unit: 11 selections of standard modules, 4 names of generic items, and a conflict of certificates"
