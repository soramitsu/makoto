#!/bin/sh
# Prove the contracts, bounds, overflows and loops of the decision diagrams.
# usage: prove.sh KAMOTSU
#
# The module has no imports, so it is a package of its own here. The other
# modules of this folder are type-checked and tested, not proved.
set -eu
kamotsu=${1:?path to kamotsu}
case $kamotsu in /*) ;; *) kamotsu=$PWD/$kamotsu ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/equivalence-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "equivalence/prove.sh: $*" >&2; exit 1; }
mkdir -p "$tmp/proof/src"
cat > "$tmp/proof/Kamotsu.toml" <<'TOML'
[package]
name = "eq_bdd"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
alloc = true
TOML
printf 'mod eq_bdd;\n\nfn main() {}\n' > "$tmp/proof/src/main.mkt"
cp "$here"/eq_bdd*.mkt "$tmp/proof/src/"
"$kamotsu" --package "$tmp/proof" prove > "$tmp/out" 2>&1 || { tail -20 "$tmp/out" >&2; fail "an obligation is open"; }
grep -q ' 325 of 325 attempted obligations proved; 0 open' "$tmp/out" || { tail -3 "$tmp/out" >&2; fail "other obligations than expected"; }

# Without one of the checks that a bound rests on, the proof has to fail.
control() {
    rm -rf "$tmp/control"
    cp -R "$tmp/proof" "$tmp/control"
    rm -rf "$tmp/control/target" "$tmp/control/Kamotsu.lock"
    grep -v -F "$1" "$here/eq_bdd.mkt" > "$tmp/control/src/eq_bdd.mkt" || :
    [ "$(($(wc -l < "$here/eq_bdd.mkt") - $(wc -l < "$tmp/control/src/eq_bdd.mkt")))" -eq 1 ] || fail "the control \"$1\" is not one line"
    if "$kamotsu" --package "$tmp/control" prove > "$tmp/out" 2>&1; then fail "proved without \"$1\""; fi
    grep -q 'open obligation' "$tmp/out" || { tail -5 "$tmp/out" >&2; fail "no open obligation without \"$1\""; }
}
control 'if i-2 >= b.vars.len() { return None; }'
control 'if x > y || y > b.vars.len()+1 { return None; }'
control 'if depth >= open.len() { return None; }'
echo "equivalence: 325 obligations of the decision diagrams proved, 3 controls refused"
