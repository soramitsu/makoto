#!/bin/sh
# Only the dependency imports std. Check both graphs when --model loads the
# second function from its own package.
set -eu
[ "$#" = 1 ] || { echo 'usage: linked-check.sh KAMOTSU' >&2; exit 2; }
case $1 in /*) driver=$1 ;; *) driver=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-linked.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
mkdir home cache work
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" LC_ALL=C
export ELAN_HOME="$tmp/no-elan" KAMOTSU_EVIDENCE_CACHE=off
for pkg in base app; do
    mkdir -p "$pkg/src"
    cp "$here/linked/$pkg.mkt" "$here/linked/$pkg.spec.mkt" "$pkg/src/"
    cat > "$pkg/Kamotsu.toml" <<EOF
[package]
name = "$pkg"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["$pkg"]
EOF
done
cat >>app/Kamotsu.toml <<'EOF'
[dependencies]
base = { path = "../base" }
EOF

fail() {
    echo "linked evaluation failed during $phase" >&2
    tail -4 events >&2
    exit 1
}
evaluate() {
    phase=$1
    "$driver" --package app --message-format json learn --evaluate --item app::value --input 7 >events || fail
    grep -F '"kind":"learn"' events > "$phase.report" || fail
    [ "$(wc -l < "$phase.report")" -eq 1 ] || fail
    grep -Fq '"rows":[{"input":["7"],"output":["7"]}]' "$phase.report" || fail
    grep -Fq '"schema":"makoto.learn.evaluate.v1"' "$phase.report" || fail
}
release() {
    phase=$1
    shift
    "$driver" --package app --message-format json build --release --unreviewed "$@" >events || fail
    grep -F '"kind":"release"' events > "$phase.release" || fail
}
evaluate before
[ ! -e app/Kamotsu.lock ] || fail
release first
cp app/Kamotsu.lock original.lock
for name in base std; do
    grep -Eq "^$name = \"sha256:[0-9a-f]{64}\"$" original.lock || fail
done
grep -Fq 'id = "base::keep#' original.lock || fail
set -- app/target/releases/*/app.ofuda
[ "$#" = 1 ] && [ -s "$1" ] || fail
out=${1%/*}
cp "$out/app" original.app
cp "$out/app.ofuda" original.ofuda
release second --locked
cmp first.release second.release
cmp original.app "$out/app"
cmp original.ofuda "$out/app.ofuda"
phase=verify
"$driver" --package app --message-format json verify --unreviewed "$out/app.ofuda" "$out/app" >events || fail
evaluate locked
cmp before.report locked.report
cmp original.lock app/Kamotsu.lock
echo 'The locked release, verification and both evaluations passed.'

mkdir -p changed/app changed/base
for pkg in base app; do
    cp -R "$pkg/src" "$pkg/Kamotsu.toml" "changed/$pkg/"
done
cp original.lock changed/app/Kamotsu.lock
sed 's/Ordering::Equal => x/Ordering::Equal => 0u8/' base/src/base.mkt >changed/base/src/base.mkt
if cmp -s base/src/base.mkt changed/base/src/base.mkt; then exit 1; fi
refuse() {
    phase=$1
    shift
    code=0
    "$driver" --message-format json "$@" >events || code=$?
    [ "$code" = 1 ] || fail
    if grep -Eq '"kind":"(learn|release)"' events; then fail; fi
    cmp original.lock changed/app/Kamotsu.lock
    cmp original.lock app/Kamotsu.lock
}
for phase in original model; do
    set -- --package changed/app learn --evaluate --item app::value --input 7
    if [ "$phase" = model ]; then
        set -- --package app learn --evaluate --item app::value --input 7 --as app::value --model "$tmp/changed/app" --max-error 0
    fi
    refuse "$phase" "$@"
    grep -F '"code":"K0201"' events | grep -Fq 'base::keep#' || fail
    grep -Fq '"code":"K0208"' events || fail
done
refuse changed --package changed/app build --release --unreviewed --locked
grep -F '"code":"O0313"' events | grep -Fq 'base::keep#' || fail
grep -Fq '"code":"K0305"' events || fail
echo 'Both evaluations and the locked release refused the changed dependency.'

# The interpreter test can evaluate this row from the lowered Core. The
# public command must reject the package before returning even a safe row.
phase=unproved
cp -R "$here/../evaluate/meter/nested" unproved
code=0
"$driver" --message-format json --package unproved learn --evaluate \
    --item calls::indirect --input 2 >events || code=$?
[ "$code" = 1 ] || fail
if grep -Eq '"kind":"(learn|release)"' events; then fail; fi
grep -F '"code":"K0201"' events | grep -Fq 'calls::divide#s0.div_zero.1' || fail
grep -Fq '"code":"K0208"' events || fail
diff -r "$here/../evaluate/meter/nested" unproved || fail
echo 'An unproved division blocked evaluation even on a safe input.'
