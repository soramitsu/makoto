#!/bin/sh
# Learn every function of one example package from its calls. Then compare
# each original and learned function with the independent formulas in the
# package's bench program on every byte pair.
# compare.sh FAMILY WEAK 'MODULE...' [--probes N] [--report FILE]
# Two probes of the module WEAK must not be enough to publish a package.
# Uses the self-hosted tools in target/toolchain or MAKOTO_TOOLS.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
family=${1:?expected a family} weak=${2:?expected a module} modules=${3:?expected modules}
shift 3
package=$root/examples/learn-$family
usage() { echo 'usage: benchmark.sh [--probes N] [--report FILE]' >&2; exit 2; }
probes=48 report=''
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] && [ -n "$2" ] || usage
    case $1 in --probes) probes=$2 ;; --report) report=$2 ;; *) usage ;; esac
    shift 2
done
MAKOTO_TOOLS=${MAKOTO_TOOLS:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-learn-$family.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
if [ -z "${LEARN_PARTS:-}" ]; then
    LEARN_PARTS=$tmp/parts
    mkdir "$LEARN_PARTS"
    for name in learn-publish link "$family-learn-input" exam-input; do
        sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_PARTS/$name" "$name" & jobs="$jobs $!"
    done
    finish
fi
export LEARN_PARTS
fit() {
    sh "$here/learn.sh" "$family" "$package" --item "$1::classify" --as "$1::preview" \
        --probes "$2" --out "$tmp/$3"
}
for name in $modules; do fit "$name" "$probes" "$name" > "$tmp/$name.log" & jobs="$jobs $!"; done
fit "$weak" 2 underfit > "$tmp/diagnostic" 2>&1 & short=$!
finish
status=0
wait "$short" || status=$?
if [ "$status" -ne 1 ] || [ -e "$tmp/underfit" ] || ! grep -q "breaks the contract of $weak::preview" "$tmp/diagnostic"; then
    cat "$tmp/diagnostic" >&2
    exit 1
fi

# Put the learned bodies next to their originals. The learner may change
# nothing before the function it wrote.
mkdir "$tmp/all"
cp "$package/bench/src/main.mkt" "$tmp/all/"
for name in $modules; do
    sed '/^pub fn preview(/,$d' "$package/src/$name.mkt" > "$tmp/before"
    sed '/^pub fn preview(/,$d' "$tmp/$name/src/$name.mkt" | cmp - "$tmp/before"
    if sed -n '/^pub fn preview(/,$p' "$tmp/$name/src/$name.mkt" | grep -q classify; then exit 1; fi
    cp "$tmp/$name/src/$name.mkt" "$package/src/$name.spec.mkt" "$tmp/all/"
done
# The module list is split on purpose.
sh "$root/toolchain/input.sh" "$tmp/all" $modules > "$tmp/input"
"$MAKOTO_TOOLS/makoto-seed" < "$tmp/input" > "$tmp/main.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types \
    -fwrapv -fno-strict-aliasing "$tmp/main.c" -o "$tmp/main"
[ "$("$tmp/main")" = 65536 ]
{
    printf '{"schema":"makoto-learn-%s/2","inputs":65536,"fits":[' "$family"
    comma=''
    for name in $modules; do printf '%s' "$comma"; tr -d '\n' < "$tmp/$name/learn.json"; comma=,; done
    printf '],"control":{"module":"%s","budget":2,"published":false}}\n' "$weak"
} > "$tmp/result"
for name in $modules; do
    used=$(sed -n 's/.*"used":\([0-9]*\).*/\1/p' "$tmp/$name/learn.json")
    echo "$name used $used labels and matched all 65536 pairs."
done
echo "Two probes were insufficient. No package was published."
if [ -n "$report" ]; then cp "$tmp/result" "$report"; fi
