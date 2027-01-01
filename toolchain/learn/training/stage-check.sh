#!/bin/sh
# A missing verdict must stop learning even if the candidate fits the keys.
# Only change copies of the programs in a disposable installation.
set -eu
[ "$#" = 1 ] || { echo 'usage: stage-check.sh INSTALLATION/bin/kamotsu' >&2; exit 2; }
bin=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-stage.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" KAMOTSU_EVIDENCE_CACHE=off
mkdir "$tmp/bin" "$tmp/libexec" "$tmp/home" "$tmp/work" "$tmp/package" "$tmp/rejected"
cp "$1" "$tmp/bin/kamotsu"
cp -RL "$bin/../libexec/makoto" "$tmp/libexec/"
cp -R "$root/examples/learn/Kamotsu.toml" "$root/examples/learn/src" "$tmp/package/"
cp "$root/examples/learn/keys.json" "$tmp/keys.json"
cd "$tmp"
cp -R package before
learn() {
    bin/kamotsu --package "$tmp/package" --message-format json learn \
        --item search::binary_search --as search::lookup --keys "$tmp/keys.json" \
        --selection static --out "$tmp/$1" >events 2>log
}
fail() { cat events log >&2; echo "$*" >&2; exit 1; }
learn accepted || fail 'unchanged installation failed'
[ -s accepted/learn.json ] || fail 'missing report from unchanged installation'
for part in proof-stage kernel.core.json core-run; do
    file=libexec/makoto/$part
    mv "$file" original
    cp original "$file"
    chmod u+w "$file"
    printf '\n' >>"$file"
    rc=0
    learn rejected/out || rc=$?
    mv original "$file"
    [ "$rc" = 3 ] || fail "changed $part returned $rc"
    grep -F '"code":"K0101"' events | grep -Fq "/$part does not belong to this build" || fail "missing $part refusal"
    if grep -Fq '"kind":"learn"' events; then fail "reported a fit with changed $part"; fi
    [ -z "$(find rejected -mindepth 1 -print)" ] || fail "changed $part left output"
    diff -r before package
done
echo 'Learn refused a changed prover, arithmetic checker and interpreter'
