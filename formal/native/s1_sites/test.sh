#!/bin/sh
# Small, archive-free regressions. The expected rows were captured from
# the prior visitor independently of the Lean observer and Makoto port.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/s1_sites
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
}
cp "$here"/fixture/* .
"$bin" observer "$root/formal/lean/audit/S1/production.rs" >observer.rs
echo '0a4b379f0a349d006a69b522827ca5c0e4a500dff5cf5e2cb93d8b180d852f12  observer.rs' | shasum -a 256 -c -
reject observer core.json
cat observer.rs observer.rs >duplicate
reject observer duplicate
"$bin" inventory hosts.json shapes.tsv demo core.json >observed
cmp sites.txt observed
for change in 's/31/32/' 's/128/129/' 's/"16"/"17"/' 's/"17"/"15"/' 's/32/31/' \
    's/Read/Absent/' 's/"Copy":0/"Copy":33/' 's/"Const":0/"Const":2/' 's/"local":1/"local":5/' \
    's/"fns":/"fns":[],"fns":/' 's/"site":5/"site":5,"site":6/'; do
    sed "$change" core.json >changed
    reject inventory hosts.json shapes.tsv demo changed
done
for change in 's/"31"/"1"/' 's/"Copy":0/"Copy":3/' 's/"Int":"I64"/"Int":"I32"/' \
    's/\["Range"\]/[]/' 's/"Int":"8"/"Int":"9"/' 's/"17"/"16"/' 's/"16"/"0"/' 's/"31"/"0"/'; do
    sed "$change" core.json >changed
    "$bin" inventory hosts.json shapes.tsv demo changed >edited
    if cmp -s edited sites.txt; then exit 1; fi
done
sed '1d' shapes.tsv >short
reject inventory hosts.json short demo core.json
cat shapes.tsv shapes.tsv >repeated
reject inventory hosts.json repeated demo core.json
jq 'reverse' hosts.json >backwards
reject inventory backwards shapes.tsv demo core.json
# Exercise the identity join on five inputs. Authentication of each
# actual release is a separate step by s1_goals in windows_host.sh.
hash=$({ printf 'makoto.core.v1\000'; cat core.json; } | shasum -a 256 | cut -c1-64)
for name in gate files echo crypto tls; do
    cp core.json "$name.json"
    printf '{"core":"sha256:%s"}' "$hash" >"$name.ukehi"
    echo '{"codegen":{"target":"T"},"toolchain":{"build":"B"}}' >"$name.ofuda"
    sed "s/^demo /$name /" sites.txt >>expected
done
"$bin" sites hosts.json shapes.tsv . result >summary
cmp result expected
grep -Fx '25 declarations, 5 distinct operations, 25 calls and 50 synthetic replies on T.' summary
reject sites hosts.json shapes.tsv . result
cmp result expected
for change in 's/"B"/"other"/' 's/"T"/"other"/' 's/"build":/"build":"B","build":/'; do
    sed "$change" gate.ofuda >tls.ofuda
    reject sites hosts.json shapes.tsv . unexpected
    test ! -e unexpected
done
cp gate.ofuda tls.ofuda
printf '\n' >>echo.json
reject sites hosts.json shapes.tsv . unexpected
test ! -e unexpected
echo 'Matched nested host calls and trial windows. Rejected changed tables, references and identities.'
