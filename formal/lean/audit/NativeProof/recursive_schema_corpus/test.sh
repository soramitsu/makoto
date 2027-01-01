#!/usr/bin/env bash
# The fixture was generated independently by the original parser. Keep its
# exact binder numbers, measure positions, declaration order and input hash.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/recursive-schema-test.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RECURSIVE_SCHEMA_CORPUS:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export RECURSIVE_SCHEMA_CORPUS="$work/target/debug/recursive_schema_corpus"
fi
cp "$here/../recursive_schema_corpus.sh" "$work/"
run() {
    bash "$work/recursive_schema_corpus.sh" --module Example --label "parser fixture" "$@"
}
reject() {
    if run "$@" > "$work/out" 2> "$work/err"; then
        echo "Unexpectedly accepted $*" >&2
        exit 1
    fi
    [[ ! -s $work/out && -s $work/err ]] || exit 1
    cmp "$here/fixture.lean.expected" "$work/Example.lean"
}
data=$here/fixture.lean.in
run --definitions "$data" --no-broken --write > "$work/out"
grep -qx '3 recursive declarations read' "$work/out"
cmp "$here/fixture.lean.expected" "$work/Example.lean"
run --definitions="$data" --no-broken
# The six signed change sites are absent. Refuse a write in this mode.
reject --definitions "$data" --write
reject --definitions "$data" --no-broken --label changed
grep -Fq 'differs from the released declarations' "$work/err"
sed 's/(fun h => hi)/(fun k => hi)/' "$data" > "$work/witness"
sed 's/((hi - lo)/((hi - unknown)/' "$data" > "$work/measure"
sed 's/  Makoto.Seq.len xs/  Makoto.Seq.len xs + x + x/' "$data" > "$work/body"
printf '{"definitions": null}\n' > "$work/bad.json"
for name in witness measure body bad.json; do
    reject --definitions "$work/$name" --no-broken --write
    grep -Fq 'Invalid recursive declarations' "$work/err"
done
