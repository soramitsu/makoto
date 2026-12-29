#!/bin/sh
# Compare exact statements, table slots and release metadata on a small
# deterministic fixture. No Apple tools or working source checkout needed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/linked-library.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/linked_library
elif [ "$#" = 1 ]; then
    tool=$1
else
    echo 'usage: test.sh [CHECKER]' >&2
    exit 2
fi
case "$tool" in /*) ;; *) tool=$PWD/$tool ;; esac
cd "$tmp"
reject() {
    if "$tool" "$@" > partial 2> errors || [ -s partial ]; then
        echo "unexpected success or partial result for $1" >&2
        exit 1
    fi
}
hash() { shasum -a 256 | cut -d ' ' -f1; }
digest() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | hash; }
printf '%s' '{"fns":[{"intrinsic":null},{"intrinsic":"add"},{"intrinsic":null}]}' > canonical
cat canonical > emitted
echo >> emitted
cat > rows <<'EOF'
{"kind":"obligation","id":"first","class":"example","span":"src/a.mkt:1:1","goal":"abc","depends_on":[]}
{"kind":"obligation","id":"second","class":"refinement","span":"src/b.mkt:4:2","goal":"def","depends_on":["first"]}
{"kind":"status","component":"Ukehi","message":"generated 2 obligations (definitions xyz); ledger: 0 entries"}
EOF
jq -cs --arg core "sha256:$(digest core canonical)" --arg id "sha256:$(digest artifact canonical)" '
  {stage:"S0",package:{name:"norito",kind:"lib"},toolchain:{build:"tool"},
   core:$core,artifact:{digest:$id},assumptions:[],definitions:"xyz",
   summary:{open:0,assumed:0,proved:2,total:2},
   obligations:map(select(.kind=="obligation")|del(.kind))}' rows > cert
"$tool" obligations cert rows > statements
jq -acSj '.obligations' cert > goals
jq -e --arg sha "$(hash < goals)" '. == {count:2,definitions:"xyz",ordered_statements_sha256:$sha}' statements >/dev/null
for change in '1d' '1p' '1s/abc/def/' '2s/first/second/' '3d' '3s/0 entries/1 entry/'; do
    sed "$change" rows > changed
    reject obligations cert changed
done
jq '.obligations |= reverse' cert > wrong
reject obligations wrong rows
jq '.obligations[1].id="first"' cert > wrong
sed '2s/second/first/' rows > changed
reject obligations wrong changed

"$tool" table cert canonical emitted > actual
cat > expected <<'C'
#define main norito_generated_main
#include "library.c"
#undef main
__attribute__((used,visibility("default"))) void (*const makoto_core_entries[])(void) = {
 (void (*)(void))mk_fn0,
 0,
 (void (*)(void))mk_fn2,
};
C
cmp actual expected
reject table cert canonical canonical
reject table cert emitted emitted
for edit in '.stage="S1"' '.summary.open=1' '.summary.assumed=1' '.summary.total=3' \
        '.assumptions=["test"]' '.package.kind="bin"' '.core="stale"' '.artifact.digest="stale"'; do
    jq "$edit" cert > wrong
    reject table wrong canonical emitted
done

# Check the two distinct encodings. Terminal output preserves insertion
# order and archived reports use the sorted, indented form.
echo '{"functions":[[],[],[]]}' > index
echo '[[0,4],[2,8]]' > entries
echo compiler > compiler
echo generated > generated
echo machine > image
set -- report cert canonical emitted rows compiler generated image index entries "$here/flags.txt" build.json
"$tool" "$@" > console
jq -aS . console > archived
cmp archived build.json
jq -e --arg id "sha256:$(digest ofuda cert)" --arg hash "$(hash < image)" \
  '.entries==2 and .functions==3 and .source_certificate==$id and .image_sha256==$hash
    and .toolchain=="tool" and .emitter_source_obligations.count==2 and .c_flags[-1]=="@rpath/norito"' build.json >/dev/null
reject "$@"
cmp archived build.json
echo 'Checked Core, ordered source obligations, retained table and linked library metadata.'
