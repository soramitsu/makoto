#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --class-archive ]; then
    bin="$dir/wrapper_records"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
archive=
if [ "$#" -gt 0 ]; then
    [ "$#" = 2 ] && [ "$1" = --class-archive ] || exit 1
    archive=$(CDPATH='' cd -- "$2" && pwd)
fi
cd "$dir"
check() {
    "$bin" "$@" >out
    test "$(cat out)" = ok
}
reject() {
    status=0
    "$bin" "$@" >out 2>err || status=$?
    test "$status" = 1
    test ! -s out
    test "$(cat err)" = 'invalid wrapper archive inputs'
}
# Duplicate keys and traversal must fail even when the file bytes agree.
mkdir packet packet/sail packet/c prepared
printf abc >packet/plain
cp packet/plain packet/c/reader.c
cp packet/plain outside
sha=ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
printf '{"files":{"plain":"%s"}}' "$sha" >manifest
check flat packet manifest
for name in 'c/reader.c' 'c//reader.c' './plain' '../outside' "$dir/outside" 'gone'; do
    printf '{"files":{"%s":"%s"}}' "$name" "$sha" >manifest
    reject flat packet manifest
    if [ "$name" = c/reader.c ]; then check tree packet manifest
    else reject tree packet manifest
    fi
done
printf '{"files":{"plain":"%s","pla\\u0069n":"%s"}}' "$sha" "$sha" >manifest
reject flat packet manifest
cp packet/plain prepared/plain
check prepared packet prepared
printf x >>prepared/plain
reject prepared packet prepared

# The condition inventory binds short theorem names and the recovered table.
printf header >packet/thumb_abi.h
printf setup >packet/ConditionSetup.lean
printf observed >packet/ConditionObserved.lean
printf '{"C":{"zPred":"%s"},"tables":[0,1]}' "$sha" >packet/bindings.json
cat >report <<'JSON'
{"native":{"trusted_cached_object":false,"model":"stock","runtime":{"rt":"hash"}},
 "proof":{"axioms":{"Control.one":[],"Control.two":[]}},"mutations":{"gate":"changed"}}
JSON
cat >actual <<'JSON'
{"c":{"zPred":"abc"},"abi":"header","setup":"setup","observed":"observed",
 "native":{"runtime":{"rt":"hash"},"model":"stock"},"bindings":{"tables":[0,1]},
 "claims":["two","one"],"mutations":{"gate":"changed"}}
JSON
check condition packet report actual
for edit in 's/false/true/' 's/false/0/' 's/one/other/' 's/hash/edit/' 's/changed/same/'; do
    sed "$edit" report >bad
    reject condition packet bad actual
done
for edit in 's/abc/xyz/' 's/header/x/' 's/observed/x/g' 's/0,1/1,0/' 's/two/one/'; do
    sed "$edit" actual >bad
    reject condition packet report bad
done

# A variant adds source files, instrumented code and ordered negative claims.
cp packet/plain packet/sail/reader.sail
printf '{"slices":{"sail":{"reader":"%s"},"c":{"reader":"%s"}},"scratch":{}}' \
    "$sha" "$sha" >packet/bindings.json
for name in trees arithmetic classes; do printf '{}' >"packet/$name.json"; done
printf '{"division":{},"throw":{}}' >packet/controls.json
printf '{"compile":["cc"],"header":"probe"}' >packet/instrumentation.json
printf emission >packet/RuntimeEmission.lean
printf probe >packet/VariantProbe.lean
printf live >packet/LiveProbe.lean
printf first >packet/BadOne.lean
printf second >packet/BadTwo.lean
cat >packet/VariantAxioms.lean <<'LEAN'
import VariantProbe
import LiveProbe
#print axioms NiuePay.TopControl.one
#print axioms NiuePay.TopControl.two
LEAN
cat >report <<'JSON'
{"native":{"instrumented":"instrumented","runtime":{"rt":"hash"}},
 "proof":{"axioms":{"NiuePay.TopControl.two":[],"NiuePay.TopControl.one":[]},
          "negative":["BadOne","BadTwo"]},
 "control_edits":2,"definitions_indexed":10,"model":"fixed","compiler_patch":"patch"}
JSON
cat >actual <<'JSON'
{"provenance":{"model":"fixed","compiler_patch":"patch","definitions_indexed":10},
 "native":{"runtime":{"rt":"hash"},"instrumented":"instrumented"},
 "c":{"reader":"abc"},"sail":{"reader":"abc"},"bindings":{"scratch":{}},
 "trees":{},"arithmetic":{},"classes":{},"edits":{"division":{},"throw":{}},
 "patches":{"header":"probe"},"claims":["one","two"],
 "emission":"emission","probe":"probe","live":"live",
 "negative":["BadOne","BadTwo"],"modules":{"BadOne":"first","BadTwo":"second"}}
JSON
check variant packet report actual
for edit in 's/TopControl/Else/' 's/BadOne/BadTwo/' 's/fixed/base/' 's/:2,/:3,/' 's/:10,/:9,/'; do
    sed "$edit" report >bad
    reject variant packet bad actual
done
for edit in 's/abc/xyz/' 's/"one","two"/"two","one"/' 's/first/second/' 's/header/wrong/' 's/scratch/stale/'; do
    sed "$edit" actual >bad
    reject variant packet report bad
done
for file in packet/*.lean packet/c/reader.c packet/sail/reader.sail packet/*.json; do
    case "$file" in *Condition*.lean) continue ;; esac
    cp "$file" saved
    printf x >>"$file"
    reject variant packet report actual
    mv saved "$file"
done

# Check a fresh fixed and no-fold matrix, then replay their report bytes.
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cat >model <<'C'
enum zBranchType { zBranchType_DIRCALL, zBranchType_INDCALL, zBranchType_ERET, zBranchType_DBGEXIT, zBranchType_RET, zBranchType_DIR, zBranchType_RESET };
enum z__InstrEnc { z__A64, z__A32, z__T16, z__T32 };
C
hash=$(digest model)
awk 'BEGIN { for(i=0;i<224;i++) print i }' >rows
printf '{"observations":"%s","disagreements":112,"files":{"ConditionObserved.lean":"%s"}}' \
    "$(digest rows)" "$sha" >prior
printf '{"inputs":{"armv9.c":"%s"},"object_sha256":"object"}' "$hash" >build
printf '{"tables":[1,2],"dispatch":{},"fetch_links":{"fromC":[1]}}' >links
cat >current <<JSON
{"selection":{"tables":[1,2],"dispatch":{}},"links":[1],"source":{"setter":2},
 "emitted":{"setter":2},"certificate":"abc","c":{"pred":"abc"},"helpers":{},
 "runtime":{"model":"$hash","object":"object"},"abi":"header"}
JSON
printf null >fresh
for profile in fixed no-fold; do
    set -- matrix "$profile" prior links current build rows packet/thumb_abi.h model
    "$bin" "$@" fresh >generated
    "$bin" "$@" generated >replayed
    cmp generated replayed
    sed 's/"encoded_false":112/"encoded_false":111/' generated >bad
    reject "$@" bad
done
for edit in 's/"source":{"setter":2/"source":{"setter":3/' 's/\[1,2\]/[2,1]/' \
            's/"links":\[1\]/"links":[0]/' 's/abc/abd/' 's/"object":"object"/"object":"other"/'; do
    sed "$edit" current >bad
    reject matrix fixed prior links bad build rows packet/thumb_abi.h model fresh
done
sed '1d' rows >bad
reject matrix fixed prior links current build bad packet/thumb_abi.h model fresh
printf 'Checked wrapper manifests, T16 conditions, both matrix profiles and repaired source archives.\n'

if [ -n "$archive" ]; then
    mkdir classifiers
    cd classifiers
    plan=$here/readers.json
    dest=local/reconciliation/exception_classes
    mkdir -p prior "$dest"
    cp "$archive/top_classes.py" prior/
    cp "$here/../../core_binding.py" local/
    cp -R "$here/../exception_classes/src" "$here/../exception_classes/Kamotsu.toml" "$dest/"
    jq '.classifiers.archived' "$plan" >files
    check class-readers prior local "$plan" files
    for name in prior/top_classes.py local/core_binding.py "$dest/Kamotsu.toml" "$dest/src/main.mkt"; do
        cp "$name" saved
        printf '\n' >>"$name"
        reject class-readers prior local "$plan" files
        mv saved "$name"
    done
    printf '{}' >missing
    reject class-readers prior local "$plan" missing
    : >"$dest/src/added.mkt"
    reject class-readers prior local "$plan" files
    echo 'Checked both classifier readers and refused six archive or source changes.'
fi
