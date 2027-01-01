#!/bin/sh
# test.sh [READER] [--class-archive DIR | --archive DIR LAST]: check the
# archive reader on made-up files. DIR is this folder's parent in the
# revision that issued the archives. LAST is formal/native in the last
# revision with the retired Python files. README.md names both revisions.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --class-archive ] || [ "$1" = --archive ]; then
    bin="$dir/wrapper_records"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
archive='' issued='' last=''
if [ "$#" -gt 0 ]; then
    case $1:$# in
        --class-archive:2) archive=$(CDPATH='' cd -- "$2" && pwd) ;;
        --archive:3)
            archive=$(CDPATH='' cd -- "$2" && pwd)
            issued=$archive
            last=$(CDPATH='' cd -- "$3" && pwd) ;;
        *) echo 'usage: test.sh [READER] [--class-archive DIR | --archive DIR LAST]' >&2; exit 2 ;;
    esac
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
# The Python drivers of the step proofs are no longer staged. Another copy
# of one is refused like every other changed file.
cp packet/plain prepared/plain
for name in top_control.py top_variant.py; do
    printf abc >"packet/$name"
    printf abc >"prepared/$name"
    check prepared packet prepared
    printf x >>"prepared/$name"
    reject prepared packet prepared
    rm "packet/$name" "prepared/$name"
done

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

plan=$here/readers.json
if [ -n "$archive" ]; then
    mkdir classifiers
    cd classifiers
    dest=local/reconciliation/exception_classes
    mkdir -p prior "$dest"
    cp "$archive/top_classes.py" prior/
    cp "$here/../proof_host.sh" local/reconciliation/
    cp -R "$here/../exception_classes/src" "$here/../exception_classes/Kamotsu.toml" "$dest/"
    jq '.classifiers.archived' "$plan" >files
    # The retired adapter may be missing.
    check class-readers prior local "$plan" files
    if [ -n "$last" ]; then
        cp "$last/core_binding.py" local/
        check class-readers prior local "$plan" files
    fi
    for name in prior/top_classes.py local/reconciliation/proof_host.sh "$dest/Kamotsu.toml" "$dest/src/main.mkt"; do
        cp "$name" saved
        printf '\n' >>"$name"
        reject class-readers prior local "$plan" files
        mv saved "$name"
    done
    printf '\n' >>local/core_binding.py
    reject class-readers prior local "$plan" files
    rm local/core_binding.py
    printf '{}' >missing
    reject class-readers prior local "$plan" missing
    : >"$dest/src/added.mkt"
    reject class-readers prior local "$plan" files
    cd ..
    echo 'Checked both classifier readers and refused seven archive or source changes.'
fi

# The issued scripts, the last versions of the retired ones and the native
# files that replaced them.
if [ -n "$issued" ]; then
    root=$(CDPATH='' cd -- "$here/.." && pwd)
    mkdir history checkout
    for name in $(jq -r '.audit, .dispatch, .reset, .steps, .variant | .archived | keys[]' "$plan"); do
        cp "$issued/$name" history/
    done
    for name in thumb_condition.c ThumbCondition.lean TopControl.lean thumb_machine.c; do cp "$root/$name" history/; done
    for name in $(jq -r '.audit, .dispatch, .reset, .steps, .variant | .current | keys[]' "$plan"); do
        mkdir -p "checkout/$(dirname "$name")"
        cp "$root/$name" "checkout/$name"
    done
    cp history/*.c history/*.lean checkout/
    listed() { # NAME...: the digests that the report of an archive records
        (
            cd history
            if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi
        ) | jq -Rn '[inputs | {(.[66:]): .[:64]}] | add'
    }
    lists() {
        listed thumb_reset.py thumb_patch.py thumb_machine.c thumb_audit.py thumb_variant.py top_lower.py \
            top_reader.py top_correction.py top_native.py decode_syntax.py >audit.files
        listed thumb_condition.c thumb_condition.py thumb_gate.py ThumbCondition.lean thumb_reset.py thumb_patch.py \
            top_lower.py top_reader.py top_native.py top_correction.py decode_syntax.py TopControl.lean dispatch_c.py \
            dispatch_source.py regenerated_census.py regenerated_binding.py branch_project.py >condition.files
        listed top_lower.py top_reader.py top_variant_reader.py decode_syntax.py top_native.py >variant.files
    }
    lists
    # The drivers name these scripts of the condition archive.
    echo '["thumb_condition.c","thumb_condition.py","ThumbCondition.lean","thumb_reset.py","top_control.py",
        "top_lower.py","top_reader.py","decode_syntax.py","TopControl.lean","regenerated_tokens.py",
        "regenerated_binding.py"]' >scripts
    ask() { # check|reject MODE
        case $2 in
            audit) "$1" audit history checkout "$plan" audit.files ;;
            readers) "$1" readers history checkout "$plan" condition.files scripts ;;
            dispatch) "$1" dispatch history checkout "$plan" condition.files ;;
            variant-readers) "$1" variant-readers history checkout "$plan" variant.files ;;
        esac
    }
    modes() { # GROUP: the modes that read this group
        case $1 in
            audit) echo audit ;;
            dispatch) echo dispatch readers ;;
            reset) echo readers audit ;;
            steps) echo variant-readers dispatch readers audit ;;
            variant) echo variant-readers ;;
        esac
    }
    all='audit dispatch reset steps variant'
    refused=0
    refuse() { # GROUP: every mode with this group refuses the present files
        for mode in $(modes "$1"); do ask reject "$mode"; done
        refused=$((refused + 1))
    }
    accept() { for mode in audit readers dispatch variant-readers; do ask check "$mode"; done; }
    # First without the retired scripts, then with their last versions.
    for state in absent present; do
        if [ "$state" = present ]; then
            for name in $(jq -r '.dispatch, .reset, .steps, .variant | .retired | keys[]' "$plan"); do
                cp "$last/reconciliation/$name" checkout/
            done
        fi
        accept
        for group in $all; do
            for name in $(jq -r --arg g "$group" '.[$g].retired | keys[]' "$plan"); do
                # Another version, the archived one, a folder or a link.
                [ "$state" = absent ] || mv "checkout/$name" held
                { [ "$state" = absent ] || cat held; echo; } >"checkout/$name"
                refuse "$group"
                rm "checkout/$name"
                mkdir "checkout/$name"
                refuse "$group"
                rmdir "checkout/$name"
                ln -s "$last/reconciliation/$name" "checkout/$name"
                refuse "$group"
                rm "checkout/$name"
                [ "$state" = absent ] || mv held "checkout/$name"
            done
            # Another archive is refused, whether its report names the
            # changed script or not.
            for name in $(jq -r --arg g "$group" '.[$g].archived | keys[]' "$plan"); do
                mv "history/$name" held
                { cat held; echo; } >"history/$name"
                refuse "$group"
                lists
                refuse "$group"
                mv held "history/$name"
                lists
                for file in audit condition variant; do
                    jq --arg name "$name" 'del(.[$name])' "$file.files" >partial
                    mv partial "$file.files"
                done
                refuse "$group"
                lists
            done
            for folder in $(jq -r --arg g "$group" '.[$g].folders[]' "$plan"); do
                : >"checkout/$folder/added.mkt"
                refuse "$group"
                rm "checkout/$folder/added.mkt"
            done
        done
        accept
    done
    # Every native file is pinned.
    for group in $all; do
        mode=$(modes "$group")
        mode=${mode%% *}
        for name in $(jq -r --arg g "$group" '.[$g].current | keys[]' "$plan"); do
            mv "checkout/$name" held
            ask reject "$mode"
            { cat held; echo; } >"checkout/$name"
            ask reject "$mode"
            mv held "checkout/$name"
            refused=$((refused + 2))
        done
    done
    # A script that is neither listed nor retired must equal the archive.
    printf x >>checkout/thumb_condition.c
    ask reject readers
    cp history/thumb_condition.c checkout/
    printf x >>checkout/thumb_machine.c
    ask reject audit
    cp history/thumb_machine.c checkout/
    { cat "$plan"; echo; } >other
    reject readers history checkout other condition.files scripts
    accept
    echo "Checked the issued scripts with and without their retired successors and refused $((refused + 3)) changes."
fi
finished=yes
