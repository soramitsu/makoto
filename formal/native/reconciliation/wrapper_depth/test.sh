#!/bin/sh
# test.sh [READER] [--archive ISSUED LAST]: check the depth reader on its
# fixtures. ISSUED is this folder's parent in the revision that issued the
# archives (75826d8b), LAST is formal/native in the last revision with the
# Python drivers (aa82bf758). With them also check the pins of the drivers
# that replay the archives in this checkout.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --archive ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/wrapper_depth
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
archive='' last=''
if [ "$#" -gt 0 ]; then
    if [ "$#" != 3 ] || [ "$1" != --archive ]; then
        echo 'usage: test.sh [READER] [--archive ISSUED LAST]' >&2
        exit 2
    fi
    archive=$(CDPATH='' cd -- "$2" && pwd)
    last=$(CDPATH='' cd -- "$3" && pwd)/reconciliation
fi
cd "$tmp"
pins=$here/../top_depth.json
# The committed references are the query, unmodified Lean 4.30 process
# log, and audited report from the original five authenticated inputs.
"$bin" queries "$pins" >actual.lean
cmp "$here/queries.lean" actual.lean
i=0
while [ "$i" -lt 12 ]; do
    : >"$i"
    i=$((i+1))
done
jq -j '.[12].output' "$here/commands.json" >./12
"$bin" log . 12 0 >commands
cmp "$here/commands.json" commands
"$bin" ledger "$pins" 12 >actual.json
jq '.axioms' "$here/report.json" >expected
cmp expected actual.json
# A failed kernel step preserves the actual exit code and diagnostics.
printf 'invalid proof\r\n' >./1
"$bin" log . 1 17 >partial
jq -e 'length==2 and .[1].status==17 and .[1].output=="invalid proof\n"' partial >/dev/null
refuse() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$reason" errors
}
sed '1s/propext/sorryAx/' 12 >changed
refuse 'unexpected axiom' ledger "$pins" changed
sed '1s/source_ranked/generated_ranked/' 12 >changed
refuse 'unexpected proof output' ledger "$pins" changed
sed '$d' 12 >changed
refuse 'missing proof check' ledger "$pins" changed
cat 12 12 >changed
refuse 'unexpected proof output' ledger "$pins" changed
sed 's/seven_sufficient/seven_omitted/' "$pins" >changed
refuse 'changed depth inputs' queries changed
mkdir corrected
cp "$here/../TopControl.lean" corrected/
echo 'altered' >corrected/TopWrappers.lean
refuse 'unexpected module TopWrappers' prepare "$pins" corrected "$here/.."
echo 'Matched the 13 Lean command records and ten-theorem ledger, and refused six altered inputs.'
if [ -n "$archive" ]; then
    mkdir prior current
    cp "$archive/top_control.py" "$archive/top_variant.py" "$archive/top_depth.py" "$archive/top_native.py" prior/
    mkdir -p current/step_control/src
    drivers='top_control.sh step_host.sh proof_host.sh step_control/Kamotsu.toml step_control/plan.json
        step_control/variant.json step_control/condition.json step_control/reset.json'
    for file in "$here"/../step_control/src/*; do drivers="$drivers step_control/src/${file##*/}"; done
    for file in $drivers top_variant.sh; do cp "$here/../$file" "current/$file"; done
    mkdir -p current/top_probes/src
    for file in src/main.mkt Kamotsu.toml abi.json; do
        cp "$here/../top_probes/$file" "current/top_probes/$file"
        cp "$here/../top_probes/$file" "current/top_probes.${file##*.}"
    done
    mkdir -p current/wrapper_repair/src
    for file in src/main.mkt Kamotsu.toml plan.json corrected.lean.in; do
        cp "$here/../wrapper_repair/$file" "current/wrapper_repair/$file"
        ext=${file##*.}
        if [ "$ext" = in ]; then ext=lean.in; fi
        cp "$here/../wrapper_repair/$file" "current/wrapper_repair.$ext"
    done
    # The variant reader takes a flat copy of the probe readers and the
    # folder of this checkout. Here both are the same folder.
    archived() { # MODE
        native=
        [ "$1" = control-archive ] || native=current
        "$bin" "$1" "$pins" prior current ${native:+"$native"}
    }
    rejects() { # MODE
        rc=0
        archived "$1" >output 2>errors || rc=$?
        if [ "$rc" != 1 ] || [ -s output ] || ! grep -Fqx 'invalid depth proof' errors; then
            echo "$1 accepted $2" >&2
            exit 1
        fi
        refused=$((refused + 1))
    }
    accepts() {
        for mode in variant-archive control-archive; do
            archived "$mode" >result
            grep -qx ok result
        done
    }
    # changed FILE MODE...: another first byte and an additional line.
    changed() {
        file=$1
        shift
        mv "$file" saved
        { printf '~'; tail -c +2 saved; } >"$file"
        if cmp -s saved "$file"; then echo "$file did not change" >&2; exit 1; fi
        for mode do rejects "$mode" "a changed $file"; done
        { cat saved; echo; } >"$file"
        for mode do rejects "$mode" "a longer $file"; done
        mv saved "$file"
    }
    # altered FILE MODE...: also leave out the file.
    altered() {
        mv "$1" held
        for mode do
            [ "$mode" = "$1" ] || rejects "$mode" "a tree without $1"
        done
        mv held "$1"
        changed "$@"
    }
    refused=0
    # The checkout may lack the two Python drivers of the present side.
    accepts
    # A copy must have the last bytes. The archived version is another one.
    for file in top_control.py top_variant.py; do
        modes=variant-archive
        [ "$file" = top_variant.py ] || modes='variant-archive control-archive'
        cp "prior/$file" "current/$file"
        for mode in $modes; do rejects "$mode" "the archived $file"; done
        rm "current/$file"
        mkdir "current/$file"
        for mode in $modes; do rejects "$mode" "a folder $file"; done
        rmdir "current/$file"
        ln -s "$last/$file" "current/$file"
        for mode in $modes; do rejects "$mode" "a link $file"; done
        rm "current/$file"
        cp "$last/$file" current/
        # shellcheck disable=SC2086
        changed "current/$file" $modes
    done
    accepts
    for file in prior/top_variant.py prior/top_depth.py current/top_probes.mkt current/top_probes.toml \
                current/top_probes.json current/wrapper_repair.mkt current/wrapper_repair.toml \
                current/wrapper_repair.json current/wrapper_repair.lean.in current/top_variant.sh; do
        altered "$file" variant-archive
    done
    for file in current/top_probes/src/main.mkt current/top_probes/Kamotsu.toml current/top_probes/abi.json \
                current/wrapper_repair/src/main.mkt current/wrapper_repair/Kamotsu.toml \
                current/wrapper_repair/plan.json current/wrapper_repair/corrected.lean.in; do
        altered "$file" control-archive
    done
    for file in prior/top_control.py prior/top_native.py; do altered "$file" variant-archive control-archive; done
    for file in $drivers; do altered "current/$file" variant-archive control-archive; done
    # The package manager compiles every file beside the pinned sources.
    for extra in extra.mkt main.mkt.orig; do
        echo '// extra' >"current/step_control/src/$extra"
        for mode in variant-archive control-archive; do rejects "$mode" "the additional source $extra"; done
        rm "current/step_control/src/$extra"
    done
    mkdir current/step_control/src/more
    for mode in variant-archive control-archive; do rejects "$mode" 'an additional folder'; done
    rmdir current/step_control/src/more
    accepts
    echo "Checked both historical readers and refused $refused changed, missing or additional files."
fi
finished=yes
