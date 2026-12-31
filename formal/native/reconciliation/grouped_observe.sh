#!/bin/sh
# usage: grouped_observe.sh kernel|regions|chain|slices EVIDENCE DIR [SAIL PROOFS]
# Fill DIR for grouped_project. "kernel" writes the replayed release and its
# specialized C, "regions" the two functions of all four links. "chain" and
# "slices" read DIR/requests, bind the link and its rebuild and collect the
# reports of every requested check. The links stay data. PYTHON runs the
# checks of the scalar fallback. UNICORN_SDK names the Unicorn folder and
# SLEIGH_ENGINE the output of pcode_effects/engine.sh.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: grouped_observe.sh kernel|regions|chain|slices EVIDENCE DIR [SAIL PROOFS]' >&2; exit 2; }
fail() { echo "$1" >&2; exit 1; }
case $#-${1-} in
    3-kernel|3-regions) sail='' proofs='' ;;
    5-chain|5-slices) sail=$4 proofs=$5 ;;
    *) usage ;;
esac
kind=$1 evidence=$2 out=$3
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/grouped-observe.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$dir
. "$here/ask_checker.sh"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
mkdir "$dir/tools"
tool() {
    sh "$here/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$dir/tools/$1" >&2 || return 1
    echo "$dir/tools/$1"
}
# The self-hosted driver cannot read every package yet. Kamotsu builds the others.
compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$dir/tools/$1.build"
    cp -R "$src/src" "$src/Kamotsu.toml" "$dir/tools/$1.build/"
    "${KAMOTSU:-kamotsu}" --package "$dir/tools/$1.build" build >&2 || return 1
    echo "$dir/tools/$1.build/target/debug/$1"
}
# filled FILE ; a report without a byte is a failure of its script.
filled() { [ -s "$1" ] || fail 'invalid Core inputs'; }
# save NAME FILE ; no observation replaces an earlier one.
save() {
    if [ -e "$out/$1" ]; then fail "existing observation $1"; fi
    cp "$2" "$out/$1"
}
PATH_CONTROLS=${PATH_CONTROLS:-$(tool path_controls)}
export PATH_CONTROLS

if [ "$kind" = kernel ]; then
    grouping=${GROUPED_SOURCE:-$(tool grouped_source)}
    bash "$here/adaptive_rows.sh" "$evidence/niuepay-machine" --accepted collected >"$dir/release"
    filled "$dir/release"
    jq -acj . "$dir/release" >"$dir/original"
    save original "$dir/original"
    "$PATH_CONTROLS" file "$evidence/niuepay-machine/collected/kernel.c" 65536 >"$dir/emitted" 2>/dev/null ||
        fail 'invalid emitted C'
    ask_checker "$grouping" "$dir/emitted" 41930ec098fd8b8d4d531bd22d15e8990cfc7ccc5668a635fe8fd79f7c51e306 \
        "$here/../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.h" \
        c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 >"$dir/kernel"
    save kernel "$dir/kernel"
    finished=yes
    exit 0
fi

MACHO_IMAGE=${MACHO_IMAGE:-$(compiled image)}
VECTOR_TRIALS=${VECTOR_TRIALS:-$(tool vector_trials)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(compiled timed_closure)}
export MACHO_IMAGE VECTOR_TRIALS TIMED_CLOSURE
if [ "$kind" = regions ]; then
    i=0
    : >"$dir/images"
    for suffix in '' -rebuild; do
        for name in chain slices; do
            sh "$here/grouped_image.sh" "$evidence/niuepay-vector$suffix/$name/measure" "$name" "$dir/link$i"
            save "batch$i" "$dir/link$i/batch"
            save "scalar$i" "$dir/link$i/scalar"
            digest "$dir/link$i/image" >>"$dir/images"
            i=$((i+1))
        done
    done
    jq -Rnj -c '[inputs]' "$dir/images" >"$dir/list"
    save images "$dir/list"
    finished=yes
    exit 0
fi

sdk=${UNICORN_SDK:?set UNICORN_SDK to the installed Unicorn folder}
VECTOR_CHECKS=${VECTOR_CHECKS:-$(compiled vector_checks)}
IMAGE_FIELDS=${IMAGE_FIELDS:-$(compiled image_fields)}
RETAIL_LINK=${RETAIL_LINK:-$(compiled retail_link)}
IMAGE=$MACHO_IMAGE IMAGE_TOOL=$MACHO_IMAGE
export VECTOR_CHECKS IMAGE_FIELDS RETAIL_LINK IMAGE IMAGE_TOOL
catalog=$here/study_reports/plan.json
image=$evidence/niuepay-vector/$kind/measure
if [ "$kind" = chain ]; then caller=${LINKED_CALLER:-$(tool linked_caller)}; export LINKED_CALLER="$caller"; fi
i=0
for suffix in '' -rebuild; do
    path=$evidence/niuepay-vector$suffix/$kind/measure
    "$PATH_CONTROLS" file "$path" 1048576 >"$dir/image$i" 2>/dev/null || fail 'grouped binary'
    [ "$(digest "$dir/image$i")" = "$(jq -r ".images[$i].$kind" "$catalog")" ] || fail 'changed grouped image'
    sh "$here/vector_control.sh" --kind "$kind" --before "$evidence/niuepay-collected/$kind/measure" \
        --after "$path" >"$dir/controls"
    filled "$dir/controls"
    ask_checker "$MACHO_IMAGE" index "$dir/image$i" >"$dir/index"
    # No other symbol may end with the name of the batch.
    name=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
    echo "[\"*$name\"]" >"$dir/ending"
    ask_checker "$MACHO_IMAGE" code "$dir/image$i" "$dir/ending" >"$dir/only" 2>/dev/null ||
        fail "ambiguous or absent timing symbol $name"
    sh "$here/grouped_image.sh" "$dir/image$i" "$kind" "$dir/link$i"
    ask_checker "$IMAGE_FIELDS" grouped "$(jq '.sections[.text][3]' "$dir/index")" "$dir/image$i" >/dev/null
    if [ "$kind" = chain ]; then
        ask_checker "$VECTOR_CHECKS" link-layout "$dir/image$i" "$dir/index" >/dev/null
        ask_checker "$VECTOR_CHECKS" canonical "$dir/image$i" >/dev/null
        ask_checker "$caller" constants "$dir/image$i" "$dir/index" >/dev/null
    fi
    # The code file has two records: an address and the bytes at it.
    start=$(od -An -v -tu8 -j0 -N8 "$dir/link$i/code" | tr -d ' ')
    base=$(od -An -v -tu8 -j1696 -N8 "$dir/link$i/code" | tr -d ' ')
    echo null >"$dir/same"
    if [ "$i" = 1 ]; then
        echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$dir/names"
        ask_checker "$MACHO_IMAGE" relink "$image" "$path" "$dir/names" >"$dir/same"
    fi
    jq -acj -n --arg kind "$kind" --argjson index "$i" --argjson start "$start" --argjson base "$base" \
        --slurpfile controls "$dir/controls" --slurpfile same "$dir/same" \
        '[$kind,$index,$start,$base,1088,$controls[0]] + (if $index == 1 then $same else [] end)' >"$dir/info$i"
    save "link$i" "$dir/info$i"
    save "image$i" "$dir/image$i"
    save "batch$i" "$dir/link$i/batch"
    save "scalar$i" "$dir/link$i/scalar"
    i=$((i+1))
done

# Each report is one run of a checker with its own solver or emulator.
report() {
    case $1 in
        entry|step|commit) sh "$here/vector_proof/run.sh" "$1" --image "$image" --kind "$kind" --mutations ;;
        scalar) "${PYTHON:-python3}" -OB "$here/vector_scalar.py" --image "$image" --kind "$kind" --mutations ;;
        result|selector)
            "${PYTHON:-python3}" -OB "$here/vector_scalar.py" "--$1" --image "$image" --kind "$kind" --mutations ;;
        caller) sh "$here/vector_caller.sh" --image "$image" --kind "$kind" --mutations ;;
        execution) sh "$here/vector_execution.sh" --sdk "$sdk" --image "$image" --kind "$kind" ;;
        fields) sh "$here/vector_fields.sh" --image "$image" --kind "$kind" --sail "$sail" --mutations ;;
        isa)
            sh "$here/vector_isa.sh" --image "$image" --kind "$kind" --sail "$sail" --proof "$proofs/$kind" \
                --engine "${SLEIGH_ENGINE:?set SLEIGH_ENGINE to the output of pcode_effects/engine.sh}" \
                --unicorn-sdk "$sdk" ;;
        caller_isa)
            sh "$here/vector_caller.sh" --isa --image "$image" --kind "$kind" --sail "$sail" --proof "$proofs/caller" \
                --engine "${SLEIGH_ENGINE:?set SLEIGH_ENGINE to the output of pcode_effects/engine.sh}" ;;
        retail) sh "$here/retail_link/run.sh" --unicorn "$sdk" "$image" ;;
        fixture)
            sh "$here/closure_emulator.sh" --unicorn-sdk "$sdk" --image "$image" --kind "$kind" --mutations ;;
        *) fail 'unknown grouped check' ;;
    esac
}
filled "$out/requests"
: >"$dir/paths"
: >"$dir/others"
for part in 0 1; do
    jq -r ".[$part][]" "$out/requests" >"$dir/names$part"
    while IFS= read -r name; do
        report "$name" >"$dir/report" </dev/null
        filled "$dir/report"
        if [ "$part" = 0 ]; then list=$dir/paths; else list=$dir/others; fi
        jq -ac --arg name "$name" '{($name): .}' "$dir/report" >>"$list"
    done <"$dir/names$part"
done
jq -acj -n --slurpfile paths "$dir/paths" --slurpfile others "$dir/others" \
    '{paths:($paths | add // {})} + ($others | add // {})' >"$dir/reports"
save reports "$dir/reports"
finished=yes
