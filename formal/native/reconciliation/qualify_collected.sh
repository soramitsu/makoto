#!/bin/sh
# Reproduce the pinned NiuePay chain qualification in a new directory.
#
# No supplied solver report or Lean object is accepted. The timing modes
# replay retained trials without running the timed links. --relink compiles
# both grouped links again with Clang and rustc. The complete qualification
# builds with the frozen compiler pair in --tools. The two benchmark readers
# are Python programs of the benchmark itself.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: qualify_collected.sh --controls'
    echo '       qualify_collected.sh --consistency --evidence DIR [--output NEW]'
    echo '       qualify_collected.sh --grouped --evidence DIR [--output NEW]'
    echo '       qualify_collected.sh --replicas --evidence DIR --output NEW [--study DIR]'
    echo '       qualify_collected.sh --relink --evidence DIR'
    echo '       qualify_collected.sh --evidence DIR --tools DIR --lean-bin DIR --output NEW'
    echo '         --unicorn-sdk DIR [--sail FILE --engine DIR] [--z3 FILE]'
}
invalid() { usage >&2; if [ -n "${1:-}" ]; then echo "$1" >&2; fi; exit 2; }
refuse() { echo "$1" >&2; exit 1; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
mode='' evidence='' output='' tools='' lean='' sail='' study=''
sdk='' engine='' z3=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --controls|--consistency|--grouped|--replicas|--relink) [ -z "$mode" ] || invalid; mode=${1#--}; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    if [ "$flag" = --z3 ]; then z3=$value; continue; fi
    value=$(absolute "$value")
    case $flag in
        --evidence) evidence=$value ;;
        --output) output=$value ;;
        --tools) tools=$value ;;
        --lean-bin) lean=$value ;;
        --sail) sail=$value ;;
        --study) study=$value ;;
        --unicorn-sdk) sdk=$value ;;
        --engine) engine=$value ;;
        *) invalid ;;
    esac
done
[ -z "$study" ] || [ "$mode" = replicas ] || invalid '--study requires --replicas'
case $mode in
    controls) [ -z "$evidence$output$tools$lean$sail$sdk$engine$z3" ] || invalid ;;
    consistency|grouped|replicas)
        [ -n "$evidence" ] || invalid
        [ -z "$tools$lean$sail$sdk$engine$z3" ] || invalid 'the timing checks need only the archives'
        [ "$mode" != replicas ] || [ -n "$output" ] || invalid '--replicas requires --output' ;;
    relink)
        [ -n "$evidence" ] || invalid
        [ -z "$output$tools$lean$sail$sdk$engine$z3" ] || invalid '--relink takes only --evidence' ;;
    *)  mode=full
        [ -n "$evidence" ] || invalid
        { [ -n "$tools" ] && [ -n "$lean" ] && [ -n "$output" ]; } ||
            invalid 'full qualification requires --tools, --lean-bin and --output'
        sdk=${sdk:-${UNICORN_SDK:-}} engine=${engine:-${SLEIGH_ENGINE:-}} z3=${z3:-${Z3:-z3}}
        [ -n "$sdk" ] || invalid 'full qualification requires --unicorn-sdk'
        [ -z "$sail" ] || [ -n "$engine" ] || invalid '--sail requires --engine'
        z3=$(command -v "$z3") || refuse 'Z3 is not installed' ;;
esac
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
bench=$(CDPATH='' cd -- "$here/../../../crates/makoto-cgen/benchmarks/reconciliation" && pwd)
python=${PYTHON:-python3}
plan=$here/study_reports/plan.json
links=$here/image_fields/links.sha256

work=$(mktemp -d "${TMPDIR:-/tmp}/qualify-collected.XXXXXXXX")
work=$(CDPATH='' cd -- "$work" && pwd -P)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$work
. "$here/ask_checker.sh"
mkdir "$work/tools" "$work/trials"
tool() {
    sh "$here/../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/$1" "$work/tools/${1##*/}" >&2 || return 1
    echo "$work/tools/${1##*/}"
}
# The self-hosted driver cannot read these packages yet.
compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$work/tools/$1.build" || return 1
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/tools/$1.build/" || return 1
    "${KAMOTSU:-kamotsu}" --package "$work/tools/$1.build" build >&2 || return 1
    echo "$work/tools/$1.build/target/debug/$1"
}
files=${SEGMENT_FILES:-$(tool segment_files)}
joins=${COLLECTED_CHAIN:-$(tool collected_chain)}
# The readers expect the plan with sorted keys.
ask_checker "$files" sorted "$plan" >"$work/plan"
plan=$work/plan
item() { ask_checker "$joins" item "$1" "$2"; }
# name DOCUMENT PATH ; print a plain text without its quotes.
name() {
    item "$1" "$2" >"$work/name" || return 1
    sed 's/^"\([A-Za-z0-9_-]*\)"$/\1/' "$work/name"
}
# list FILE... and members NAME FILE... ; print one JSON array or object.
list() {
    sep='['
    for one; do printf '%s' "$sep"; cat "$one" || return 1; sep=,; done
    printf ']'
}
members() {
    sep='{'
    while [ "$#" -gt 0 ]; do
        printf '%s"%s":' "$sep" "$1"
        cat "$2" || return 1
        sep=,
        shift 2
    done
    printf '}'
}
# save FILE NAME ; write one report of the output directory.
save() {
    [ ! -e "$output/$2" ] || refuse "$output/$2 exists"
    ask_checker "$files" pretty "$1" >"$work/pretty" || return
    cp "$work/pretty" "$output/$2"
}
# asked MODE DOCUMENT OUT ; ask the reader of the timing studies.
asked() {
    ask_checker "$files" sorted "$2" >"$work/request" || return 1
    ask_checker "$reports" "$1" "$work/request" "$plan" >"$3"
}

if [ "$mode" = controls ]; then
    cases=${GROUPED_REPORTS:-$(compiled grouped_reports)}
    reports=${STUDY_REPORTS:-$(compiled study_reports)}
    ask_checker "$cases" requests "$plan" >"$work/requests"
    count=$(jq length "$work/requests")
    [ "$count" -gt 0 ] || refuse 'missing timing cases'
    : >"$work/identity"
    i=0
    while [ "$i" -lt "$count" ]; do
        action=$(name "$work/requests" "[$i,0]")
        item "$work/requests" "[$i,1]" >"$work/trial"
        item "$work/requests" "[$i,1,\"blocks\"]" >"$work/blocks"
        members blocks "$work/blocks" >"$work/only"
        members trial "$work/only" >"$work/observed"
        row=$work/row$i
        case $action in
            gate) ask_checker "$joins" consistent "$work/trial" >"$row" ;;
            failures)
                asked failures "$work/observed" "$work/report"
                jq length "$work/report" >"$row" ;;
            changed)
                asked failures "$work/observed" "$work/report"
                ask_checker "$files" sorted "$work/report" >"$work/failed"
                ask_checker "$joins" consistent "$work/trial" >"$work/gate"
                list "$work/failed" "$work/gate" >"$row" ;;
            *)
                item "$work/requests" "[$i,2]" >"$work/images"
                members trial "$work/trial" images "$work/images" >"$work/observed"
                code=0
                asked validate "$work/observed" "$work/report" 2>"$work/reason" || code=$?
                if [ "$code" != 0 ]; then
                    [ "$code" = 1 ] && [ "$ask_verdict" = refused ] || refuse 'the study reader failed'
                    jq -Rsc 'rtrimstr("\n")' "$work/reason" >"$row"
                elif [ "$action" = orders ]; then
                    item "$work/report" '["identity"]' >"$work/identity"
                    item "$work/report" '["execution_order","wall","rust_first","passed"]' >"$work/wall"
                    item "$work/report" '["execution_order","cpu","makoto_first","passed"]' >"$work/cpu"
                    list "$work/wall" "$work/cpu" >"$row"
                elif [ "$action" = identity ]; then
                    item "$work/report" '["identity"]' >"$work/other"
                    if [ ! -s "$work/identity" ] || cmp -s "$work/identity" "$work/other"; then echo false >"$row"
                    else echo true >"$row"; fi
                else
                    item "$work/report" '["misses"]' >"$row"
                fi ;;
        esac
        i=$((i+1))
    done
    set --
    i=0
    while [ "$i" -lt "$count" ]; do set -- "$@" "$work/row$i"; i=$((i+1)); done
    list "$@" >"$work/rows"
    ask_checker "$files" sorted "$work/rows" >"$work/observed"
    ask_checker "$cases" check "$work/observed"
    echo
    finished=yes
    exit 0
fi

image=${MACHO_IMAGE:-$(compiled image)}
printf '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' \
    >"$work/selectors"

# version PROGRAM ; the first line that a compiler prints, as a JSON text.
version() {
    "$1" --version >"$work/heard" || return 1
    [ -s "$work/heard" ] || refuse "no version of $1"
    head -n 1 "$work/heard" >"$work/first" || return 1
    jq -Rc . "$work/first"
}
# compile FOLDER RECORD COMMAND... ; keep the command and run it there.
compile() {
    folder=$1 record=$2
    shift 2
    sep='['
    for one; do printf '%s"%s"' "$sep" "$one"; sep=,; done >"$record"
    printf ']' >>"$record"
    (cd "$folder" && "$@" >&2) || refuse "$1 failed"
}
# timed LINK ; the digest of the timed call around the batch.
timed() {
    ask_checker "$stack" caller-select "$1" "$work/index" >"$work/callers"
    ask_checker "$image" code "$1" "$work/callers" >"$work/bodies"
    ask_checker "$joins" body "$work/bodies" 0 >"$work/closure"
    ask_checker "$joins" body "$work/bodies" 1 >"$work/adapter"
    ask_checker "$joins" body "$work/bodies" 2 >"$work/batch"
    start=$(item "$work/bodies" '[0,0]')
    wrapper=$(item "$work/bodies" '[1,0]')
    target=$(item "$work/bodies" '[2,0]')
    panic=$(item "$work/bodies" '[3,0]')
    depth=$(ask_checker "$stack" frame "$work/batch")
    if [ "$depth" = 0 ]; then
        printf '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","_mk_fn7"]' >"$work/names"
        ask_checker "$image" code "$1" "$work/names" >"$work/pair"
        ask_checker "$joins" body "$work/pair" 1 >"$work/scalar"
        scalar=$(item "$work/pair" '[1,0]')
        depth=$(ask_checker "$stack" grouped-frame "$work/batch" "$work/scalar" "$target" "$scalar")
    fi
    ask_checker "$adapter" project "$wrapper" "$target" "$work/adapter" >"$work/guard"
    ask_checker "$stack" lift "$work/closure" "$start" "$wrapper" "$panic" "$here/Timed.lean.in" "$depth" >"$work/lifted"
    ask_checker "$joins" harness "$work/guard" "$work/lifted" >"$work/timed"
}
# rebuild KIND ; compile one grouped study from its retained sources and
# compare the link with both retained ones. The files are authenticated
# before each compiler reads them and once more after the link.
rebuild() {
    dir=$work/$1
    mkdir "$dir"
    cp "$work/kernel" "$dir/kernel.c"
    for part in main.rs oracles.rs selfcheck.rs timing.rs; do
        "$paths" file "$evidence/niuepay-vector/$1/$part" 524288 >"$dir/$part" 2>/dev/null || refuse 'invalid driver'
    done
    ask_checker "$joins" inputs "$1" >"$work/pins"
    ask_checker "$reports" relink-sources "$work/pins" "$plan" "$dir" >"$work/ok"
    compile "$dir" "$work/compiler" clang -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -c kernel.c -o kernel.o
    ask_checker "$reports" relink-object "$work/pins" "$plan" "$dir" >"$work/ok"
    compile "$dir" "$work/linker" rustc --edition=2021 --cfg inline_port --cfg thread_cpu -C opt-level=3 \
        -C codegen-units=1 -C lto=fat -C link-arg=kernel.o main.rs -o measure
    ask_checker "$reports" relink-object "$work/pins" "$plan" "$dir" >"$work/ok"
    link=$dir/measure
    { [ -f "$link" ] && [ ! -L "$link" ]; } || refuse 'missing or indirect measure'
    ask_checker "$image" index "$link" >"$work/index"
    printf '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","*_4main6corpus10ref_record"]' >"$work/names"
    ask_checker "$image" code "$link" "$work/names" >"$work/code"
    : >"$work/timed"
    if [ "$1" = chain ]; then timed "$link"; fi
    ask_checker "$joins" linked "$1" "$link" "$work/index" "$work/code" "$work/timed" >"$work/identity"
    for base in niuepay-vector niuepay-vector-rebuild; do
        ask_checker "$image" relink "$evidence/$base/$1/measure" "$link" "$work/selectors" >"$work/$base"
    done
    list "$work/niuepay-vector" "$work/niuepay-vector-rebuild" >"$work/images"
    item "$work/pins" '["inputs"]' >"$work/inputs"
    printf '"%s"' "$1" >"$work/kind"
    printf '"%s"' "$(digest "$link")" >"$work/rebuilt"
    printf '"%s"' "$(cat "$work/identity")" >"$work/function"
    members kind "$work/kind" inputs "$work/inputs" images "$work/images" rebuilt "$work/rebuilt" \
        batch "$work/function" compiler "$work/compiler" linker "$work/linker" >"$work/record"
    ask_checker "$reports" relink "$work/record" "$plan" >"$work/$1.report"
}
if [ "$mode" = relink ]; then
    reports=${STUDY_REPORTS:-$(compiled study_reports)}
    stack=${TIMED_CLOSURE:-$(compiled timed_closure)}
    adapter=${BATCH_ADAPTER:-$(compiled batch_adapter)}
    paths=${PATH_CONTROLS:-$(tool path_controls)}
    grouping=${GROUPED_SOURCE:-$(tool grouped_source)}
    digest() {
        if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
        else shasum -a 256 "$1" | cut -c1-64
        fi
    }
    version clang >"$work/clang"
    version rustc >"$work/rustc"
    "$paths" file "$evidence/niuepay-machine/collected/kernel.c" 65536 >"$work/emitted" 2>/dev/null || refuse 'invalid emitted C'
    ask_checker "$grouping" "$work/emitted" 41930ec098fd8b8d4d531bd22d15e8990cfc7ccc5668a635fe8fd79f7c51e306 \
        "$bench/blocked.h" c72aab979864ca77757d742c94b8b2e78ddc5f9be32acc59b18bfb97ab4a4c29 >"$work/kernel"
    rebuild chain
    rebuild slices
    members clang "$work/clang" rustc "$work/rustc" >"$work/versions"
    members versions "$work/versions" chain "$work/chain.report" slices "$work/slices.report" >"$work/report"
    ask_checker "$joins" shown "$work/report"
    finished=yes
    exit 0
fi
fields=${IMAGE_FIELDS:-$(compiled image_fields)}
# replayed FIRST SAMPLES OUT ; the benchmark reads both builds of one study.
replayed() { "$python" -OB "$bench/order_gate.py" "$1" "$1-rebuild" --samples "$2" >"$3"; }
# fresh TRIAL ROOT ; no window of 120 pairs may return in a later study.
: >"$work/seen"
fresh() {
    group=0
    for root in "$2" "$2-rebuild"; do
        group=$((group+1))
        for run in first repeat; do
            for part in slices chain_first chain_repeat; do
                key=$group/$run
                case $part in chain_*) key=$key/$part ;; esac
                ask_checker "$joins" windows "$1" "$key" "$root/$run/$part/trials.csv" >>"$work/seen" || return 1
            done
        done
    done
    ask_checker "$joins" unique "$work/seen" >"$work/unique"
}
if [ "$mode" != full ]; then
    reports=${STUDY_REPORTS:-$(compiled study_reports)}
    if [ -n "$output" ]; then mkdir "$output"; fi
    set --
    if [ "$mode" = consistency ]; then
        ask_checker "$fields" pins "$links" >"$work/pins"
        jq -c '[range(0; length; 2) as $i | .[$i:$i+2]]' "$work/pins" >"$work/images"
        i=0
        count=$(jq '.standard | length' "$plan")
        while [ "$i" -lt "$count" ]; do
            label=$(name "$plan" "[\"standard\",$i]")
            samples=120
            if [ "$label" = collected-600 ]; then samples=600; fi
            replayed "$evidence/niuepay-$label" "$samples" "$work/trials/$label"
            fresh "$work/trials/$label" "$evidence/niuepay-$label"
            set -- "$@" "$label" "$work/trials/$label"
            i=$((i+1))
        done
        names=standard
        members "$@" >"$work/studies"
        members trials "$work/studies" images "$work/images" >"$work/observed"
        asked history "$work/observed" "$work/report"
        summary=consistency.json
    else
        # links BEFORE AFTER ; compare both links of two builds.
        links() {
            for link in slices chain; do
                ask_checker "$image" relink "$1/$link/measure" "$2/$link/measure" "$work/selectors" >"$work/$link" || return 1
            done
            members slices "$work/slices" chain "$work/chain"
        }
        count=$(jq '.history | length' "$plan")
        i=0
        while [ "$i" -lt "$count" ]; do
            label=$(name "$plan" "[\"history\",$i]")
            set -- "$@" "$evidence/niuepay-$label"
            i=$((i+1))
        done
        kind=grouped names=history
        printf '[]' >"$work/links"
        if [ "$mode" = replicas ]; then
            kind=replicas names=replica_labels
            if [ -n "$study" ]; then kind=fresh; fi
            study=${study:-$evidence/niuepay-continuous}
            study=${study%/}
            links "$evidence/niuepay-vector" "$study" >"$work/links0"
            links "$evidence/niuepay-vector-rebuild" "$study-rebuild" >"$work/links1"
            list "$work/links0" "$work/links1" >"$work/links"
            set -- "$@" "$study" "$study-repeat"
        fi
        [ "$#" = "$(jq --arg names "$names" '.[$names] | length' "$plan")" ] || refuse 'incomplete study plan'
        i=0
        for root; do
            code=0
            "$python" -OB "$bench/blocked.py" --evidence "$evidence" --replay "$root" >"$work/trials/$i" || code=$?
            case $code in 0) gate=true ;; 2) gate=false ;; *) exit 1 ;; esac
            ask_checker "$joins" consistent "$work/trials/$i" >"$work/check$i"
            [ "$(cat "$work/check$i")" = "$gate" ] || refuse 'the benchmark gates differ'
            fresh "$work/trials/$i" "$root"
            i=$((i+1))
        done
        set --
        j=0
        while [ "$j" -lt "$i" ]; do set -- "$@" "$work/trials/$j"; j=$((j+1)); done
        list "$@" >"$work/studies"
        set --
        j=0
        while [ "$j" -lt "$i" ]; do set -- "$@" "$work/check$j"; j=$((j+1)); done
        list "$@" >"$work/checks"
        members trials "$work/studies" unique "$work/unique" links "$work/links" checks "$work/checks" >"$work/observed"
        asked "$kind" "$work/observed" "$work/report"
        summary=summary.json
    fi
    ask_checker "$joins" shown "$work/report" >"$work/shown"
    if [ -n "$output" ]; then
        j=0
        while [ "$j" -lt "$i" ]; do
            label=$(name "$plan" "[\"$names\",$j]")
            if [ "$mode" = consistency ]; then save "$work/trials/$label" "$label.json"
            else save "$work/trials/$j" "$label.json"; fi
            j=$((j+1))
        done
        save "$work/shown" "$summary"
    fi
    passed=$(item "$work/report" '["consistent"]')
    cat "$work/shown"
    [ "$passed" = true ] || exit 2
    finished=yes
    exit 0
fi

mkdir "$output"
output=$(CDPATH='' cd -- "$output" && pwd)
# The four studies of the chain, each with its rebuild.
studies='collected collected-order collected-600 collected-arch'
ISA_TOOLS=${ISA_TOOLS:-}
if [ -z "$ISA_TOOLS" ]; then
    ISA_TOOLS=$work/isa
    sh "$here/isa_checks/tools.sh" "$ISA_TOOLS"
fi
PATH_CONTROLS=${PATH_CONTROLS:-$(compiled path_controls)}
if [ -z "${PATH_ENTER:-}" ]; then
    PATH_ENTER=$work/tools/enter
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$PATH_ENTER"
fi
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(tool ../rup_check)}
if [ -z "${MAKOTO_STREAM_RUP:-}" ]; then
    MAKOTO_STREAM_RUP=$work/tools/stream
    "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$here/../rup.cpp" -o "$MAKOTO_STREAM_RUP"
fi
export PATH_CONTROLS PATH_ENTER MAKOTO_RUP_CHECK MAKOTO_STREAM_RUP
candidate=$evidence/niuepay-collected
chain=$candidate/chain/measure
proof=$output/proof
isa=$here/isa_checks
# observed LABEL COMMAND... ; run one checker and keep its report.
observed() {
    label=$1
    shift
    "$@" >"$work/$label" || return 1
    save "$work/$label" "$label.json"
}
observed production bash "$here/payment_verify.sh" \
    --collected "$evidence/niuepay-leading" --machine "$evidence/niuepay-machine" \
    --study "$evidence/niuepay-range-checks" --previous "$evidence/niuepay-valid-first-rust" \
    --candidate "$candidate" --repeat-archive "$candidate-rebuild" \
    --delta-archive "$evidence/7f2d9dfc-delta-arm/validation" \
    --tools "$tools" --lean-bin "$lean" --direct "$proof" --solver-timeout 600 --require-faster

# measurements ; bind the clocks and all sixteen links to the proved image.
measurements() {
    for kind in chain slices; do
        set --
        for label in $studies; do
            for suffix in '' -rebuild; do set -- "$@" "$evidence/niuepay-$label$suffix/$kind/measure"; done
        done
        if [ "$kind" = chain ]; then
            ask_checker "$fields" audit "$links" 6 1 "$proof/LinkedMachImage.lean" "$@" >"$work/integrity" || return 1
        else
            ask_checker "$fields" slices "$links" "$@" >"$work/slices" || return 1
        fi
        i=0
        for link; do
            ask_checker "$image" relink "$candidate/$kind/measure" "$link" "$work/selectors" >"$work/$kind.$i" || return 1
            i=$((i+1))
        done
    done
    i=0
    while [ "$i" -lt 8 ]; do
        members slices "$work/slices.$i" chain "$work/chain.$i" >"$work/link$i" || return 1
        i=$((i+1))
    done
    list "$work/link0" "$work/link1" "$work/link2" "$work/link3" \
        "$work/link4" "$work/link5" "$work/link6" "$work/link7" >"$work/linked" || return 1
    set --
    for label in $studies; do
        samples=120
        if [ "$label" = collected-600 ]; then samples=600; fi
        replayed "$evidence/niuepay-$label" "$samples" "$work/trials/$label" || return 1
        set -- "$@" "$label" "$work/trials/$label"
    done
    members "$@" >"$work/studies" || return 1
    list "$work/integrity" "$work/slices" "$work/studies" "$work/linked" >"$work/parts" || return 1
    ask_checker "$joins" measurements "$work/parts" "$plan"
}
measurements >"$work/measurements"
save "$work/measurements" measurements.json
observed controls sh "$here/linked_controls.sh" --image "$chain" --proof "$proof" --lean-bin "$lean"
observed steps sh "$isa/steps.sh" "$z3" "$ISA_TOOLS" "$sdk" "$chain" --mutations
observed paths sh "$isa/paths.sh" "$z3" "$ISA_TOOLS" "$chain" "$output/isa-paths" --cadical "$lean/cadical"
observed safety sh "$isa/access.sh" "$z3" "$ISA_TOOLS" "$chain" --mutations

# Exercise the joins on the checked reports, including the last rebuild.
list "$work/production" "$work/measurements" "$work/steps" "$work/paths" "$work/safety" "$work/controls" >"$work/reports"
ask_checker "$joins" summary "$work/reports" "$plan" >"$work/joined"
printf '{}' >"$work/rejected"
k=0
while [ "$k" -lt 10 ]; do
    ask_checker "$joins" control "$k" >"$work/control"
    ask_checker "$joins" edited "$work/reports" "$k" >"$work/edited"
    code=0
    ask_checker "$joins" summary "$work/edited" "$plan" >"$work/ignored" 2>"$work/reason" || code=$?
    if [ "$code" = 0 ]; then
        refuse "accepted inconsistent evidence $(jq -r 'keys[0]' "$work/control")"
    fi
    if [ "$code" != 1 ] || [ "$(cat "$work/reason")" != "$(jq -r '.[]' "$work/control")" ]; then
        cat "$work/reason" >&2
        exit 1
    fi
    ask_checker "$files" merge "$work/rejected" "$work/control" >"$work/all"
    mv "$work/all" "$work/rejected"
    k=$((k+1))
done
members rejected_bindings "$work/rejected" >"$work/refusals"
ask_checker "$files" merge "$work/joined" "$work/refusals" >"$work/summary"

if [ -n "$sail" ]; then
    observed architecture sh "$isa/regions.sh" "$z3" "$ISA_TOOLS" "$engine" "$sail" "$chain" \
        "$output/arch-proofs" --cadical "$lean/cadical" --mutations
    ask_checker "$ISA_TOOLS/relocation" plan >"$work/relocation"
    pin=$(name "$work/relocation" '["sail"]')
    list "$work/summary" "$work/measurements" "$work/safety" "$work/architecture" >"$work/reports"
    ask_checker "$joins" regions "$work/reports" "$pin" >"$work/ignored"
    sh "$isa/layout.sh" "$z3" "$ISA_TOOLS" "$chain" "$work/safety" >"$work/layout"
    ask_checker "$joins" architecture "$work/reports" "$pin" "$work/layout" >"$work/attached"
    save "$work/layout" layout.json
    observed relocated sh "$isa/relocated.sh" "$z3" "$ISA_TOOLS" "$engine" "$sail" "$chain" \
        "$output/counter-proof" "$output/relocation" "$lean" --cadical "$lean/cadical" --mutations
    ask_checker "$ISA_TOOLS/handler_checks" expected >"$work/handler"
    list "$work/attached" "$work/architecture" "$work/relocated" >"$work/reports"
    ask_checker "$files" sorted "$work/reports" >"$work/request"
    ask_checker "$files" sorted "$work/handler" >"$work/inventory"
    ask_checker "$ISA_TOOLS/relocation" attach "$work/request" "$work/inventory" >"$work/summary"
fi
save "$work/summary" summary.json
ask_checker "$joins" shown "$work/summary" >"$work/shown"
long=$(item "$work/summary" '["studies","collected-600","joint"]')
short=$(item "$work/summary" '["studies","collected-arch","joint"]')
cat "$work/shown"
if [ "$long" != 36 ] || [ "$short" != 36 ]; then exit 2; fi
finished=yes
