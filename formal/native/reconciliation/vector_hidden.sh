#!/bin/sh
# Isolate the pinned Sail model and all graph interchange files from the
# submitted archive. Only the final source files enter the output tree.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: sh vector_hidden.sh --snapshot FILE --sail FILE --image FILE --segments DIR --output NEW_DIR'
    echo '       sh vector_hidden.sh --controls [--snapshot FILE --runtime DIR --gmp DIR --image FILE [--cached-object FILE]]'
    echo '       sh vector_hidden.sh --dispatch --snapshot FILE --support FILE --output NEW_FILE'
}
bad() { usage >&2; exit 2; }
snapshot='' sail='' image='' segments='' out='' runtime='' gmp='' object='' support=''
mode=audit
while test "$#" -gt 0; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --controls|--dispatch) test "$mode" = audit || bad; mode=${1#--}; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -gt 1 || bad; opt=$1 value=$2; shift 2 ;;
        *) bad ;;
    esac
    test -n "$value" || bad
    case "$opt" in
        --snapshot) snapshot=$value ;;
        --sail) sail=$value ;;
        --image) image=$value ;;
        --segments) segments=$value ;;
        --output) out=$value ;;
        --runtime) runtime=$value ;;
        --gmp) gmp=$value ;;
        --cached-object) object=$value ;;
        --support) support=$value ;;
        *) bad ;;
    esac
done
case "$mode" in
    controls)
        test -z "$out$sail$segments$support" || bad
        if test -n "$image$snapshot$runtime$gmp$object"; then
            test -n "$image" && test -n "$snapshot" && test -n "$runtime" && test -n "$gmp" || bad
        fi ;;
    dispatch)
        test -n "$snapshot" && test -n "$out" && test -n "$support" || bad
        test -z "$sail$image$segments$runtime$gmp$object" || bad ;;
    audit)
        test -n "$snapshot" && test -n "$out" && test -n "$image" && test -n "$segments" && test -n "$sail" || bad
        test -z "$runtime$gmp$object$support" || bad ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
read_c=${HIDDEN_SOURCES:-$(tool hidden_sources)}
graph=${HIDDEN_GRAPH:-$(tool hidden_graph)}
if test "$mode" = controls; then
    printf changed >"$work/bad"
    "$read_c" observations "$work/bad" >"$work/observations"
    count=$("$graph" observations "$work/observations")
    if test -z "$snapshot"; then
        printf '{\n  "observations": %s\n}\n' "$count"
        exit 0
    fi
    "$read_c" live-image "$image" >"$work/image"
fi
snap=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
"$snap" snapshot "$snapshot" "$work"
gzip -dc "$work/armv9.c.gz" >"$work/model"
"$snap" model "$work/model" "$work"
model=$work/armv9.c
if test "$mode" = controls; then
    "$read_c" live-model "$model" >/dev/null
    "$snap" runtime "$runtime" "$work"
    cp "$here/hidden_graph/controls.c" "$here/vector_sail.c" "$work/"
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
    if test -n "$object"; then
        "$read_c" object "$object" >"$work/armv9.o"
    else
        (cd "$work"; clang -I "$gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c)
    fi
    (cd "$work"; clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 -o controls controls.c armv9.o \
        elf.c rts.c sail.c sail_failure.c -L "$gmp/lib" -lgmp -lz)
    "$graph" plan >"$work/plan"
    "$read_c" trial "$work/image" "$work/plan" 0 >"$work/opening"
    for i in 1 2 3 4; do
        "$read_c" trial "$work/image" "$work/plan" "$i" >"$work/input"
        "$work/controls" <"$work/input" >"$work/$i"
    done
    "$graph" trials "$work/opening" "$work/1" "$work/2" "$work/3" "$work/4" >"$work/digest"
    "$read_c" live-report "$work/digest"
    exit 0
fi
render() {
    "$read_c" registers "$1" >"$work/register-columns"
    "$graph" registers "$work/register-columns" >"$work/HiddenRegisters.lean"
    "$read_c" graph "$1" >"$work/graph-columns"
    "$graph" graph "$work/graph-columns" >"$work/HiddenGraph.lean"
}
if test "$mode" = dispatch; then
    planes=${DISPATCH_PLANES:-$(tool dispatch_planes)}
    "$read_c" support "$support" >"$work/archive"
    render "$work/archive"
    "$read_c" archived "$work/archive" "$work/HiddenRegisters.lean" "$work/HiddenGraph.lean" >"$work/sites"
    "$read_c" selector "$model" >"$work/selector"
    "$planes" modes "$work/selector" >"$work/modes"
else
    "$read_c" decoder "$sail" >"$work/instrs64.sail"
    "$read_c" image "$image" >"$work/image"
    "$read_c" sites "$work/image" "$segments" >"$work/sites"
    masks=${SAIL_MASKS:-$(tool sail_masks)}
    "$masks" table "$work/instrs64.sail" >"$work/sail"
fi
"$read_c" references "$model" >"$work/refs"
"$read_c" projection "$model" >"$work/projection"
"$read_c" labels "$work/projection" >"$work/labels"
"$read_c" tests "$work/projection" >"$work/tests"
"$graph" guards "$work/tests" >"$work/answers"
if test "$mode" = dispatch; then
    "$read_c" partition "$work/refs" "$work/labels" "$work/answers" "$work/sites" >"$work/net"
else
    "$read_c" scope "$work/refs" "$work/labels" "$work/answers" "$work/sites" "$work/sail" >"$work/net"
fi
"$graph" narrow "$work/net" >"$work/narrow"
"$graph" broad "$work/net" >"$work/broad"
"$read_c" inventory "$work/net" "$work/narrow" "$work/broad" >"$work/packet"
"$graph" inventory "$work/packet" >"$work/graph"
"$read_c" report "$work/refs" "$work/net" "$work/narrow" "$work/broad" "$work/graph" "$work/sites" >"$work/report"
if test "$mode" = audit; then
    render "$work/report"
    "$read_c" record "$work/report" "$work/image" "$work/HiddenRegisters.lean" "$work/HiddenGraph.lean" >"$work/registers.json"
    mkdir -- "$out"
    cp "$work/HiddenRegisters.lean" "$work/HiddenGraph.lean" "$work/registers.json" "$out/"
    "$read_c" summary "$work/report"
    exit 0
fi
"$read_c" edges "$work/net" "$work/graph" "$work/labels" "$work/answers" "$work/modes" >"$work/edges"
for i in 0 1 2 3; do "$read_c" column "$work/edges" "$i" >"$work/edge-$i"; done
"$graph" chunks "$work/edge-0" >"$work/ordinary"
"$graph" chunks "$work/edge-1" >"$work/gated"
"$read_c" compare "$work/archive" "$work/report" "$work/ordinary" "$work/gated" >/dev/null
"$planes" source "$work/edge-2" "$work/edge-3" >"$work/dispatch"
"$read_c" dispatch "$work/dispatch" "$out"
