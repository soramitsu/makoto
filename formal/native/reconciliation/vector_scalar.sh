#!/bin/sh
# Check the scalar function that finishes a grouped batch, _mk_fn7.
#   vector_scalar.sh [--result|--selector] --image FILE --kind chain|slices [--mutations]
#   vector_scalar.sh [--result|--selector] --controls
#   vector_scalar.sh --controls ROOT
# ROOT holds the retained images chain/measure and slices/measure. The
# image is data. Z3 answers through solver_terms, and nothing here runs
# the code under test.
set -eu
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { sed -n '3,5s/^# *//p' "$0" >&2; exit 2; }
stop() { echo "$1" >&2; exit 1; }
suite=access image='' kind='' edits='' controls='' root=''
while test "$#" -gt 0; do
    case $1 in
        --result|--selector) test "$suite" = access || usage; suite=${1#--}; shift ;;
        --image) test "$#" -gt 1 || usage; image=$2; shift 2 ;;
        --kind) test "$#" -gt 1 || usage; kind=$2; shift 2 ;;
        --mutations) edits=--mutations; shift ;;
        --controls)
            controls=1
            shift
            if test "$#" = 1 && test "$suite" = access; then root=$1; shift; fi ;;
        *) usage ;;
    esac
done
if test -n "$controls"; then test -z "$image$kind$edits" || usage
else case $kind in chain|slices) test -n "$image" || usage ;; *) usage ;; esac; fi
near=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
here=$near/scalar_suffix
z3=${Z3:-z3}
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
. "$here/tools.sh"
scalar=${SCALAR_SUFFIX:-$(tool scalar_suffix)}
export SCALAR_SUFFIX="$scalar"

# The reports of both retained images, reduced to six counts each.
if test -n "$root"; then
    paths=${VECTOR_PATHS:-$(tool vector_paths)}
    export VECTOR_PATHS="$paths"
    for kind in chain slices; do
        sh "$0" --image "$root/$kind/measure" --kind "$kind" --mutations >"$dir/$kind"
    done
    reply "$scalar" retained "$dir/chain" "$dir/slices" >"$dir/observed"
    reply "$paths" check retained "$dir/observed"
    echo
    finished=yes
    exit 0
fi

# The recorded requests, each answered by the proof code itself.
if test -n "$controls"; then
    : >"$dir/code"
    echo '[]' >"$dir/plan"
    if test "$suite" = access; then
        reader=${VECTOR_PATHS:-$(tool vector_paths)}
        name=scalar
        reply "$reader" fixture scalar "$near/vector_paths/fixtures/scalar.hex" >"$dir/code"
    else
        reader=${VECTOR_CHECKS:-$(tool vector_checks)}
        name=$suite
    fi
    if test "$suite" = result; then
        results=${SUFFIX_RESULTS:-$(tool suffix_results)}
        reply "$results" controls >"$dir/plan"
    fi
    reply "$reader" requests "$name" >"$dir/requests"
    mkdir "$dir/parts"
    solved observe "$dir/parts" "$name" "$dir/requests" "$dir/code" "$dir/plan"
    # A sum of the sampler is a fragment that path_schedule judges.
    if test "$suite" = selector; then schedule=${PATH_SCHEDULE:-$(tool path_schedule)}; fi
    before='['
    while read -r row; do
        printf '%s' "$before"
        before=,
        case $row in
            fragment\ *)
                text=$(summed "$dir/parts/${row#fragment }")
                if test -n "$text"; then printf '"%s"' "$text"; else printf null; fi ;;
            *) printf '%s' "$row" ;;
        esac
    done <"$dir/parts/0.rows" >"$dir/observed"
    printf ']' >>"$dir/observed"
    reply "$reader" check "$name" "$dir/observed"
    echo
    finished=yes
    exit 0
fi

# One regular file of at most 1 MiB, read once.
test -f "$image" && test ! -L "$image" || stop 'grouped image'
head -c 1048577 <"$image" >"$dir/image" || stop 'grouped image'
test "$(wc -c <"$dir/image")" -le 1048576 || stop 'grouped image'
images=${MACHO_IMAGE:-$(tool image)}
# Each name is a suffix that one symbol of the image must have.
printf '%s\n' '["*_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","*_mk_fn7"]' >"$dir/names"
reply "$images" code "$dir/image" "$dir/names" >"$dir/selected"
reply "$scalar" bodies "$kind" "$dir/selected" >"$dir/bodies"
read -r start base <"$dir/bodies"
tail -c "+$(($(head -n 1 "$dir/bodies" | wc -c)+1))" "$dir/bodies" >"$dir/linked"
head -c 1688 "$dir/linked" >"$dir/batch"
tail -c +1689 "$dir/linked" >"$dir/scalar"
frames=${TIMED_CLOSURE:-$(tool timed_closure)}
depth=$("$frames" grouped-frame "$dir/batch" "$dir/scalar" "$start" "$base")
fields=${IMAGE_FIELDS:-$(tool image_fields)}
reply "$images" index "$dir/image" >"$dir/index"
size=$(reply "$scalar" text-size "$dir/index")
reply "$fields" grouped "$size" "$dir/image" >"$dir/layout"
test "$depth" = 1088 || stop 'wrong joint frame'
echo "$start $base $kind" >"$dir/place"
if test -n "$edits"; then sh "$here/check.sh" "$suite" "$dir" "$edits"; else sh "$here/check.sh" "$suite" "$dir"; fi
finished=yes
