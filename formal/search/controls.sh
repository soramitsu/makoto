#!/usr/bin/env bash
# Stage an isolated checkout and run the compiler processes. The Makoto
# driver selects the sites, changes the source and judges the observations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
usage() {
    echo 'Usage: bash controls.sh --work DIR [--only NAME ...] [--jobs N] [--step N]'
}
bad() { usage >&2; exit 2; }
jobs=8
step=100
work=
names=()
while (($#)); do
    case $1 in
        --work) (($# >= 2)) || bad; work=$2; shift 2 ;;
        --jobs) (($# >= 2)) || bad; jobs=$2; shift 2 ;;
        --step) (($# >= 2)) || bad; step=$2; shift 2 ;;
        --only)
            shift
            (($#)) && [[ $1 != -* ]] || bad
            while (($#)) && [[ $1 != -* ]]; do names+=("$1"); shift; done ;;
        -h|--help) usage; exit 0 ;;
        *) bad ;;
    esac
done
[[ -n $work && $jobs =~ ^[1-9][0-9]*$ ]] || bad
mkdir -p -- "$work"
work=$(cd "$work" && pwd -P)
tmp=$(mktemp -d "$work/.makoto-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
driver=$(sh "$here/controls/build.sh" "$tmp")
if ((${#names[@]} == 0)); then
    "$driver" names >"$tmp/names"
    while IFS= read -r key; do names+=("$key"); done <"$tmp/names"
fi
for key in "${names[@]}"; do
    "$driver" plan "$key" "$step" >"$tmp/plan"
    mv "$tmp/plan" "$tmp/plan-$key"
done
src=$tmp/source
mkdir "$src"
(
    cd "$root"
    rsync -a --exclude=.lake --exclude=target --exclude=__pycache__ --exclude='.makoto-controls.*' \
        Cargo.toml Cargo.lock crates std examples formal kotowari docs "$src/"
)
# Build the generator once with the original compiler. Testing a changed
# compiler must never change the inputs or decide whether a fault counts.
MAKOTO_PROGRAMS=$(sh "$here/programs/build.sh" "$tmp")
export MAKOTO_PROGRAMS
MAKOTO_SEARCH_RUNNER=$(sh "$here/runner/build.sh" "$tmp")
export MAKOTO_SEARCH_RUNNER
missed=0
for key in "${names[@]}"; do
    {
        read -r file family _
        "$driver" patch "$key" "$src/$file" >"$tmp/changed"
        mv "$src/$file" "$tmp/original"
        mv "$tmp/changed" "$src/$file"
        (
            cd "$src"
            CARGO_TARGET_DIR="$tmp/target" cargo build --release --locked --offline -q -p kamotsu -p makotoc
        ) </dev/null
        # Refresh the timestamp so the next build observes the restoration.
        mv "$tmp/original" "$src/$file"
        touch "$src/$file"
        bin=$tmp/target/release
        args=(--compiler "$bin/kamotsu" --family "$family" --jobs "$jobs")
        if [[ $family == compiled ]]; then args+=(--driver "$bin/makotoc"); fi
        found=0
        while read -r first end boundary; do
            report=$tmp/search.json
            rm -f "$report"
            status=0
            bash "$here/search.sh" "${args[@]}" --seeds "$first" "$end" --report "$report" \
                </dev/null >/dev/null || status=$?
            # A search that finds a fault exits 1 and still writes its report.
            if ((status > 1)) || [[ ! -s $report ]]; then
                echo "$key: search failed for seeds $first to $end (exit $status)" >&2
                exit 1
            fi
            status=0
            "$driver" outcome "$key" "$boundary" "$report" || status=$?
            mv "$report" "$work/$key.json"
            if ((status == 0)); then found=1; break; fi
            if ((status != 3)); then exit "$status"; fi
        done
        if ((found == 0)); then
            "$driver" miss "$key"
            missed=1
        fi
    } <"$tmp/plan-$key"
done
exit "$missed"
