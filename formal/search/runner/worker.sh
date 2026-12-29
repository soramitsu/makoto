#!/usr/bin/env bash
# One process per seed. The Makoto runner decides which functions to
# retain, when a refusal is retryable, and what each process observed.
set -euo pipefail
runner=$1 generator=$2 family=$3 compiler=$4 driver=$5
limit=$6 work=$7 stage=$8 seed=$9
here=$(cd "$(dirname "$0")" && pwd -P)
job=$stage/jobs/$seed
root=$work/$family-$seed
source_file=$root/src/main.mkt
mkdir "$job"
mkdir -p "$root/src"
cp "$here/package.toml.in" "$root/Kamotsu.toml"
: >"$job/marks"
claims=0
tried=-
verdict=$job/verdict
finish() {
    "$runner" record "$seed" "$claims" "$tried" "$verdict" "$job/marks" >"$job/record"
    mv "$job/record" "$stage/rows/$seed"
    rm -rf "$job"
    exit 0
}

# Status 3 is a final refusal or fault, 4 a retryable proof refusal.
# Other errors are failures of the observer and must abort the run.
observe() {
    decision=0
    "$runner" "$@" >"$verdict" || decision=$?
    case $decision in 0|3|4) ;; *) exit "$decision";; esac
}
invoke() {
    code=0
    if [[ $limit == 0 ]]; then
        code=124
    else
        timeout "$limit" /usr/bin/env -i PATH=/usr/bin:/bin HOME="$work" \
            KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=1 "$@" >"$job/out" 2>"$job/err" || code=$?
    fi
    if ((code == 124)); then
        claims=0
        observe timeout
        finish
    fi
    # Shell signal exits are 128+signal. Match the subprocess status
    # in reports for programs stopped by a sanitizer or a signal.
    if ((code > 128 && code < 193)); then code=$((128-code)); fi
}

coverage() {
    invoke "$compiler" --package "$root" --message-format json proof-coverage
    observe coverage "$job/out" "$job/err"
    if ((decision)); then finish; fi
    mv "$verdict" "$job/obligations"
}
interpret() {
    invoke "$compiler" --package "$root" run
    observe status "$code" "$job/err"
    if ((decision == 0)); then mv "$job/out" "$job/expected"; fi
}

case $family in
    data)
        "$generator" data "$seed" "$here/../programs/templates/data.mkt.in" >"$source_file"
        interpret ;;
    collections)
        tokens=-
        "$generator" collections "$seed" 6 "$tokens" >"$source_file"
        tried=$("$generator" claims "$source_file")
        for ((round=1; round<=8; round++)); do
            coverage
            "$generator" blame "$job/obligations" >"$job/tokens"
            "$runner" drops "$tokens" "$job/tokens" >"$job/drop"
            { IFS= read -r tokens; IFS= read -r fresh; } <"$job/drop"
            "$generator" collections "$seed" 6 "$tokens" >"$source_file"
            interpret
            if [[ $decision != 4 || $fresh == '[]' ]]; then
                claims=$("$generator" claims "$source_file")
                break
            fi
            if ((round == 8)); then observe rounds "$fresh"; finish; fi
        done ;;
    arithmetic|contracts|compiled)
        count=16 mask=65535
        if [[ $family == compiled ]]; then count=8 mask=255; fi
        "$generator" "$family" "$seed" "$count" "$mask" >"$source_file"
        coverage
        observe selection "$family" "$job/obligations"
        if ((decision)); then finish; fi
        read -r mask claims <"$verdict"
        "$generator" "$family" "$seed" "$count" "$mask" >"$source_file"
        interpret ;;
    *) exit 2 ;;
esac
if [[ $decision != 0 || $driver == - ]]; then finish; fi

cc=(/usr/bin/clang -std=c11 -fwrapv -fno-strict-aliasing -w -fno-stack-protector -fno-builtin -D_FORTIFY_SOURCE=0)
for mode in checked release sanitized; do
    if [[ $mode == sanitized ]]; then
        cp "$root/release.c" "$root/sanitized.c"
        flags=(-O1 -g -fno-wrapv "-fsanitize=address,undefined" -fno-sanitize-recover=all)
    else
        if [[ $mode == release ]]; then
            invoke "$driver" emit-c --release "$root"
        else
            invoke "$driver" emit-c "$root"
        fi
        if ((code)); then observe emit "$job/err"; finish; fi
        mv "$job/out" "$root/$mode.c"
        "$runner" rewrites "$mode" "$root/$mode.c" >>"$job/marks"
        flags=(-O3)
    fi
    invoke "${cc[@]}" "${flags[@]}" -o "$root/$mode" "$root/$mode.c"
    if ((code)); then observe cc "$mode" "$job/err"; finish; fi
    invoke "$root/$mode"
    observe native "$mode" "$code" "$job/out" "$job/err" "$job/expected"
    if ((decision)); then finish; fi
done
finish
