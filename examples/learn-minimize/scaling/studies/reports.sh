# shellcheck shell=bash
# Sourced by study.sh with the checked study manifest and staged CSVs.
# A single native executable per package serves every batch.
: "${here:?}" "${tmp:?}" "${id:?}" "${source_dir:?}" "${study:?}"
if [ -z "${COMPARE_DRIVER:-}" ]; then
    sh "$here/compare/build.sh" "$tmp/compare"
    export COMPARE_DRIVER=$tmp/compare/target/debug/trial_compare
fi
if [ "$id" -ge 4 ] && [ -z "${TARGET_DRIVER:-}" ]; then
    mkdir "$tmp/timing"
    sh "$here/timing/build.sh" "$tmp/timing"
    TARGET_DRIVER=$tmp/timing/target/debug/target_time
fi
: > "$tmp/empty"
references=()
for d in 320 640; do
    if [ -f "$source_dir/replay$d.csv" ]; then references+=("$source_dir/replay$d.csv")
    else references+=("$tmp/empty"); fi
done
pool() {
    local field=$1 name
    shift
    local -a files=()
    for name do files+=("$source_dir/$name.csv"); done
    echo "$field"
    "$here/compare.sh" short-timing --field "$field" --intervals "${files[@]}"
}
batch() {
    local name=$1 style=1 file=$source_dir/$1.csv
    case $name in
        main|short*|sphere*|live*|prior-*|repeat*|serial*|focus) style=0 ;;
        weier-*|family|replay*|fresh|extra|review|independent|holdout|separate|other|other-new|scaled640|fixed|scaled) style=2 ;;
        unconditional) style=3 ;;
    esac
    if ! "$STUDY_DRIVER" 6 "$file" "$name" "$style"; then
        echo "invalid $study/$name trial or repeat" >&2
        exit 1
    fi
    case $name in
        main)
            "$here/compare.sh" paired-times --repeats 4 --dimensions 20,40,80,160,320,640 \
                --functions 1-24 --instances 11-15 "$file" ;;
        short*|sphere*|live*|prior-*|repeat*|serial*|focus) pool duration_us "$name" ;;
        replay*) "$here/compare.sh" short-timing --field stop50 "$file" ;;
        fixed|scaled) pool stop50 "$name" ;;
    esac
}
native_samples() {
    local label=$1 runs=$2 name
    shift 2
    local -a files=() normal=() swap=()
    for name do
        files+=("$source_dir/$name.csv")
        case $name in
            *-swap*) swap+=("$source_dir/$name.csv") ;;
            *) normal+=("$source_dir/$name.csv") ;;
        esac
    done
    "$here/compare.sh" overhead --batch-size "$runs" --precision 4 --ranges "${files[@]}" | sed "s/^/$label /"
    if [ "${#swap[@]}" -gt 0 ]; then
        "$here/compare.sh" overhead --batch-size "$runs" --precision 4 "${normal[@]}" | sed "s/^/$label normal /"
        "$here/compare.sh" overhead --batch-size "$runs" --precision 4 "${swap[@]}" | sed "s/^/$label swap /"
    fi
}
while read -r key kind args; do
    [ "$key" = "$study" ] || continue
    set -- $args
    case $kind in
        paired) for name do batch "$name"; done ;;
        pilot) if [ -n "$pilot" ]; then batch "$1"; fi ;;
        suite)
            "$STUDY_DRIVER" 7 "$source_dir/fixed.csv" fixed 0
            "$STUDY_DRIVER" 7 "$source_dir/scaled.csv" scaled 1
            "$STUDY_DRIVER" 7 "$source_dir/serial.csv" serial 2 ;;
        isolated) "$STUDY_DRIVER" 2 "$source_dir/$1.csv" 1 ;;
        loads)
            for name do cat "$source_dir/$name.csv"; done > "$tmp/loads"
            "$STUDY_DRIVER" 2 "$tmp/loads" 6 ;;
        target)
            instance=$1 cap=$2 count=$3
            shift 3
            for name do
                echo "Target $name"
                "$TARGET_DRIVER" 2 "$study" "$instance" "$cap" "$count" "${references[@]}" "$source_dir/$name.csv"
            done ;;
        native) native_samples "$@" ;;
        screen) "$here/screen_corner.sh" --selected "$source_dir/screen.csv" ;;
    esac
done < "$here/studies/inputs.txt"
if [ "$id" -lt 14 ]; then
    for name in short sphere; do
        pool duration_us "$name" "$name-repeat"
        if [ -f "$source_dir/$name-extra.csv" ]; then pool duration_us "$name" "$name-repeat" "$name-extra"; fi
    done
    if [ "$id" = 1 ]; then pool stop50 weier-a weier-b fresh
    else pool stop50 weier-a weier-b fresh extra; fi
else
    for name in live256 live64 prior-live256 prior-live64; do
        repeat=${name/live/repeat}
        if [ -f "$source_dir/$repeat.csv" ]; then pool duration_us "$name" "$repeat"; fi
    done
    if [ -f "$source_dir/short-repeat.csv" ]; then pool duration_us short short-repeat; fi
fi
# Compare all matched repeats of the same problem before aggregating
# across problems. A capped stop is charged in full for a miss.
join_trials() {
    local name
    header
    for name do tail -n +2 "$source_dir/$name.csv"; done
}
if [ "$id" -lt 14 ]; then
    if [ "$id" = 1 ]; then join_trials replay > "$tmp/replays"
    elif [ -f "$source_dir/replay320.csv" ]; then join_trials replay320 replay640 > "$tmp/replays"
    else join_trials replay640 > "$tmp/replays"; fi
    "$STUDY_DRIVER" 8 "$tmp/replays" 2
    "$STUDY_DRIVER" 8 "$tmp/replays" 3
else
    join_trials extension320 extension640 > "$tmp/extended"
    "$STUDY_DRIVER" 6 "$tmp/extended" Extended 2
    case $study in
        horizon5) "$STUDY_DRIVER" 6 "$source_dir/extension-fresh.csv" "Held out through 4096" 2 ;;
        trough7|bend8|ridge6)
            if [ "$study" = trough7 ]; then join_trials extra320 extra640 > "$tmp/follow"
            else join_trials extra640 > "$tmp/follow"; fi
            "$STUDY_DRIVER" 6 "$tmp/follow" "New misses through 4096" 2 ;;
    esac
    combine_targets() {
        local name
        for name do tail -n +2 "$source_dir/$name.csv"; done | sort -t, -k1,1n -k2,2n
    }
    if [ "$study" = reconsider ]; then
        combine_targets target target-repeat > "$tmp/combined"
        "$STUDY_DRIVER" 8 "$tmp/combined" 1
        combine_targets target target-repeat focus2622 focus2631 | grep -E '^640,(2622|2631),' > "$tmp/focus"
        "$STUDY_DRIVER" 8 "$tmp/focus" 4
    else
        for path in "$source_dir"/target*.csv; do
            tail -n +2 "$path" | sort -t, -k1,1n -k2,2n > "$tmp/stopped"
            echo "${path##*/}"
            "$STUDY_DRIVER" 8 "$tmp/stopped" 0
        done
    fi
fi
