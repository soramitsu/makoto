# Drive the independent CoreVC renderer with Makoto-checked case packets.
# Keep all optional report data in the private work area until replay succeeds.
core_render() {
    local action=$1 name=$2 info=$3 raw=$4 tree=$5 include=$6
    "$driver" core-request "$action" "$family" "$config" "$name" "$info" \
        "$work/templates" "$include" > "$work/request"
    "$renderer" --core "$work/request" "$raw" "$tree"
}

core_observe() {
    local config="$render/fixtures/corevc.json" source
    local observer=${S1_PRODUCTION_OBSERVER:-}
    local name module count item candidate statements first=1
    case "$family" in
        sample) source="$s1/core_vc/main.mkt" ;;
        widths) source="$s1/core_vc/widths.mkt" ;;
        rec|loop|calls) source="$s1/core_vc_$family/main.mkt" ;;
        *) return 2 ;;
    esac
    : > "$work/empty"
    printf null > "$work/null"
    "$driver" templates "$templates/corevc" 0 > "$work/templates"
    core_render plan - "$work/null" "$work/empty" "$work/empty" "$controls" > "$work/plan"
    "$driver" core-plan "$family" "$controls" "$config" "$render/fixtures/Replay.json" \
        "$work/plan" "$work" > "$work/summary"
    count=$(<"$work/count")
    if [[ ! $observer ]]; then
        observer="$work/observe"
        compile_observer "$s1/production.rs" "$observer" "$root" "$release" production
    fi
    : > "$work/records"
    while read -r name module; do
        item="$work/case-$name"
        candidate="$source"
        if (( ! first )); then
            candidate="$work/edited"
            core_render edit "$name" "$work/null" "$source" "$work/empty" 1 > "$candidate"
        fi
        observe_tree "$item" "$candidate" "$work/empty" flow "$count" "$default_definitions"
        verify_case "$item" "$default_definitions" "$work/$name.opens" pure
        "$driver" core-record "$family" "$name" "$module" "$item/core.json" "$item/inventory.json" \
            "$work/$name.opens" "$item"
        cat "$item/record" >> "$work/records"
        core_render module "$name" "$item/inventory.json" "$item/core.json" "$item/tree" 1 \
            > "$directory/$module.lean"
        if (( first )) && [[ -f $work/statements ]]; then
            statements=$(<"$work/statements")
            core_render statements - "$item/inventory.json" "$work/empty" "$work/empty" 1 \
                > "$directory/$statements.lean"
        fi
        first=0
    done < "$work/cases"
    cat "$work/generated" "$work/examples" > "$work/group"
    cat "$work/support" "$work/modules" "$work/group" > "$work/replayed"
    "$driver" schedule "$directory" "$work/replayed" "$work/support" 0 > /dev/null
}

core_replay() {
    prepare_modules
    if [[ $family == widths ]]; then
        replay_group "$work/generated" 1
        stage_modules "$work/examples"
        replay_group "$work/examples" "$jobs"
    else
        stage_modules "$work/examples"
        replay_group "$work/group" "$jobs"
    fi
    cp "$work/Audit.lean" "$directory/"
    replay Audit
    cat "$work/summary"
}

core_report() {
    "$driver" core-report "$family" "$work/plan" "$work/replayed" "$work/records" \
        "$verify" "$actual" "$digest"
}
