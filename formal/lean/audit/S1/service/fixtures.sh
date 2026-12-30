# Inputs and reports for the service replays without Windows release files.
# Sourced by service.sh in audit/S1 after its driver has been selected.

# Raw.little recurses over the Core bytes on Lean's main thread.
prepare_core_stack() {
    hard=$(ulimit -H -s)
    soft=$(ulimit -S -s)
    wanted=131072
    if [ "$hard" != unlimited ] && [ "$hard" -lt "$wanted" ]; then wanted=$hard; fi
    if [ "$soft" != unlimited ] && [ "$soft" -lt "$wanted" ]; then ulimit -S -s "$wanted"; fi
}

cross_loan() {
    # The first postcondition must refer to the original length of its own slice.
    mkdir -p "$work/crossed/src"
    cp "$folder/Kamotsu.toml" "$work/crossed/Kamotsu.toml"
    "$driver" edit Crossed "$tmp/source" > "$work/crossed/src/main.mkt"
    if (cd "$work" && "$compiler" emit-core "$work/crossed") > "$tmp/out" 2> "$tmp/err"; then
        die "compiler accepted the crossed loan postcondition"
    fi
    if [ -s "$tmp/out" ] || ! grep -Fq K0201 "$tmp/err" || ! grep -Fq K0208 "$tmp/err" ||
            ! grep -Fq 'main::send#s5.postcondition.1' "$tmp/err"; then
        cat "$tmp/err" >&2
        die "unexpected cross-loan diagnostic"
    fi
    echo "Cross-loan source edit refused at first send postcondition"
}

# Exercise the real proof, spec and implementation in an isolated package.
split_example() {
    example=$here/../../../../examples/0.2/split
    parts='Kamotsu.toml Kotowari.toml src/main.mkt src/split.mkt src/split.proof.mkt src/split.spec.mkt'
    mkdir -p "$folder/src" "$tmp/split/src"
    for part in $parts; do
        cp "$example/$part" "$tmp/split/$part"
        cp "$tmp/split/$part" "$folder/$part"
    done
    (cd "$work" && "$compiler" emit-core "$folder") > "$tmp/raw"
    for part in $parts; do
        cmp -s "$tmp/split/$part" "$folder/$part" || die "split input changed during compilation"
    done
    "$driver" core "$tmp/raw" > "$work/split.json"
}

sample() {
    folder=$work/$1
    case $1 in
        box) source_file=DataBoxNested.mkt; folder=$work/sample;;
        boxmixed) source_file=HostBox.mkt;;
        mixedreserve) source_file=HostReserve.mkt;;
        heapchecks) source_file=HostHeap.mkt;;
        callchain) source_file=HostHeapChain.mkt;;
        vchain) source_file=HostHeapVecPackage.mkt;;
        contractbox) source_file=HostHeapPost.mkt;;
        deepchain) source_file=HostHeapAcross.mkt;;
        forkbox) source_file=HostHeapFork.mkt;;
        earlybox) source_file=HostHeapEarly.mkt;;
        loopbox) source_file=HostHeapLoop.mkt;;
        countbox) source_file=HostHeapCount.mkt;;
        recurbox) source_file=HostHeapRecur.mkt;;
        partition) source_file=HostLoanPartition.mkt;;
        split) split_example; return;;
        loanbox) source_file=HostHeapAcrossLoan.mkt;;
        sharecall) source_file=HostHeapShared.mkt;;
        aliascall) source_file=HostHeapAlias.mkt;;
        handoff) source_file=HostHeapHandoff.mkt;;
        delegated) source_file=HostHeapDelegated.mkt;;
        sharedheap) source_file=SharedHeap.mkt;;
        *) die "unknown service sample $1";;
    esac
    mkdir -p "$folder/src"
    cp "$source_file" "$tmp/source"
    cp "$tmp/source" "$folder/src/main.mkt"
    if [ "$1" = delegated ]; then
        cp HostHeapDelegated.spec.mkt "$tmp/spec"
        cp "$tmp/spec" "$folder/src/main.spec.mkt"
    fi
    "$driver" manifest "$1" > "$tmp/manifest"
    cp "$tmp/manifest" "$folder/Kamotsu.toml"
    (cd "$work" && "$compiler" emit-core "$folder") > "$tmp/raw"
    cmp -s "$tmp/source" "$folder/src/main.mkt" || die "sample changed during compilation"
    cmp -s "$tmp/manifest" "$folder/Kamotsu.toml" || die "manifest changed during compilation"
    if [ "$1" = delegated ]; then
        cmp -s "$tmp/spec" "$folder/src/main.spec.mkt" || die "specification changed during compilation"
    fi
    "$driver" core "$tmp/raw" > "$work/$1.json"
    if [ "$1" = loanbox ]; then cross_loan; fi
}

workers() {
    sh "$here/service/compile-worker.sh" "$tmp"
    cp "$tmp/observe" "$work/observe"
    for variant in Worker Detached Wrong Fallback Allocate; do
        folder=$work/$variant
        mkdir "$folder"
        "$driver" edit "$variant" task/main.mkt > "$folder/main.mkt"
        : > "$folder/main.spec.mkt"
        "$work/observe" "$folder" "$folder" --aggregate
        "$driver" worker "$variant" "$folder/core.json" "$folder/inventory.json"
    done
}

consumer_comparison() {
    inventory=$saved/report.json
    inputs=$work/inputs
    "$driver" saved "$inventory" > "$tmp/ordered"
    mkdir "$inputs"
    set --
    while IFS= read -r stem; do
        path=$inputs/$stem.json
        cp "$saved/inputs/$stem.json" "$path"
        "$driver" check-core "$stem" "$path" "$inventory"
        set -- "$@" "$path"
    done < "$tmp/ordered"
    for change in order post predicate clause width; do
        path=$inputs/control-$change.json
        "$driver" control "$change" "$inputs/input-echo.json" > "$path"
        echo "control-$change" >> "$tmp/ordered"
        set -- "$@" "$path"
    done
    if ! (cd "$tree" && lean -j1 -s131072 -M6800 -DwarningAsError=true \
        --run StatsConsumerObserve.lean "$@" </dev/null) > "$tmp/observed" 2>&1; then
        cat "$tmp/observed" >&2
        exit 1
    fi
    : > "$tmp/prefixes"
    {
        while IFS= read -r stem; do
            if ! IFS= read -r line <&3 && [ -z "$line" ]; then die "missing observation for $stem"; fi
            printf '%s\n' "$line" > "$tmp/one"
            number=$("$driver" compare "$stem" "$inputs/$stem.json" "$tmp/one" "$inventory")
            jq -c --arg key "$stem.json" --argjson n "$number" \
                '{key:$key, value:[.bodies[] | select(has("callee"))], count:$n}' \
                "$tmp/one" >> "$tmp/prefixes"
        done < "$tmp/ordered"
        if IFS= read -r line <&3 || [ -n "$line" ]; then die "unexpected extra observation"; fi
    } 3< "$tmp/observed"
    jq -s 'def total($prefix): map(select(.key|startswith($prefix)).count) | add;
       {counts: {input:total("input-"), archive:total("archive-")}, prefixes: from_entries}' \
       "$tmp/prefixes" > "$tmp/comparison"
    jq -r '"Checked \(.counts.input) Windows and \(.counts.archive) archive bodies and 5 Echo controls. One valid prefix. No complete consumer bodies."' \
        "$tmp/comparison"
}

stats_report() {
    awk '$1=="build" {print $2, $5}' "$tmp/plan" | LC_ALL=C sort > "$tmp/modules"
    jq -Rn --arg audit "$(cat "$tmp/audited")" --slurpfile plans service/plans.json --arg key "$audit" \
        '{audit:$audit, conclusions:$plans[0][$key].audit.targets,
          modules:([inputs | split(" ") | {key:.[0], value:.[1]}] | from_entries)}' \
        < "$tmp/modules" > "$tmp/report"
    if [ -n "$saved" ]; then
        consumer_comparison
        jq --slurpfile cmp "$tmp/comparison" '. + {comparison:$cmp[0]}' "$tmp/report" > "$work/report.json"
    else
        cp "$tmp/report" "$work/report.json"
    fi
}
