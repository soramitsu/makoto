# Shared plumbing. Keep generated packages and altered Rust modules out
# of the source tree and link only this invocation's Cargo artifacts.
setup() {
    root=$(cd "$here/../../../.." && pwd -P)
    src="$root/crates/ukehi/src"
    data="$here/ground_eval"
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ground.XXXXXXXX")
    work=$(cd "$work" && pwd -P)
    trap 'rm -r "$work"' EXIT
    trap 'exit 1' INT TERM HUP
    if [[ -z ${GROUND_EVAL:-} ]]; then
        mkdir "$work/ground_eval"
        cp -R "$data"/{Kamotsu.toml,src} "$work/ground_eval/"
        "${KAMOTSU:-kamotsu}" --package "$work/ground_eval" build >&2
        GROUND_EVAL="$work/ground_eval/target/debug/ground_eval"
    fi
}

publish() {
    if (( write )); then cp "$work/$1" "$here/$1"
    else cmp "$work/$1" "$here/$1"; fi
}

artifacts() {
    (cd "$root" && cargo build --offline --locked -p ukehi "$@" --message-format=json) > "$work/cargo.jsonl"
}

# The native program supplies the mutated sources and the exact list of
# single-variant invocations, then evaluates the resulting transcripts.
probe() {
    local kind=$1 prefix module observer part key code i
    if [[ $kind == raw ]]; then
        prefix=raw-
        observer=raw_ground
    else
        prefix=
        observer=ground_cases
    fi
    mkdir -p "$work/src/ground"
    "$GROUND_EVAL" "${prefix}stage" "$root" "$data" "$work" > "$work/keys"
    for module in "$src"/*; do
        if [[ ${module##*/} == ground ]]; then
            for part in "$module"/*; do
                if [[ ! -e $work/src/ground/${part##*/} ]]; then
                    ln -s "$part" "$work/src/ground/"
                fi
            done
        elif [[ ! -e $work/src/${module##*/} ]]; then
            ln -s "$module" "$work/src/"
        fi
    done
    (
        cd "$work"
        export CARGO_MANIFEST_DIR="$root/crates/ukehi"
        bash "$here/interpreter_driver.sh" "--$kind-probe" "$work/cargo.jsonl" \
            "$work/src/lib.rs" "$work/lib${kind}_probe.rlib"
        bash "$here/interpreter_driver.sh" "--$kind-cases" "$work/cargo.jsonl" \
            "$here/$observer.rs" "$work/observe"
    )
    if [[ $kind == raw ]]; then
        export RAW_GROUND_MUTATION=off
    else
        export MAKOTO_GROUND_VARIANT=off
    fi
    "$work/observe" > "$work/off"
    i=0
    while IFS= read -r key; do
        if [[ $kind == raw ]]; then RAW_GROUND_MUTATION=$key
        else MAKOTO_GROUND_VARIANT=$key; fi
        code=0
        "$work/observe" > "$work/$i" 2> "$work/$i.stderr" || code=$?
        printf '%s\n' "$code"
        i=$((i+1))
    done < "$work/keys" > "$work/statuses"
    "$GROUND_EVAL" "${prefix}assess" "$work"
}
