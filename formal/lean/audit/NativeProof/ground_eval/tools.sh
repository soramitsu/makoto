# Shared plumbing. Keep generated packages and altered evaluator modules out
# of the source tree.
. "$here/production/tools.sh"
setup() {
    root=$(cd "$here/../../../.." && pwd -P)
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
    if [[ -z ${NATIVE_PROOF_AUDIT:-} ]]; then
        mkdir "$work/runner"
        cp -R "$here/runner"/{Kamotsu.toml,src} "$work/runner/"
        "${KAMOTSU:-kamotsu}" --package "$work/runner" build >&2
        NATIVE_PROOF_AUDIT="$work/runner/target/debug/proof_audit"
    fi
    case $NATIVE_PROOF_AUDIT in /*) ;; *) NATIVE_PROOF_AUDIT=$PWD/$NATIVE_PROOF_AUDIT ;; esac
    # The production text that the runner compares with reviewed digests.
    mkdir "$work/source"
    cp "$root/toolchain/obligations"/ob_{ground,big,term,context,footprint}.mkt \
        "$root/toolchain/nativeproof"/np_{num,compute,translate}.mkt \
        "$here/runner/reviewed.tsv" "$data/forms.tsv" "$data/ground.lean.in" "$work/source/"
}

# ground_model RAW: the model of the text in $work/source.
ground_model() { (cd "$work/source" && "$NATIVE_PROOF_AUDIT" ground "$1"); }

# with_change KIND COMMAND ...: run the command for each change of the kind
# with the changed module in the place of its original. INDEX, KEY, BEFORE and
# AFTER describe the change.
with_change() {
    local kind=$1 row module
    shift
    index=0
    while IFS=$'\t' read -r row key module before after <&4; do
        if [[ $row != "$kind" ]]; then continue; fi
        index=$((index + 1))
        production_change "$root/toolchain/obligations/$module.mkt" "$before" "$after" > "$work/source/$module.mkt"
        "$@"
        cp "$root/toolchain/obligations/$module.mkt" "$work/source/"
    done 4< "$here/production/ground/changes.tsv"
}

publish() {
    if (( write )); then cp "$work/$1" "$here/$1"
    else cmp "$work/$1" "$here/$1"; fi
}

# The observer of the production evaluator, and for `cases` the Core of its
# two example packages. GROUND_OBSERVER can name a built one.
ground_observer() {
    local name zeros
    production_observer ground GROUND_OBSERVER
    inputs=()
    if [[ $1 == raw ]]; then return; fi
    production_makotoc
    zeros=$(printf '%060d' 0)
    for name in exact words; do
        production_package "$work/$name" exact
        cp "$here/production/ground/$name.mkt.in" "$work/$name/src/main.mkt"
        sed "s/e120/$zeros$zeros/g; s/e597/${zeros#0}7/g; s/e60/$zeros/g" \
            "$here/production/ground/$name.spec.mkt.in" > "$work/$name/src/main.spec.mkt"
        "$MAKOTOC" emit-core --std "$root/std" "$work/$name" > "$work/$name.core"
        inputs+=("$work/$name.core")
    done
}

observe_ground() { "$GROUND_OBSERVER" "$1" ${inputs[@]+"${inputs[@]}"}; }

# Build the observer with each changed evaluator module of the mode. The
# change must alter the output, or for `cases` be refused by a check inside.
changed_grounds() {
    local mode=$1 baseline=$2 expected=$3 kind key module before after count=0 code changed
    mkdir "$work/changed"
    while IFS=$'\t' read -r kind key module before after <&4; do
        if [[ $kind != "$mode" ]]; then continue; fi
        production_change "$root/toolchain/obligations/$module.mkt" "$before" "$after" > "$work/changed/$module.mkt"
        changed=
        production_observer ground changed "$module=$work/changed/$module"
        code=0
        "$changed" "$mode" ${inputs[@]+"${inputs[@]}"} > "$work/observed" 2> "$work/refusal" || code=$?
        # A failed check inside ends with 101, a refusal of the observer with 1.
        if [[ $code != 0 ]]; then
            if [[ $mode == raw || ! -s $work/refusal ]] || { [[ $code != 101 ]] && ! grep -q '^ground: ' "$work/refusal"; }; then
                cat "$work/refusal" >&2
                echo "The changed evaluator $key ended with status $code." >&2
                return 1
            fi
        elif cmp -s "$baseline" "$work/observed"; then
            echo "Unobserved evaluator change $key" >&2
            return 1
        fi
        count=$((count + 1))
    done 4< "$here/production/ground/changes.tsv"
    [[ $count == "$expected" ]]
}
