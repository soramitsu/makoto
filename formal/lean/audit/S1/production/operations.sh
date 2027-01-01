# External tools are invoked here. The production driver checks the observer
# output, every cold search, each verifier transcript and both file digests.
production_init() {
    local selected
    selected=$(command -v "${KAMOTSU:-kamotsu}")
    KAMOTSU=$(cd "$(dirname "$selected")" && pwd -P)/$(basename "$selected")
    export KAMOTSU
    prelude="$s1/../../Makoto/Prelude.lean"
    default_definitions="$s1/production/definitions.lean.in"
    driver=${S1_PRODUCTION_DRIVER:-}
    if [[ -z $driver ]]; then
        driver=$(sh "$s1/service_build.sh" s1_production "$work/driver")
    fi
}

compiler_digest() {
    local result
    if command -v sha256sum > /dev/null; then
        result=$(sha256sum < "$KAMOTSU")
    else
        result=$(shasum -a 256 < "$KAMOTSU")
    fi
    printf '%s\n' "${result%% *}"
}

# The self-hosted compiler starts the stages in libexec/makoto beside its own
# directory. It holds their digests, so its digest covers them.
freeze_compiler() {
    local from
    from=$(cd "$(dirname "$KAMOTSU")/.." && pwd -P)
    mkdir -p "$work/frozen/bin"
    cp "$KAMOTSU" "$work/frozen/bin/kamotsu"
    chmod 0555 "$work/frozen/bin/kamotsu"
    if [[ -d $from/libexec/makoto ]]; then
        mkdir "$work/frozen/libexec"
        cp -R "$from/libexec/makoto" "$work/frozen/libexec/"
        cp "$from/bin/makotoc" "$work/frozen/bin/"
    fi
    KAMOTSU="$work/frozen/bin/kamotsu"
    export KAMOTSU
    digest=$(compiler_digest)
    [[ $digest =~ ^[a-f0-9]{64}$ ]]
}

# Build one of the observers of the production modules in observers/. The
# compiler is the self-hosted one. Without a release build the C compiler
# does not optimize the program.
compile_observer() {
    local name=$1 output=$2 release=$3
    local level=-O2
    if [[ $release != 1 ]]; then level=-O0; fi
    OPTIMIZE=${OPTIMIZE:-$level} sh "$s1/observers/build.sh" \
        "${MAKOTO_SEED:-$s1/../../../../target/toolchain/makoto-seed}" "$output" "$name"
}

observe_case() {
    local folder=$1 source=$2 spec=$3 mode=$4 count=$5 expected=$6
    local addition=0 flags=()
    case "$mode" in
        addition) count=8; addition=1 ;;
        scalar) count=33 ;;
        flow|aggregate) flags=("--$mode") ;;
        *) return 2 ;;
    esac
    mkdir -p "$folder"
    if [[ ! $source -ef $folder/main.mkt ]]; then cp "$source" "$folder/main.mkt"; fi
    if [[ ! $spec -ef $folder/main.spec.mkt ]]; then cp "$spec" "$folder/main.spec.mkt"; fi
    "$observer" "$folder" "$folder" "${flags[@]+"${flags[@]}"}"
    "$driver" observe "$folder/core.json" "$folder/inventory.json" "$folder/definitions.txt" \
        "$expected" "$prelude" "$count" "$addition" > "$folder/statements.json"
}

# No elan, Lean or witness cache can supply evidence to the two builds.
cold_run() {
    local package=$1 log=$2
    shift 2
    status=0
    (cd "$package" && PATH="$work/empty" ELAN_HOME="$work/absent" \
        KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS="${cold_jobs:-2}" \
        "$KAMOTSU" --message-format json "$@" < /dev/null) > "$log" || status=$?
}

check_source() {
    local source=$1 expected=$2 probe
    probe=$(mktemp -d "$work/probe.XXXXXXXX")
    mkdir "$probe/src"
    cp "$s1/fixture/Kamotsu.toml" "$probe"
    cp "$source" "$probe/src/main.mkt"
    cold_run "$probe" "$probe/check.jsonl" check
    "$driver" check "$probe/check.jsonl" "$expected" "$status"
    rm -r "$probe"
}

verify_release() {
    local inputs=$1 expected=$2 opens=$3 permission=$4
    local retain=${5:-}
    local mode job pkg log verify generation current binary cert address claimed
    local baseline='' worker=0
    local policy=() flags=()
    if [[ $retain ]]; then
        [[ -d $retain && ! -e $retain/ordinary && ! -L $retain/ordinary &&
            ! -e $retain/locked && ! -L $retain/locked ]] || return 1
    fi
    job=$(mktemp -d "$work/release.XXXXXXXX")
    case "$permission" in
        worker)
            worker=1
            printf '[capabilities]\nallow = ["alloc", "thread"]\n' > "$job/policy.toml"
            policy=(--policy "$job/policy.toml") ;;
        alloc)
            printf '[capabilities]\nallow = ["alloc"]\n' > "$job/policy.toml"
            policy=(--policy "$job/policy.toml") ;;
        pure) ;;
        *) return 2 ;;
    esac
    "$driver" statements "$inputs/inventory.json" "$expected" "$prelude" > "$job/source.json"
    for mode in ordinary locked; do
        pkg="$job/$mode"
        mkdir -p "$pkg/src"
        cp "$s1/fixture/Kamotsu.toml" "$pkg"
        cp "$inputs/main.mkt" "$inputs/main.spec.mkt" "$pkg/src/"
        case "$permission" in
            worker) printf '\nthread = true\nalloc = true\n' >> "$pkg/Kamotsu.toml" ;;
            alloc) printf '\nalloc = true\n' >> "$pkg/Kamotsu.toml" ;;
        esac
        if [[ $mode == locked ]]; then
            cp "$job/ordinary/Kamotsu.lock" "$pkg/"
            flags=(--locked)
        fi
        log="$job/$mode-build.jsonl"
        cold_run "$pkg" "$log" build --release --unreviewed "${flags[@]+"${flags[@]}"}"
        "$driver" search "$log" "$inputs/inventory.json" "$opens" "$status" "$worker" > "$job/search"
        current="$pkg/target/release"
        if [[ $status == 1 ]]; then
            [[ $mode == ordinary && ! -e $current ]] || return 1
            cat "$job/search"
            rm -r "$job"
            return 0
        fi
        generation=$current
        binary="$generation/arith"
        if [[ -f $current ]]; then
            claimed=$("$driver" generation "$log" "$current")
            IFS= read -r address < "$current"
            generation="$pkg/target/releases/$address"
            if command -v cygpath > /dev/null; then claimed=$(cygpath -u "$claimed"); fi
            [[ $generation -ef $claimed ]] || return 1
            binary="$generation/arith.exe"
        fi
        cert="$generation/arith.ofuda"
        if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
            RECEIPT_IDENTITY=$(sh "$s1/service_build.sh" receipt_identity "$work/receipts")
        fi
        "$RECEIPT_IDENTITY" receipt "$cert" "$job/source.json" "$prelude" \
            "$generation/arith.evidence" > /dev/null
        verify="$job/$mode-verify.jsonl"
        cold_run "$pkg" "$verify" verify "$cert" "$binary" --unreviewed "${policy[@]+"${policy[@]}"}"
        [[ $status == 0 ]] || return 1
        "$driver" accepted "$log" "$verify" "$inputs/core.json" "$inputs/inventory.json" \
            "$cert" "$binary" "$worker" > "$job/verified"
        if [[ $mode == ordinary ]]; then
            baseline=$generation
        else
            cmp "$job/ordinary/Kamotsu.lock" "$pkg/Kamotsu.lock"
            if [[ -f $current ]]; then cmp "$job/ordinary/target/release" "$current"; fi
            diff -r "$baseline" "$generation"
        fi
    done
    if [[ $retain ]]; then
        # Direct receipt replay needs the two independently verified
        # generations, including the exact locked package for the observer.
        [[ ! -e $retain/ordinary && ! -e $retain/locked ]] || return 1
        mv "$job/ordinary" "$job/locked" "$retain/"
    fi
    cat "$job/verified"
    rm -r "$job"
}
