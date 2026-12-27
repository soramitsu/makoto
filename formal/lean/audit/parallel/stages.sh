# Each negative source case must fail on its own obligation in both modes.
source_control() {
    local pkg=$folder/source-controls/$1 emission status
    mkdir -p "$pkg/src"
    cp "$folder/pkg/Kamotsu.toml" "$pkg/"
    edit "$folder/pkg/src/main.mkt" "$2" "$3" > "$pkg/src/main.mkt"
    for emission in ordinary release; do
        status=0
        if [[ $emission == ordinary ]]; then
            emit "$pkg" > "$pkg/rejected.c" 2> "$pkg/$emission.log" || status=$?
        else
            emit "$pkg" --release > "$pkg/rejected.c" 2> "$pkg/$emission.log" || status=$?
        fi
        [[ $status == 1 && ! -s $pkg/rejected.c ]] || abort "expected $1 refusal with no C"
        for diagnostic in 'error[K0201]' "$4" 'error[K0208]: compilation refused'; do
            grep -qF "$diagnostic" "$pkg/$emission.log" || abort "missing $diagnostic"
        done
    done
    echo "$variant inputs$arity, $1: ordinary and release emission refused with $4 and no C"
}

analyze() {
    local ordinary=$1 release=$2 source=$3 target=$4 emission code checked
    mkdir -p "$target"
    for emission in ordinary release; do
        if [[ $emission == ordinary ]]; then code=$ordinary; checked=1; else code=$release; checked=0; fi
        "$driver" inspect "$code" "$arity" "$runtime" "$checked" "$source" > "$target/$emission.info" || return 1
        "$driver" region "$code" 'static inline int mk_bulk_map64_' $'\n}' > "$target/$emission.wrapper" || return 1
        "$driver" region "$code" 'static void mk_bulk_map64_' $'\n}' > "$target/$emission.callback" || return 1
        "$driver" runtime "$code" > "$target/$emission.dispatch" || return 1
    done
    cmp "$target"/{ordinary,release}.callback || return 1
    cmp "$target"/{ordinary,release}.wrapper || return 1
    cmp "$target"/{ordinary,release}.dispatch || return 1
    cmp "$target"/{ordinary,release}.info || return 1
}
emit_map() {
    write_package "$folder/pkg" "$arity" "$runtime"
    emit "$folder/pkg" > "$folder/ordinary.c"
    emit "$folder/pkg" --release > "$folder/release.c"
    analyze "$folder/ordinary.c" "$folder/release.c" "$dispatcher" "$folder"
    source_control last-shift 'out[i] = b3 ^ (b3 >> 31)' 'out[i] = b3 ^ (b3 >> 30)' 'open obligation `main::mix#s1.invariant_preserved.2`'
    if ((runtime)); then
        source_control shift-bound $'    requires shift < 64\n    requires out.len()' '    requires out.len()' '(shift): shift count of'
        if [[ $arity == 1 ]]; then before='{v2, v3}'; after='{v3, v2}'; else before='{v3}'; after='{v4}'; fi
        edit "$folder/ordinary.c" "(const uint64_t[])$before" "(const uint64_t[])$after" > "$folder/changed.c"
        refuse 'changed slice base' inspect "$folder/changed.c" "$arity" 1 1 "$dispatcher"
    fi
}
refuse() {
    local expected=$1 status=0
    shift
    "$driver" "$@" > /dev/null 2>"$folder/rejection" || status=$?
    if [[ $status != 1 ]] || ! grep -qF "$expected" "$folder/rejection"; then
        cat "$folder/rejection" >&2
        abort "missing rejection for $*: $expected"
    fi
}

lift_guards() {
    echo 'import Std'
    echo 'namespace Makoto.NativeLoops.GuardAudit.Source'
    "$driver" guard "$1" 1 scalar
    "$driver" guard "$2" 2 paired
    echo 'end Source'
}

shared_modules() {
    local source=$mode/audit name
    mkdir "$source"
    cmp "$mode"/inputs{1,2}/ordinary.dispatch
    lift_dispatch "$mode/inputs1/ordinary.dispatch" "$emitter" > "$source/ParallelDispatchSource.lean"
    lift_guards "$mode/inputs1/ordinary.wrapper" "$mode/inputs2/ordinary.wrapper" > "$source/ParallelGuardSource.lean"
    for name in Parallel{DispatchSource,GuardSource,ChunkWords,Map,Dispatch,Guards,MixMemory,MixCallback,MixSchedule,MixInterleaving,ScalarFallback}; do
        if [[ ! -f $source/$name.lean ]]; then cp "$audit/$name.lean" "$source/"; fi
        prove "$mode" "audit/$name"
    done
}

