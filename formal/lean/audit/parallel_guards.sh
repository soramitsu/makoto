#!/usr/bin/env bash
set -euo pipefail
. "$(dirname "$0")/parallel/run.sh"
work=''
tool=''
if [[ $# == 2 && $1 == --makotoc ]]; then tool=$2
elif [[ $# == 1 && $1 == --help ]]; then echo 'usage: parallel_guards.sh [--makotoc FILE]'; exit
elif [[ $# != 0 ]]; then abort 'usage: parallel_guards.sh [--makotoc FILE]'
fi
prepare
compiler
export LEAN_PATH="$work:$imports"
for snippet in 'for n in 0..self.inputs {' 'format!("in[{n}]")' \
    '"    if (count > SIZE_MAX / sizeof({ty})) return 0;"' \
    '"    if (d != s{n} && (d > s{n} ? d - s{n} : s{n} - d) < count * sizeof({ty})) return 0;"'; do
    grep -qF "$snippet" "$emitter" || abort "missing guard template $snippet"
done
mkdir "$work/audit"
cp "$audit"/Parallel{ChunkWords,Guards}.lean "$work/audit/"
prove "$work" audit/ParallelChunkWords
for arity in 1 2; do
    dir=$work/inputs$arity
    write_package "$dir" "$arity" 0
    sed -i.bak -e 's/norito_probe/parallel_guard_probe/' -e '/^\[capabilities\]/,$d' "$dir/Kamotsu.toml"
    emit "$dir" --release > "$dir/code.c"
    "$driver" inspect "$dir/code.c" "$arity" 0 0 "$dispatcher" > "$dir/info"
    "$driver" region "$dir/code.c" 'static inline int mk_bulk_map64_' $'\n}' > "$dir/wrapper"
done

case_proof() {
    local label=$1 scalar=$2 paired=$3
    {
        echo 'import Std'
        echo 'namespace Makoto.NativeLoops.GuardAudit.Source'
        "$driver" guard "$scalar" 1 scalar
        "$driver" guard "$paired" 2 paired
        echo 'end Source'
    } > "$work/audit/ParallelGuardSource.lean"
    build_unit "$work" audit/ParallelGuardSource
    if [[ $label == production ]]; then
        prove "$work" audit/ParallelGuards
        echo 'Lean accepted and independently replayed both emitted map guards'
    else
        reject "$work" audit/ParallelGuards '[0-9]+'
        echo "Lean rejected $label"
    fi
    {
        cat "$here/probe/guard.inc"
        "$driver" replace "$scalar" 2 "$(cut -d' ' -f1 "$work/inputs1/info")" scalar
        echo
        "$driver" replace "$paired" 2 "$(cut -d' ' -f1 "$work/inputs2/info")" paired
        echo
        cat "$here/probe/overlap.inc"
    } > "$work/$label.c"
}
scalar=$work/inputs1/wrapper
paired=$work/inputs2/wrapper
edit "$paired" $'    uintptr_t s1 = (uintptr_t)in[1];\n    if (d != s1 && (d > s1 ? d - s1 : s1 - d) < count * sizeof(uint64_t)) return 0;\n' '' > "$work/removed"
edit "$scalar" '< count * sizeof(uint64_t)' '< count' > "$work/unscaled"
missing='missing second-input check'
distance='displaced overlap admitted by an element-count comparison'
case_proof production "$scalar" "$paired"
case_proof "$missing" "$scalar" "$work/removed"
case_proof "$distance" "$work/unscaled" "$paired"
for label in production "$missing" "$distance"; do
    cc -std=c11 -Wall -Wextra -Werror "$work/$label.c" -o "$work/check"
    status=0
    "$work/check" || status=$?
    if [[ $label == production ]]; then
        [[ $status == 0 ]] || abort "C rejected $label"
        echo "Compiled C accepted $label"
    else
        [[ $status == 1 ]] || abort "unexpected C result for $label"
        echo "Compiled C rejected $label"
    fi
done
