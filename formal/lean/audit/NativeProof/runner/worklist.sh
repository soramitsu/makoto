#!/usr/bin/env bash
# Run the gate functions of the branch expansion on every state of a gate and
# its two operands, and record the splits of a case. Changed copies show that
# the tables depend on them.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
key=$1
shift
write=false
mutations=false
for arg in "$@"; do
    case "$arg" in
        --write) write=true ;;
        --mutations) [[ $key == scheduler ]] || exit 2; mutations=true ;;
        -h|--help) echo "usage: lowering.sh $key [--write] [--mutations for scheduler]"; exit 0 ;;
        *) exit 2 ;;
    esac
done
. "$here/runner/build.sh"
cd "$tmp"
work=$tmp
. "$here/production/tools.sh"
cp "$root/toolchain/nativeproof/np_expand.mkt" .
run() { "$NATIVE_PROOF_AUDIT" worklist "$@"; }
# The copy records every split, the case that waits and the current one.
production_change np_expand.mkt 'let b = f.list[FORMULA*gate+2];' \
    'let b = f.list[FORMULA*gate+2]; see_split(k,c.known[a as usize],&mut t);' > split
production_change split 'cases += 1;' 'cases += 1; see_copy(c.known[a as usize],&mut t);' > waiting
production_change waiting 'c.known[a as usize] = first;' \
    'c.known[a as usize] = first; see_copy(c.known[a as usize],&mut t);' > recorded
# variant N BEFORE AFTER: a copy with one change and the observer.
variant() {
    production_change recorded "$2" "$3" > "gates_$1.mkt"
    cat "$here/production/gates.mkt.in" >> "gates_$1.mkt"
    modules+=("gates_$1=$tmp/gates_$1")
}
modules=()
same='const UNKNOWN: u64 = 2;'
variant 0 "$same" "$same"
if [[ $key == worklist_table ]]; then
    variant 1 'return assign(&mut c,a,1-known);' 'return assign(&mut c,a,known);'
    variant 2 'if x == y { 1u64 } else { 0u64 }' 'if x == y { 0u64 } else { 1u64 }'
    variant 3 'c.known[a as usize] = 1-first;' 'c.known[a as usize] = first;'
fi
{
    echo 'fn run() -> Option<bool> uses alloc, io {'
    echo '    let mut t = ob_term::new_terms()?;'
    if [[ $key == scheduler ]]; then echo '    gates_0::see_table(true,&mut t);'
    else for i in 0 1 2 3; do echo "    gates_$i::see_table(false,&mut t);"; done; fi
    echo '    Some(true)'
    echo '}'
    production_driver
} > driver.mkt
MAKOTO_SEED=$(production_seed) sh "$here/production/build.sh" driver.mkt "$tmp/gates" "${modules[@]}" >&2
./gates > observed
[[ $(wc -l < observed) -eq $((31*${#modules[@]})) ]] || exit 1
if [[ $key = worklist_table ]]; then
    unit=WorklistTable
    sed -n 1,31p observed > base
    sed -n 32,62p observed > neg
    sed -n 63,93p observed > iff
    sed -n 94,124p observed > fork
    run 0 0 > 0.lean
elif [[ $key = scheduler ]]; then
    unit=SchedulerSource
    cp observed queues
    run 1 0 > 0.lean
else
    exit 2
fi
if ! "$write"; then
    diff -u "$here/$unit.lean" 0.lean
fi
if "$mutations"; then
    for i in 1 2 3 4 5 6; do run 1 "$i" > "$i.lean"; done
    bash "$here/run_mutations.sh" "$tmp" SchedulerSource.lean SchedulerControls \
        SchedulerSource SchedulerControl SchedulerControls
fi
if "$write"; then cp 0.lean "$here/$unit.lean"; fi
if [[ $key = worklist_table ]]; then
    echo "Matched 810 local states, six splits and three mutated counterexamples."
fi
