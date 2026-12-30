# Armv9.4-A register and memory correspondence

This audit extends the [first concrete comparison](concrete.md). It uses
the same original Arm sources with the Sail 0.19 interpreter and the
same [candidate C build](integrated.md) with both runtime repairs and
the selected policy for constrained behavior. The production compiler
and the two assurance profiles are unchanged.

## Direct calls and pairs

[The Makoto generator](closure_trials/README.md) joins the two earlier target sets
by symbol. It reconstructs the direct arguments and compares them
with the typechecked inputs. The first 5,146 calls each start in a
fresh child. Another 341 children run two calls. A first call is
selected for its writes to the addresses read by a second call in the
same register mode. The selection uses the earlier zero-backed traces.
The new execution initializes the 2,406 distinct addresses with byte
`1 + ((139 * address + address // 257 + 31) % 255)`. Other addresses
start at zero. A store followed by a load executes without resetting
registers or memory.

The [register reader](initial_bank/README.md) fills the
[C harness](closure_run.c) using the assigned initial registers
from the first comparison. It invokes actual exported symbols in the
policy object. A second link observes the ordered byte RAM transactions.
The complete register dumps agreed byte for byte across links. The
stored format saves unchanged values by reference to the mode's initial
image. [Portable replay](closure_trials/src/expansion.mkt) expands every state and
recomputes the hash of all 337,037,241 original output bytes.

[The interpreter](closure_state.ml) compares the entire resulting map
at each step. The second call takes its state from Sail's own first
execution. Results from C enter only at comparison time. All 1,391
register declarations emitted in C have source names. The harness
compares full TSTATE, vector and system register values, the initial
interrupt options and termination opcode. Each option must stay
`None`. The source-only `__isla_vector_gpr` switch is absent from the
compiled configuration. This is a census of the generated register
declarations. It excludes runtime globals, intermediate scratch values,
host resources and changes that have already been undone by return.

| Measured property | Count |
| --- | ---: |
| Distinct targets | 2,573 |
| Programs and direct invocations | 5,487 and 5,828 |
| Register value comparisons | 8,106,748 |
| Values different from the initial image | 5,934 over 35 register names |
| Sail interpreter steps | 221,063,803 |
| Normal returns | 5,648 |
| ExceptionTaken, Undefined, Unpredictable | 112, 50, 18 |
| Byte reads and writes | 7,430 and 20,388 |
| Nonzero reads | 5,100 |
| Reads observing a preceding call's changed byte | 3,552 |

All 341 pairs observed a store. The pairs use 26 distinct writers and
255 distinct readers. The checker rejects a fresh-memory restart on each
second call. A further eight interpreter controls change operands, a
terminal result, registers or call continuity. The packet includes
the flattened order and the program boundaries. In `targets.csv` the
first 19 columns are copied from the preceding comparison. The new
columns count the new full-bank trials only. The number of changed
registers counts differences from the seed, including values retained
from the first call of a pair. The 47 exception-only targets remain
exception-only under these trials.

## Decoder check for atomic instructions

In six single calls the nonzero image suppressed 80 byte writes that
had occurred against zero memory. The three affected functions are
`atomicops_ld`, `atomicops_ld_128_ldclrp` and `atomicops_ld_128_ldsetp`.
Their direct tests passed an enumeration value `MemAtomicOp_GCSSS1`
with unknown compare data resolving to zero. The equality test in
`MemAtomic` then depends on memory. Those arguments are well typed
but do not represent the operation selection of the intended encodings.

[The additional test](atomic_trials/src/main.mkt) starts both implementations
at `__DecodeA64`, PC 4096 and SEE zero. There are 264 distinct instruction
words and two modes. Scalar cases span all eight operation selectors,
four widths, four acquire/release combinations and destinations R4
or the zero register. The 128-bit clear and set cases use R4 and R5.
The program compares the decoded SEE slot with 26 masks reconstructed
from the source. An independent integer calculation predicts every
register delta and all old and new memory bytes, including signed
and unsigned extrema. All 528 cases returned normally with 734,448
register comparisons, 2,176 reads and 2,176 writes. These extra
decoder trials are counted separately from the table. They do not
establish reachability of the 11,235 execution call sites as a whole.

The [atomic operation proof](closure_atomic_proof.md) checks each of
the eleven named normal arithmetic and comparison branches, including
when a write is suppressed. Its transfer to the actual instructions
assumes the memory and control contracts in that guide.

## Runtime representation

[The storage audit](storage_trials/src/main.mkt) checks the mask, list searches,
head insertions, address selection and updates in the byte and tag
routines of the authenticated `rts.c`. It rejects nine source mutations.
[The independent probe](closure_storage.c) exercises 6,240 operations
over six blocks. Each operation reads both data and tags before and
after the change, at neighboring bytes and at the same offset in a
different block. The test includes unallocated reads, overwrites,
truncation, the zero address and the last unsigned 64-bit address.

[The Lean list model](ClosureStorage.lean) proves the offset bound,
uniqueness of the address split, first-hit update, absence, preservation
of unique block identifiers and the effect at every address. It covers
bytes and tags with separate lists. [The refinement](ClosureEffects.lean)
transports the earlier arithmetic loop results to the sparse list model
for arbitrary initial contents, arbitrary finite read and write spans,
and addresses that wrap. [Executable Lean](ClosureRunner.lean) independently
replays all 27,818 recorded bytes and rejects seven altered logs.
The six modules have 41 audited declarations, including 14 new ones,
with 12 rejected negative Lean claims.

The list model assumes successful allocation, fresh separate payloads,
valid pointers and sequential operations. Establishing those assumptions
for the actual allocator and every C step remains open. The register
reader, typed source interpretation, compilation, host ABI and binding
from C syntax to the mathematical algorithms remain trusted. Neither
the direct calls nor the decoder subset prove all-state equivalence.
Exception entry and rollback, alternate choices of undefined values,
remaining helper contracts, device behavior and arbitrary instruction
sequences still require proofs.

## Reproduction

For a frozen packet, use the reader in its restored tree. For the
[current checker](packets/README.md) use matching local sources.
Set `KAMOTSU` to an absolute path built from this checkout.
The two shell fixtures run without the archived packet.

```sh
q=target/services-02
p="$q/qualification-closure-20261222"
d=formal/native/reconciliation
sh "$d/initial_bank/test.sh"
sh "$d/closure_trials/test.sh"
python3.12 -OBS "$d/semantics_packet.py" --stage closure "$p" --jobs 3
```

For fresh runs, follow the [prior setup](concrete.md#reproduction).
Use a new work directory and the Apple silicon configuration described
there. The two interpreter invocations each parse the original sources.
The optional solver memo is pinned. The full list of prerequisites is
also in the packet README.

```sh
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
concrete="$q/qualification-concrete-20261222"
work=$(mktemp -d)
set -- --packet "$packet" --arm "$arm" --build "$q/armv9-policy-20261222" \
  --gmp /opt/homebrew/opt/gmp
python3.12 -OBS "$d/closure_execution.py" --run-storage "$@" --execution "$p/execution" \
  --lean-bin "$leanbin" --out "$work/storage"
set -- "$@" --effects "$q/qualification-effects-20261221" \
  --switch "$switch" --z3 "$z3" --memo "$concrete/z3_problems"
python3.12 -OBS "$d/closure_execution.py" "$@" --concrete "$concrete" \
  --out "$work/execution"
python3.12 -OBS "$d/closure_execution.py" --run-atomic "$@" --execution "$work/execution" \
  --out "$work/atomic"
```
