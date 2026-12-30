# ARM64 temporary storage, exception delivery and runtime operations

The unit of analysis is the provisional [Armv9.4-A policy build](constraint_guards/README.md).
The [choice counterexample](semantics_choices.md) explains why fixing a
choice matters. A successful result here concerns this particular translation
and specified classes of effects. It cannot establish equality with every
permitted outcome of the source.

## What was checked

[Extraction](semantics_ir.sh) reconstructs the repaired C and runtime
from the pinned source inputs, verifies the build folder, compiles the
generated C into LLVM bitcode, prints its IR and recompiles the text. A
[Makoto reader](semantics_extract/README.md) derives the control flow. The
result is byte-identical to the policy object, SHA-256
`b57f60bd865fd8bcedba88e2282fe183bb0b1cb9c56525123e33538e569a1ec1`.
Six runtime translation units are also emitted separately. The archive
contains all seven listings with pinned uncompressed identities.

The generated listing contains 41,861 definitions. The 12,808 pairs of
startup and finish functions have straight-line create and reverse destroy
calls on matching cells and types. The startup and teardown call lists
each occur once before the first branch in their respective drivers.
Five functions are outside the main graph, namely `model_init`, `model_fini`,
`model_main`, `model_test` and `armv9main`. The other 16,240 functions
contain 755,759 basic blocks, 955,530 edges and 995,130 direct calls.
137 external symbols are leaves. The four decoder roots together reach
14,966 symbols. The separate runtime walk checks direct references to
the flag and temporary symbols and records the library boundary. It
does not analyze the internals of GMP, the allocator or the operating system.

### Every branch through the projected operations

* [The checker](SemanticsCheck.lean) reads 1,865,769 events. Its
  [transfer rules](SemanticsFlow.lean) retain direct temporary addresses,
  calls, exception operations and accesses to ordinary globals. Branches,
  loops and switches can follow every data alternative. An actual flag
  test instead uses the pending bit. The extraction recognizes a specific
  load, truncation and branch sequence.
* There are 240,815 referenced static cells with 10,877 distinct owners.
  The count comprises 179,773 integers, 60,152 long bitvectors and 890
  records. A function can have as many as 6,860 cells. The Python producer
  propagates reset requirements backward across all successor edges until
  stable. The [forward checker](SemanticsPaths.lean) validates the entry
  and every successor independently. At each of 495,834 direct uses the
  cell has been reset on this invocation. A strict decrease in call rank
  rules out a nested invocation of a live owner. Self-recursive
  `zReduce__1` owns no static scratch storage.
* The projected bodies have 19,861 explicit raises and 40,085 calls
  classified as possibly raising. Each such call is followed by an exception
  test in the same block. None of the six flag clears is in the four decoder
  call trees. The [unwind proof](SemanticsUnwind.lean) follows all successors
  after a pending exception in an ordinary decoder frame. Only cleanup calls
  remain, and every projected alternative reaches a return in at most four
  intra-frame jumps. This bound is one plus the maximum checked distance
  of three. It excludes time inside cleanup and assumes those calls return.
* [Nested prefixes](SemanticsFrames.lean) derive the caller's flag
  transition by induction over completed child calls. Neither the flag at
  child return nor successful termination is inferred from the trials.
  No call can access another frame's direct temporary names. The modeling
  of direct uses leaves indirect aliases and physical allocation to separate
  arguments.

The whole table is checked by executing the Lean checker. The generic
correctness proofs were kernel checked. The [closed return graph](semantics_link.md)
additionally represents the 872 indexed roots and 65 helpers as Lean terms,
with kernel proofs for each of those exact tables. Extraction from IR,
decoding the binary table and executing the checker are trusted for the
larger graph.

### Writes and exception representation

[The destination audit](pending_writes/README.md) walks the suffix from each
of the 59,946 possible starts of a pending exception until a catch or
return. Shared suffixes count once per block and start offset. It locates
48,681 local stores, 911 local copies, 25,099 destructor calls on local
objects and 19,855 copies through `throw_location`. Of the remaining calls,
88 construct an undefined small bitvector. Twelve stores and five padding
clears use a hidden result buffer. All 24 direct calls to those six
functions supply a matching caller allocation. A destructor may also
release storage reachable through its argument.

[The byte proof](SemanticsPending.lean) handles arbitrary sequences of
bounded writes and releases. It requires disjointness from the observed
regions and checks the LP64 endpoint, including a write at the last
address. [The ABI composition](SemanticsABI.lean) uses the low bit of
the flag byte, the little-endian 32-bit exception tag and a 16-byte
exception record. It proves preservation of the observable state, flag
and fault under such writes and derives clear entry from a flag reset.
The resulting wrapper theorem takes readback of the initial state,
region separation, actual body effects and returning control paths as
premises. It permits every initial state satisfying those premises.

[The native test](semantics_abi.c) uses the enum, union, copy, release
and constructor definitions taken from the checked model. It checks all
64 old and new tag pairs with both boolean payloads. Live strings must be
copied into distinct storage and survive release of the source. The IR
checks independently locate the tag store in all eight constructors.
These tests do not prove that actual storage always satisfies the layout
and separation premises. Mapping the registers, live string bytes, fault
spans and external effects to the complete Sail state remains open.

### Bit operations and pointer forwarding

[The pointer walk](semantics_extract/src/pointers.mkt) follows the first output argument
through 120 generated and runtime functions. It checks every direct
use of a long-bitvector scratch address, including its result-pointer
spills, forwards and field accesses. These paths read the GMP object
pointer without rebinding it. The [lifetime theorem](SemanticsPointers.lean)
assumes fresh successful allocations, valid frees and no hidden rebinding.
The [bit theorems](SemanticsBits.lean) cover these operand patterns.

| Primitive | Direct sites | Storage condition |
| --- | ---: | --- |
| `append` | 732 | Output distinct from second operand. One result is caller supplied |
| `append_64` | 1,872 | Output always reuses the original descriptor and length |
| `arith_shiftr` | 8 | Output distinct from source. One source is caller supplied |
| `set_slice` | 378 | Slice distinct from output. Two in-place word updates |
| `update_lbits` | 504 | Nineteen in-place updates, with distinct outputs also allowed |
| `update_fbits` | 4,293 | Immediate zero initialization and position zero at every use |

The last primitive fails on `update_fbits(1,0,0)`. Its zero branch
clears the bits of the shifted input bit, so a zero clears nothing.
[The proof](SemanticsFixed.lean) gives the counterexample, proves the
low result bit for every actual call pattern and full equality on
normalized input bits. It proves the proposed one-hot repair for every
64-bit word, valid position and low input bit. The archive's
`bits/update.patch` is a separate candidate, made by a
[Makoto tool](bit_repair/README.md). The policy object and earlier
observations use the original helper. In [linked tests](semantics_bits.c),
the original failed 128 of 512 fixed-width cases and the candidate passed
all 512. Both passed 37,632 long-bitvector calls.

These results use the identified operations' mathematical semantics.
Proof of every GMP operation, caller ownership for arbitrary incoming
pointers, absence of indirect aliasing, canonical widths and values,
resource failures and all other instruction effects is still required.

## Reached calls and choices

[SemanticsReached](SemanticsReached.lean) weakens the storage and
body requirements of the preceding wrapper. A selected call must
come from an actual ordered dispatch, including the updated SEE,
a nonterminal decoder, a successful path to its call site, the
evaluated arguments and that site's return continuation. These
are mathematical paths, with arbitrary register adapters and
initial worlds. They overapproximate physical reachability.

The proof checks input readback at that call. For success, it needs
only the observed state and a clear flag. For failure, it needs
a set flag, state, kind at the actual little-endian address and
the decoded payload. It derives the observation after cleanup by
following the taken exit. Each destructor may change its private
regions. An unchecked exit gets a clear flag from a returning path
through the checked graph. No return trace is needed for checked
exits or for an early result without a body invocation.

For an allowed relation on execution results, `refinement` constructs
one resolution valid simultaneously at all reached calls and all
wrapper bounds. The choice depends on the target, operands and input
state. For a functional policy, `fixed` proves equality with that
policy. Both require proof that the generated bodies realize the
specified results at those calls. Unspecified choices in the
shared early handlers, register adapters and external effects must
still be connected to actual Sail and C. The proof does not model
unbounded divergence or arbitrary host faults.

The [fresh replay](semantics_records/README.md) checks 293 modules. It
also rejects changes to disjointness, the taken cleanup, tag
address, input readback and the evaluated argument vector, each
at its corresponding proof.

## Reproduce

The commands build their Makoto readers with `KAMOTSU`, which has to come
from this checkout. `PROOF_READERS` can name a folder of readers built
beforehand. Run `sh formal/native/reconciliation/semantics_records/test.sh`
and the `test.sh` of the other readers for the small checks. Use a fresh destination for each `--out`. The variables `lean` and
`gmp` name the Lean 4.30.0 binary directory and the GMP prefix. This
build used Apple Clang 21 on Darwin ARM64.

```sh
e=target/services-02
d=formal/native/reconciliation
p="$e/qualification-semantics-20261222"
s="$e/qualification-sail-20261221"
a="$e/qualification-dispatch-20261221/arm64"
b="$e/armv9-policy-20261222"
i="$e/qualification-integrated-20261222"
sh "$d/semantics_ir.sh" --packet "$s" --arm "$a" --build "$b" --gmp "$gmp" --out "$p/ir"
sh "$d/semantics_link.sh" --flow --ir "$p/ir" --lean-bin "$lean" --out "$p/flow"
sh "$d/semantics_link.sh" --ir "$p/ir" --pending "$p/flow" --lean-bin "$lean" --out "$p/pending"
sh "$d/semantics_bits.sh" --packet "$s" --arm "$a" --build "$b" --gmp "$gmp" \
  --ir "$p/ir" --flow "$p/flow" --lean-bin "$lean" --out "$p/bits"
```

Run the [decoder](semantics_decode.md), [choices](semantics_choices.md) and
[return graph](semantics_link.md) commands, then check the composition.

```sh
sh "$d/semantics_ir.sh" --abi --packet "$s" --arm "$a" --build "$b" --gmp "$gmp" \
  --semantics "$p" --integrated "$i" --lean-bin "$lean" --jobs 4 --out "$p/abi"
sh "$d/semantics_link.sh" --reached --packet "$s" --arm "$a" \
  --semantics "$p" --integrated "$i" --lean-bin "$lean" --jobs 4 --out "$p/reached"
```

To check stored results, replace `--out` with `--archive` and omit
`--build`, `--gmp`, `--lean-bin` and `--jobs` with their arguments.
[The packet check](semantics_packet.py) supplies the inputs from the
nested archives. It reruns extraction and checks the stored identities.
Native execution and kernel replay require the fresh commands.
