# Arm feature initialization and lookup

There are 258 constructors in the pinned Sail `Feature` enumeration
and 259 Boolean vector elements. Index 258 is never a feature. The
last valid feature, `FEAT_TRBE_MPAM`, has index 257. The emitted match
leaves its last arm unguarded, so supplying an arbitrary C integer
instead of a valid feature would invalidate the ordinal argument.

## Projection

[The reader](feature_bank.py) checks declaration order, all 258 source
registers and their defaults, and all writes of `InitFeatureImpl`.
It matches the repaired C enum, full match for `num_of_Feature`,
in-place stores, lookup, allocation size and vector bodies. The C
reader also checks the declarations, number of occurrences and startup
and finish routines for the 258 initializer scratch integers and the
lookup scratch integer. It covers the four contiguous writes that clear
AA64EL0 through AA64EL3 in `TakeReset`. The caller supplies whether
that block executes. The 168 direct unit wrappers select 158 different
features. These include `HaveFlagManipulateExt` and `HaveFlagFormatExt`.

[FeatureBank.lean](FeatureBank.lean) proves the ordered search returns
the declaration index for every valid feature. It checks representable
conversion from nonnegative signed 64-bit input through an unsigned
64-bit word to a signed 32-bit vector index. The prefix theorem
describes every cell after each prefix of a block of stores. The
initialization theorem covers arbitrary initial vector contents,
arbitrary implementation-register assignments and both reset choices.
Every query then agrees with Sail. The last slot retains its old value.

The generated `FeatureConfig.lean` instantiates the two [flag
queries](flag-effects.md) at indices 108 and 131 and composes them with
all three selector and body theorems.

[FeatureDimensions.lean](FeatureDimensions.lean) uses the same alias
table to discharge the feature assumption at all 39 [SME
decoders](execution-dimensions.md). Every selected index is above
seven. The four conditional reset writes therefore cannot change the
result. For example, `HaveSMEB16B16` selects `FEAT_SVE_B16B16` at 253.
The proof follows the actual `CurrentVL_read` choice for 38 decoders
and the direct streaming read for the other decoder. It returns the
same ordered read requests and decoder result for any common
streaming and non-streaming lengths and any one-bit SM value.
Streaming length is read first, even when non-streaming length wins.
The model leaves both underlying length calculations open. It
assumes their normal return and stable feature and SM values.

Twenty-one conclusions passed the axiom audit. The reader rejected
955 edits across ordinals, initializer indices, registers, wrapper
arguments, reset writes, vector accesses, alias tests, allocation
parameters and the length selector.

The mapping from source and C syntax to these operations remains
trusted. The model assumes valid vector storage, successful primitive
calls, normal scratch lifetimes, no intervening writes and no concurrent
access. The proof starts with the register assignments supplied to the
initializer. It does not establish the values computed by all boot
paths, the guard of the reset block or the behavior of an invalid enum.

## Native check

[The driver](feature_trials.py) first observes the complete repaired
Arm model after `model_init`, then after `z__InitSystem`. The count of
enabled registers changes from 250 to 249. The first vector is zero.
After system initialization 249 feature entries are enabled.

The driver then sets each one-hot and one-cold assignment, the two
alternating patterns and both constant patterns, with both spare-slot
values. It prefills every feature slot with the opposite value before
calling the initializer. After reading back the vector it inverts all
source registers and queries all features. It checks the vector length,
base address and pending exception flag throughout. All 1,040 direct
assignments and the two default states matched, covering 268,836
direct queries and 2,084 wrapper calls. Six changed observations were
rejected. The 777-byte records retain registers, the complete vector,
the 258 replies and the two wrapper replies.

## Reproduction

Use the paths in the [flag guide](flag-effects.md). The two archive
commands work without Lean, Clang or the native program. For fresh
proofs use Lean and `leanchecker` 4.30.0. For native execution use the
matching Apple linker, repaired object and GMP. The measured build
reused the same 89 checked parent objects as the flag audit. It
recompiled both flag modules, all three dimension prerequisites and
the three feature modules. Omit
`--checked DIR` as below to rebuild the parent modules too.

```sh
d=formal/native/reconciliation
python3.12 -OBS "$d/feature_bank.py" --packet "$packet" --arm "$arm" \
  --dimensions "$root/execution-dimensions" --flags "$root/flag-effects" --archive "$root/feature-bank"
python3.12 -OBS "$d/feature_trials.py" --packet "$packet" --arm "$arm" \
  --archive "$root/feature-trials"
python3.12 -OBS "$d/feature_bank.py" --packet "$packet" --arm "$arm" \
  --dimensions "$root/execution-dimensions" --flags "$root/flag-effects" --lean-bin "$leanbin" --out "$work/feature-bank"
python3.12 -OBS "$d/feature_trials.py" --packet "$packet" --arm "$arm" \
  --object "$fixed_object" --gmp "$gmp" --out "$work/feature-trials"
```
