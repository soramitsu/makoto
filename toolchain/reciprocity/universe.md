# Native universe and binder checks

[Universe operations](universe.mkt) compare symbolic levels for all
natural assignments. [The record reader](levelread.mkt) maps export
numbers to checked level ids. [The scope pass](scope.mkt) checks free
variables and level arities throughout the two exported proof graphs.
These components run in Makoto without an external prover.

## Symbolic comparison

A level is zero, a named parameter, a successor, a maximum or an
impredicative maximum. The last operation satisfies

```text
imax(a,b) = 0          if b = 0
imax(a,b) = max(a,b)   if b > 0.
```

Each level is either always positive or positive exactly when at least
one parameter in a computed set is positive. Zero has the empty set.
A parameter has a singleton set. A successor is always positive.
Maximum takes the union and is always positive if either operand is.
An impredicative maximum has the positivity condition of its right
operand.

The checker splits on zero versus positive only for parameters used in
a right operand's positivity test. A positive parameter is represented
by `t+1` with an arbitrary fresh natural `t`. An untested parameter is
represented by `t` and a zero parameter by the constant zero. Every
`imax` now has a fixed branch in this region.

The resulting expression denotes

```text
max(C, t_1+d_1, ..., t_r+d_r).
```

Here `C` is the value at the all-zero assignment of the fresh parameters.
Each other column retains the largest offset for that variable, or an
absence marker. A successor increases the baseline and every present
offset by one. Maximum combines corresponding columns by maximum.

Componentwise order is sufficient by monotonicity. It is necessary by
setting all fresh parameters to zero to compare baselines, then taking
each parameter arbitrarily large to compare its offsets. Equality is
order in both directions. This covers all unbounded natural assignments.
Concrete evaluation in the test suite provides a separate regression
check.

## Integration

Create `universe::empty()` and `levelread::empty()` together, keeping
the same pair throughout a replay. Level id zero is reserved for the
constant zero. Pass each canonical level row without its newline, with
the highest name id already read, to `levelread::record`. Use
`levelread::resolve` to check a raw id against the enclosing declaration's
parameter names. `lookup` alone only checks that the raw id exists.
The caller must supply canonical, distinct ids for distinct names.

`universe::subst` instantiates all formal parameters simultaneously.
The caller checks the supplied arguments in the surrounding scope.
`universe::equal` and `universe::leq` return `Some(true)` only for an
established judgement. `None` indicates unsupported input or exhaustion.
For example, the free parameter in `imax(u,0)` is checked for scope even
though the level is extensionally equal to zero.

The table supports 32,768 internal levels including zero. The wire
mapping supports 16,383 explicit records and 128 distinct parameter
names. One comparison supports up to 256 reachable nodes including
zero, 31 distinct parameters and 33,554,432 region-by-node-by-column
visits. These are syntax and work limits.

## Scope replay

Each expression records the union of its free level names and the
minimum number of enclosing term binders it needs. A binder discharges
one index in its body. Its domain and a let-bound value remain in the
outer context. Every declaration type, value and recursor rule body
must be closed in term variables and use only the level names bound by
the declaration. Constant uses record a required level arity which
must agree with the eventual declaration, even within an inductive block.

The scanner accepts the pinned 3.1.0 export header and field order. It
limits lines to 4,096 bytes, expressions to 25 million and nonzero name
ids to two million. The unit tests check a change to a recursor rule's
scope, constant arity mismatches, out-of-scope level references,
dangling indices and cyclic references, among other cases.

| File | Explicit level records | Expressions | Declarations including constructors and recursors |
| --- | ---: | ---: | ---: |
| `euler.ndjson` | 314 | 933,935 | 12,635 |
| `norm.ndjson` | 6,634 | 20,932,419 | 118,648 |

Both runs passed with the pinned Makoto seed, including separate builds
with address and undefined-behaviour sanitizers. Reproduce from the
repository root with the local exports and bootstrap seed available.

```sh
set -eu
export PATH=/usr/bin:/bin
d=$(mktemp -d)
cp toolchain/reciprocity/scope.mkt "$d/main.mkt"
cp toolchain/reciprocity/universe.mkt toolchain/reciprocity/levelread.mkt "$d/"
sh toolchain/input.sh "$d" universe levelread > "$d/input"
target/toolchain/makoto-seed < "$d/input" > "$d/scope.c"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$d/scope.c" -o "$d/tests"
"$d/tests"
cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$d/scope.c" -o "$d/scope"
"$d/scope" target/reciprocity/exports/euler.ndjson
"$d/scope" target/reciprocity/exports/norm.ndjson
```

This pass checks scope on the provided numbered graph. It does not
establish canonical name uniqueness, constant dependency order, axiom
policy, declaration admissibility, inductive positivity, recursor
correctness, term typing or the identity of the intended proposition.
Each remains a separate prerequisite of complete proof verification.
