# Resolve ambiguous hidden states by fixing one delay

`split::learn` runs [`layer::learn`](../README.md) first. If paths
merge and the reconstructed fit fails, it can still prove a minimum
or an exclusion without enumerating combinations of gaps.

For easier fits and a bounded final retry, use
[`probe::learn`](probe/README.md) with the same arguments.
It checks up to 2L row attempts before splitting and at most
32L additional attempts on a still unresolved log.

## Example

At unit spacing the readings 2, [0,1], [0,1], 2 force a three-state
cycle at cap three. Now observe 0 after one or two ticks. The choice
of delay determines which of the two unnamed states emits zero.
Later observations 1, 0, 0 with arbitrary positive gaps are possible.
In contrast, ending with 1 followed by 1 exactly one tick later is
impossible. The [`marker` and `reject` examples](src/split.mkt)
exercise both outcomes, including a timing window at `usize::MAX`.
The unrefined search leaves both logs undecided.

```makoto
let mut work = [log[0]; 8];
let mut parents = [0usize; 24];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let m = split::learn(&log, &mut path, &mut sensor, &mut parents, &mut work, [], [], none);
```

For the eight-sample fit use eight visits and three sensor bands.
In general give `work` and `path` one slot per sample. For L samples
and a cap C, L × C parent indices suffice. The last three arguments
are ghost values for an arbitrary competing explanation. Use
[the benchmark manifest](bench/Kamotsu.toml) for dependencies.

Only use the output path and sensor bands on status 2. Status 1
excludes the cap. Status 0 indicates a bad input or failed check,
including the wrong number of scratch samples. Status 3 indicates
unresolved ambiguity or too little index space. For example, the
[`incomplete` test](src/split.mkt) widens the first uncertain gap
of the exclusion to [1, `usize::MAX`] and gets status 3.

## Why one sweep suffices when it succeeds

For each noninitial gap with 2 to L possible delays, fix it to each
allowed value in turn. Start from the original log each time. If any
branch is undecided, discard that sweep. A later sweep can still
succeed. A decisive sweep partitions **all** explanations by the
delay they use in that row. Each branch either excludes the cap or
finds its minimum. The smallest branch minimum therefore suffices.
If every branch excludes the cap, the original log is infeasible at C.

The [proofs](src/split.proof.mkt) transport a rival to the copy with
its delay fixed. `extend` tracks every rival with an already examined
delay. Reconstruct the winning branch using the same buffers and
check the returned path against the original log. The
[public contract](src/split.spec.mkt) quantifies over a rival, so the
caller can apply the result to an arbitrary explanation. `tried`
describes the winning search, or zero for a sweep exclusion.

The solver never splits a second row inside a sweep. It makes at
most 1 + (L − 1)(L + 1) calls to the layered solver for L ≥ 1,
including any reconstruction. This gives a worst-case bound of
O(L² (L² + L C⁴)) word operations and O(L C + L + C) words of
storage. The time bound follows from loop limits. The proof checks
the conclusions reached, with no claim of a decision for every log.
The [superstring construction](../../superstring/README.md) explains
the general limitation.

## Checks

All 2,969 native obligations replayed. All 90 tests and examples
agreed in the interpreter, checked native, ASan and TSan. Interpreter
coverage reached 93/100 executable lines. Five mutations left proof
goals open. They stopped early, counted an uncertain branch as an
exclusion, chose a larger candidate, omitted the final path check
or ignored a change to a reading's upper bound.

The [native oracle and benchmarks](bench/README.md) compare all
59,049 five-reading cases at caps one to three. The extra pass
settled 810 more minima and 762 more exclusions, leaving 108 cases
for a separately budgeted search.
