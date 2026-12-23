# Excluding periods and checking a submitted model

This extension of [streaming search](../README.md) can reject a
state cap before searching any trajectories. It also verifies an
existing fit without searching for another fit of the same size.

## Example

Consider the readings `0, 0, 1` at times 0, 2 and 4. Any orbit of
at most two states has period one or two. At time 2 its transient
is over. The next two ticks return to the same state, which would
need to emit both zero and one. A three-cycle works, with visits
`0, 2, 1` and the state-indexed readings `0, 1, 0`.

[`submitted`](src/ticket.mkt) checks precisely this certificate with
zero row attempts. The submitter can even set `tried` to `usize::MAX`.
The verifier takes its budget from the caller. It first replays the
supplied path against the sensor and log with `wander::check`. It then
checks exclusion through one state below the claimed size.

```makoto
let ok = ticket::verify(
    &log, &path, &table, answer,
    &mut work, &mut room, &mut ids, fuel,
    [], [], Model { status: 0, states: 0, entry: 0, tried: 0 },
);
```

Depend on `jointticket` here and `widesearch` two levels up. Give
`work` and `ids` one slot per reading, and `room` exactly
`answer.states - 1` intervals. A true result proves both validity
and minimum size. False includes malformed data, a nonminimum model
and an insufficient work budget. For a negative claim run
`ticket::learn` with the desired sensor cap and require **status 1**.

```makoto
let m = ticket::learn(
    &log, &mut work, &mut room, &mut ids, fuel, true,
    [], [], Model { status: 0, states: 0, entry: 0, tried: 0 },
);
```

The three final arguments of each call are erased. Substitute a
competing path, table and model to obtain the corresponding
inequality in the [public contract](src/ticket.spec.mkt). Both
routines use linear workspace. A positive submission needs just
the model, visits and sensor values. Negative claims can be checked
by recomputation. A row budget of zero still allows validation and
lower bounds. No list of excluded alternatives is transmitted.

## Why elimination works

Suppose a rival uses at most C states and has period p. The entry
is at most C − p. Each positive gap advances at least one step until
the cycle is reached. Thus at observation index j ≥ C − p, the
rival is already on its cycle. A fixed delay to observation j + 1
that is a multiple of p must return it to precisely the same state.
Disjoint bands on the two observations rule that out.

The [proof](src/ticket.proof.mkt) covers every period from C down
to 1. Each can use a different pair. The scan costs O(CL) comparisons
in the worst case for L observations and O(1) additional words. It
uses remainders of individual delays and never sums the delays or
multiplies the periods. An early pair or a non-singleton delay window
cannot serve as evidence. If one period survives, the solver falls
back to `stream::certify` with both lower bounds enabled. Passing
`false` for `fast` skips only the preliminary period scan.

## Tests and measurements

Follow [the library commands](../README.md#reproduction) and
[the native benchmark](bench/README.md). All 1,770 obligations
replayed. The interpreter, checked native build, ASan and TSan
agreed on all 61 cases. Interpreter coverage was 116/121 executable
lines. Four single changes in disposable copies each opened a proof
goal. They allowed a transient pair, accepted an uncertain gap,
confused fuel exhaustion with rejection or skipped period one.

The benchmark includes an independent small-machine oracle and a
hand-built certificate. In the three rejection cases the period
test eliminated 131,089, 8,446 and 15,378 row attempts respectively.
A surviving period left all 111 attempts in place, with a measurable
cost for the extra scan. The proof covers the stated autonomous
finite-orbit model. It does not guarantee a quick answer on all logs.
