# Mixed counter matrix derivation

[Packet.check](CounterMatrixPacket.lean) takes fuel, the prelude and the
published Core, Ofuda and evidence files. It uses the [Core goal
generator](COUNTER-GOALS.md) and computes the matrices in Lean before
reading witness weights. Callers supply no external goal, matrix,
conflict hint, branch plan or valuation.

For **every successful call**, `Makoto.S1.Counter.Matrices.Packet.sound`
gives the unique Core projection, the [mixed S1 execution
result](COUNTER-EXECUTION.md), ordered declarations and matrices generated
from that Core, and the authenticated receipt ledger for those same
matrices. It also gives a conclusion at each ordinal.

* [The direct projection](CounterMatrixSource.lean) uses integer and
  Boolean declarations, positive length facts for list parameters, and
  length equality for a whole positive list equality. Unsupported
  hypotheses are dropped as units. An unsupported claim stops the check.
  A prepared field window uses the lower bound, strict endpoint order
  and upper bound against a literal length found in the positive premises.
  The proposition proved is the **projected raw claim** for every typed
  assignment satisfying the projected premises.
* The direct checker invokes [the mixed raw
  translation](../NativeProof/MixedSourceGoal.lean) and
  [the embedded arithmetic checker](../NativeProof/MixedReceipt.lean).
  It checks equality of the packed coefficient vectors before using
  previously established receipt acceptance. The first coordinate is
  the constant and each subsequent coordinate follows binder order.
  Opposing inequalities and negative difference cycles only stop the
  search on a prefix. Each retained prefix still needs evidence.
* Bounds and congruence use a positive literal length equality and
  optionally one whole record equality with the same projection path.
  The numeric conclusion holds for every matching pair of equal records
  and every projection with that length. Only after this bound check is
  the constant contradiction matrix generated for evidence replay.
  [The window lemma](CounterMatrices.lean) separately proves that the
  three endpoint tests imply a nonempty drop/take slice.

The semantic conclusions for projected terms and bounds have explicit
premises. There is no general proof here that arbitrary raw syntax,
record paths and all dropped terms have the intended semantics of their
printed Lean statements. [The original proposition checks](COUNTER-GOALS.md)
address the concrete generated statements directly. The generator and
execution theorem retain the supported mixed counter program shape.
Equivalence to production lowering beyond the measured packages and
soundness for arbitrary Core programs remain open.

## Independent checks

[The literal reader](../../../native/s1_counter_matrix/src/syntax.mkt) consumes every binder,
sequential premise, nested index binder and claim of a statement. It
checks carrier types, projection and update paths. [The independent
lowering](../../../native/s1_counter_matrix/src/lower.mkt) starts from only the statement, class and
selector. It builds arithmetic comparisons, canonicalizes integral
coefficients, interns Boolean formulas, propagates truth assignments and
splits unresolved gates. A false arithmetic atom has coefficients for
`-1 - row`. The result is serialized and compared against the archived
production observation after deriving all entries.

[The graph checker](CounterMatrices.lean) also recomputes the signed
branches with the audited scheduler. For any ordered graph its receipt
theorem proves the evaluated claim under its positive roots. The
[graph VM](CounterMatricesVM.lean) uses the independently computed
difference stopping points. The [raw VM](CounterMatrixSourceVM.lean)
rechecks the generated trees with the embedded checker. The [complete
package VM](CounterMatrixPacketVM.lean) computes its own conflict tests.
It reads comparison rows only after it has accepted the package.

| Release | Goals | Direct | Bounds | Congruence | Branches | Rows | Coefficients |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Combined | 24 | 17 | 5 | 2 | 31 | 445 | 4,738 |
| Nested | 27 | 20 | 5 | 2 | 34 | 562 | 7,771 |
| Grouped choice | 29 | 22 | 5 | 2 | 37 | 707 | 11,352 |
| Total | 80 | 59 | 15 | 6 | 102 | 1,714 | 23,861 |

The six prepared window claims are included in the direct count.
Two difference cycle prefixes occur, one in each of the last two
releases. Every literal derivation is checked against malformed binders,
an unknown selector and an unsupported claim. Other controls remove
the facts needed by each of the 21 bound claims and change the first
constant of every branch. Lean checks zeroed rows, invalid graph roots,
false unconditional direct claims, missing bound premises and five
changes per release to the evidence set, Core, Ofuda, fuel or prelude.

## Reproduce

The offline comparison checks pinned parent reports, source hashes,
generated input trees, release bytes, the exact receipt stores and
every output file. It repeats the literal derivations and Python
controls without invoking Lean. Run from the repository root with
the existing qualification packets under `target/services-02`. Use
`--services PATH` for another copy of that directory. Build Kamotsu from
this checkout and set `KAMOTSU` to that executable. The [native
driver](../../../native/s1_counter_matrix/README.md) measures three
historical source blobs from Git to reproduce the producer identities
in the report. For an exported tree, set `S1_HISTORICAL_SOURCE` to a
checkout of the recorded revision. The driver never executes these blobs.

```sh
e=target/services-02
d=formal/lean/audit/S1
bash "$d/counter_matrices.sh" \
  --archive "$e/qualification-closure-20261222/core-matrices"
```

For a fresh replay, first follow the fresh command in
[COUNTER-GOALS.md](COUNTER-GOALS.md) to create `$work/replay`.
Use Lean 4.30.0. The driver verifies the 290 parent sources and
trusts their compiled objects. It compiles three more modules,
audits 55 theorem declarations and executes all three VMs. The
optional `--generated "$work/replay/generated"` selects an equivalent
fresh inventory in place of the archived one.

```sh
bash "$d/counter_matrices.sh" \
  --lean-bin "$(dirname "$(command -v lean)")" \
  --checked "$work/replay" --out "$work/matrices"
```

The output includes `report.json` and per-release `rows.json`,
`problems.json` and `trees.json`. The recorded qualification also ran
`leanchecker` on the three compiled modules. To repeat this separately
with the same source and parent directory, run the following from
the repository root with the Lean distribution's bin directory on
the path.

```sh
mkdir "$work/kernel"
cp "$d"/Counter{Matrices,MatrixSource,MatrixPacket}.lean "$work/kernel/"
(
  set -eu
  cd "$work/kernel"
  export LEAN_PATH="$PWD:$work/replay"
  for m in CounterMatrices CounterMatrixSource CounterMatrixPacket
  do
    lean -j1 -s131072 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker "$m"
  done
)
```
