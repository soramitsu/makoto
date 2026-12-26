# S1 goal comparison on release programs

[real_goals.py](real_goals.py) observes the same canonical Core with
[DataGoalGen](DataGoalGen.lean) and production Ukehi. It extends the
[generated comparison](data_goal.md) to existing packages. The report
counts a body only when Lean returns a complete list equal to Ukehi's,
including the empty list. A refusal is recorded separately. A difference
on any generated list stops the run.

## Reproduce

Use a frozen checkout on Linux or WSL with Python 3.12, Lean 4.30.0,
`leanchecker`, Rust and the locked Cargo dependencies available offline.
Run from the repository root. Each `--work` directory must be new.

```sh
cargo build --release --locked --offline -p makotoc
audit=formal/lean/audit/S1
python3 -B "$audit/real_goals_tests.py"
python3 -B "$audit/real_goals.py" --work /tmp/s1-acceptance \
  --suite acceptance --makotoc target/release/makotoc --print-controls
```

To compare the nine programs from the earlier archive, export the pinned
Norito release closure from local Git objects, including the SHA-2 release
patch. The driver checks the three exported tree digests before and after
Core emission. This uses the library package, never `examples/norito`.

```sh
python3 -B libraries/checkout.py --export-release norito /tmp/s1-pins
python3 -B "$audit/real_goals.py" --work /tmp/s1-archive \
  --suite archive --makotoc target/release/makotoc --libraries /tmp/s1-pins \
  --print-controls
```

`--suite libraries` selects just SHA-2 and Norito. The default
`--suite windows` selects the seven acceptance programs plus `octet`, `pair`
and `workspace`. Add `escape` with `--suite windows-reader`. To also compare
the Windows Ofuda files, point the following variables at directories
containing `<package>.ofuda` for the ten console packages and for `escape`.
Omit both input options to run without a release packet.

```sh
python3 -B "$audit/real_goals.py" --work /tmp/s1-windows \
  --suite windows-reader --makotoc target/release/makotoc --print-controls \
  --windows-inputs "$CONSOLE_INPUTS" --reader-inputs "$READER_INPUTS"
```

For a second run, replace `--makotoc ...` and `--libraries ...` with
`--cores /tmp/s1-archive/inputs` or another directory covering the selected
suite. These are canonical `<package>.json` Core bytes without a trailing
newline. Reusing Core skips source qualification and compiler replay.
The default builds the imported Lean modules in the new work directory
and runs `leanchecker`. For local development, repeat `--lean-cache DIR`
with a trusted overlay first and a base tree second. Every selected
`.olean` must have an adjacent `.lean` matching the checkout. This mode
trusts the cached objects and skips independent kernel replay.

## Reading the result

* `inputs/` contains the Core, Rust `.ukehi` and `.lean-observation` files.
  Both observers require canonical bytes. The Lean observer uses a
  [proved equivalent packing operation](RealGoals.lean) for larger inputs.
* The [Rust observer](real_goals.rs) runs production validation, requires
  empty assumption ledgers and checks identical ordered statement IDs and
  text under V1 and V2. It uses the same V2 term printer as the generated
  comparison. The Python driver checks the body inventory in Core order
  and compares obligation IDs, binder spellings and carriers, hypotheses
  and claims in each function's enumeration order.
* The optional Windows comparison checks a common target and compiler
  build across the packet, package name and kind, rule version, Core,
  definitions and prelude, and every ordered V1 obligation ID, class and
  goal digest. It does not authenticate the packet, replay evidence from
  the Ofuda or inspect machine code.
* `report.json` records the matched IDs and counts by class, refused
  functions and their obligation counts, and the separate totals for
  specification functions, lemmas and examples. These other items are
  included in the denominator. `--require-all` exits unsuccessfully if
  any body was refused, even if that body generated no Ukehi goals.
* `accepted` records `Calls.accepts handed`, `layered` records the call
  order check and `entry_run` records one empty-argument `Calls.enter`
  observation with budget `⟨100000,256⟩` and fuel 200000. Library entries
  are synthetic. An entry can return despite an unsupported body elsewhere.
  `--print-controls` requires the original `transfer` to pass and the Lean
  checker and generator to reject three edits to `main::report`. The edits
  remove the I/O effect, pass a variable to `print_str` and pass a u64 to
  `print_bool`.

## Observed coverage with console support

| Suite | Equal bodies | Matched function obligations / all Ukehi obligations |
| --- | ---: | ---: |
| Seven acceptance programs | 31/35 | 150/317 |
| Ten Windows programs | 35/42 | 216/428 |
| Windows plus reader | 36/44 | 217/433 |
| Linked SHA-2 | 25/25 | 395/661 |
| Pinned Norito | 151/153 | 1,932/2,810 |
| Seven programs plus both libraries | 207/213 | 2,477/3,788 |

The Windows comparison used the x86-64 MSVC packet. It found matching
ordered V1 identities for all 433 obligations. The four acceptance
programs with complete body coverage are `divrem`, `search`, `transfer`
and `fill`. Norito still refuses `payload::put_le` (40 obligations) and
`payload::put_prefix` (51). Each additional Windows program refuses
`main::main`, including `escape` with zero obligations in that body.
The comparison supplies no proof of goal validity or execution safety.
