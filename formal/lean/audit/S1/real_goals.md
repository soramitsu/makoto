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
  --suite acceptance --makotoc target/release/makotoc --print-controls --declarations --require-all
```

To compare the nine programs from the earlier archive, export the pinned
Norito release closure from local Git objects, including the SHA-2 release
patch. The driver checks the three exported tree digests before and after
Core emission. This uses the library package, never `examples/norito`.

```sh
python3 -B libraries/checkout.py --export-release norito /tmp/s1-pins
python3 -B "$audit/real_goals.py" --work /tmp/s1-archive \
  --suite archive --makotoc target/release/makotoc --libraries /tmp/s1-pins \
  --print-controls --require-all
```

`--suite libraries` selects just SHA-2 and Norito. The default
`--suite windows` selects the seven acceptance programs plus `octet`, `pair`
and `workspace`. Add `escape` with `--suite windows-reader`. To also compare
the Windows Ofuda files, point the following variables at directories
containing `<package>.ofuda` for the ten console packages and for `escape`.
Omit both input options to run without a release packet.

```sh
python3 -B "$audit/real_goals.py" --work /tmp/s1-windows \
  --suite windows-reader --makotoc target/release/makotoc --print-controls --declarations --require-all \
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
* `--declarations` additionally checks the complete ordered inventory
  of [specification functions](DataSpecQuestions.lean),
  [lemma bodies](DataLemmaQuestions.lean) and
  [contract examples](DataExampleGoals.lean). Each declaration must
  generate a list, including an empty one when appropriate. The report
  keeps `matched_ids` for executable functions, `declaration_ids` for
  these declarations and `compared` for their combined count. The flag
  is intended for the eleven Windows fixtures. Library runs below use
  the function comparison.
* `lemma_laws` records additional conclusions required at executable
  call sites. These have their own IDs and never replace production
  questions. `law_checks` lists those recognized by the proved rules
  under the specification equations. `modeled` reports the separate
  existence check for a whole-package interpretation. The observer
  tries declaration order as the level assignment for acyclic definitions.
  See [package verification](data_package.md) for the distinction.
* `accepted` records `Calls.accepts handed`, `layered` records the call
  order check and `entry_run` records one empty-argument `Calls.enter`
  observation with budget `⟨100000,256⟩` and fuel 200000. Library entries
  are synthetic. An entry can return despite an unsupported body elsewhere.
  `--print-controls` requires the original `transfer` to pass and the Lean
  checker and generator to reject three edits to `main::report`. The edits
  remove the I/O effect, pass a variable to `print_str` and pass a u64 to
  `print_bool`.

## Observed coverage

| Suite | Equal bodies | Function questions | All questions compared / total |
| --- | ---: | ---: | ---: |
| Seven acceptance programs | 35/35 | 192 | 317/317 |
| Ten Windows programs | 42/42 | 264 | 428/428 |
| Windows plus reader | 44/44 | 265 | 433/433 |
| Linked SHA-2 | 25/25 | 395 | 395/661 |
| Pinned Norito | 153/153 | 2,023 | 2,023/2,810 |
| Seven programs plus both libraries, functions only | 213/213 | 2,610 | 2,610/3,788 |

The Windows comparison used the x86-64 MSVC packet. It found matching
ordered V1 identities for all 433 obligations. The 168 declaration
questions comprise 108 examples, 40 lemma questions and 20 specification
questions. The static and call order checks accepted every package.
The interpretation check succeeded on all eleven Windows programs.
It remains open for the complete SHA-2 and Norito libraries. All five
Windows and three Norito call laws matched the derivations. Matching a
transcript alone proves neither goal validity nor execution safety.

Run the input controls using the proof directory produced by
[data_package.py](data_package.md). These include all byte values,
end of file and checks of the next unread response. The
[scratch controls](scratch.md) also exercise invalid call shapes.

```sh
export LEAN_PATH=/tmp/s1-package
for check in ReadInputs ScratchInputs; do
  lean -j1 -s131072 -DwarningAsError=true --run "$audit/$check.lean" /tmp/s1-windows/inputs
done
```
