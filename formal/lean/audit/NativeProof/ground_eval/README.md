# Ground evaluator source audit

Run these checks from the repository root with the locked Cargo dependencies
and [Lean prerequisites](../../../../../docs/native-proof-tasks.md) available.

```sh
audit=formal/lean/audit/NativeProof
bash "$audit/ground_source.sh" --mutations --big-proofs
bash "$audit/raw_ground.sh" --cases
```

Both drivers build temporary copies of this package. Set `KAMOTSU` to choose
the compiler, or `GROUND_EVAL` to select a matching prebuilt executable.
Use `--write` for a deliberate regeneration of the Lean source. The raw
driver rewrites the case file only when `--cases` is also present.

[The guards](guards.rs.in) check the evaluator, selectors, codec and
quantifier paths against reviewed Rust fragments. [The arithmetic reader](src/arithmetic.mkt)
extracts the checked operators, casts, limits and zero cases. Each choice must
have a known Lean interpretation and reproduce the selected Rust token stream
when inserted into the independent [word](word.rs.in), [binary](binary.rs.in),
[truncation](trunc.rs.in) and [exact-integer](big.rs.in) templates. The
exact-integer check covers that complete module outside its tests.
The raw reader separately derives the infix enumeration and short-circuit
patterns from the checked source.

The Rust observers [ground_cases](../ground_cases.rs) and [raw_ground](../raw_ground.rs)
execute Ukehi. Each [compiled change](changes.json) is enabled separately.
For bounded evaluation the disabled probe must agree byte for byte with
the ordinary production library. A changed result or a Rust panic can
detect a bounded mutation. A failed launch or process signal now fails
the audit. Raw evaluation requires a changed result and a successful exit
for every variant. The proof controls first compile an unmodified Lean
baseline and require a located error in `GroundValues` for each altered
operator.

The migration compared all four generated Lean files, five exact-operator
proof cases, four staged Rust files and 19 Rust mutation outcomes with the
previous tools. Source comparisons agreed on 59 accepted and 46 rejected
changes. The bounded check covered 97 original expressions, 9,360 word cases,
both contextual selectors, eight refusals, twelve compiled mutations and
four failed Lean proofs. Raw evaluation covered 109 tagged cases, twelve
original expressions and seven compiled mutations.

The release verifier replayed all 3,161 goals. The locked build reproduced
the executable and Ofuda byte for byte. All 705 interpreter examples agreed
with their native results.
