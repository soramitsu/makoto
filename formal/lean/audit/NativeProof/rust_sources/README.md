# Rust source checks for native proofs

Run these commands from `formal/lean` after building the audit modules.
Each command first compares its baseline with the checked-in Lean file.
With `--mutations`, it also runs the refusal cases and compiles every
changed model against its original consumers.

```sh
lake env bash audit/NativeProof/selector_dispatch.sh --mutations
lake env bash audit/NativeProof/statement_terms.sh --mutations
lake env bash audit/NativeProof/statement_term_syntax.sh --mutations
```

Omit `--mutations` for a baseline check. Use `--write` to regenerate a
model for review. The generated headers retain their historical names
for byte-for-byte reproducibility. The wrappers build the Makoto package
in a temporary directory or reuse the executable at `RUST_SOURCES`.

## What is checked

- The selector reader reconstructs each dispatch route and the conditions
  that guard it. The pinned `SelectorDispatch` proof checks the result.
- The printer reader derives syntax types, binder operations, classifiers
  and every `Printer::term` match arm from Ukehi. Each Rust loop becomes
  structural recursion over a Lean list. A saved error must propagate
  immediately after the printer closes its binders.
- The syntax reader independently reconstructs the observer's JSON
  encoding of each binder, type, pattern and term. It pins both the
  ordered export and the call that obtains the original statement.
  The `StatementTerms` and `StatementTermGoal` proofs compare the models.

The readers accept a restricted Rust vocabulary. The reviewed imports,
protected names and fixed code patterns are in each reader's `rules.json`.
The shared lexer skips comments and literals when locating balanced
blocks, and the crate scan checks for macro imports and redefinitions.
These checks assume the reviewed meanings of library methods, macros and
formatting operations. The printer models the three unsigned counters
with natural numbers. Bounds on actual runs require the separate counter
and released-statement checks.

The controls use unique source edits in `controls.json`. The mutation
runner accepts a changed model only when its specified consumer reports
a located Lean error. The baseline and all preceding modules must compile.
