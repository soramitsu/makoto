# Lean conformance tests

Run these commands in `formal/lean` with a current `kamotsu` on `PATH` or `KAMOTSU`
set to its absolute path. Each launcher builds a fresh checked Makoto package.
The first two commands run without Lean.

```sh
sh tests/check_inputs.sh
sh tests/check_tokens.sh
lake build --wfail Makoto.V2 Makoto
lake env sh tests/check_proofs.sh
lake env sh tests/real/run.sh
```

- `producer` checks the Lean version, package list and toolchain pin at the start
  of `check.sh`. It checks A1 frontend options, module bytes, declaration separators,
  numeric carriers, binder layout and hypothesis order. Both elaboration
  suites use its A1 proof wrapper. The conformance suite also tests a full
  256-arm match, empty modules and three rejected definitions.
- `schedule` checks the expected programs and obligation ids against Ukehi's
  golden packages. It verifies the package-format script headers and digests
  and matches every open goal with a negated theorem. The shell workers run
  the Lean frontend and theorem audit in isolated directories under `.lake`.
  `check_inputs.sh` covers disagreements among the source, expected outcomes,
  proof scripts and refutation declarations.
- `tokens` checks all authored UTF-8 files under `formal/lean`, including comments,
  string literals and documentation. It excludes `.lake` and `__pycache__`.
  The launcher exercises both accepted and rejected examples before scanning.
  The reviewed V2 declarations in `tokens/signatures.txt` and reviewed words
  in the checker use a `k_` prefix so the same policy applies to the checker.

## Real-goal selection

```sh
lake env sh tests/real/run.sh --program aggregates --goal 1 --jobs 2 --record /tmp/goal.txt
```

Use `--golden DIR` to choose a tree in place of `crates/ukehi/tests/golden`.
An absent tree skips this test. Repeat `--program NAME` to select several
programs. Repeat `--goal N` within one program to select individual obligations.
Selecting goals omits the whole-program refutation module. `--no-audit` skips
the theorem dependency checks. `--record FILE` writes one line per automatic
search with the program, goal number, outcome and obligation id in order.

## Unicode word boundaries

`tokens/words.txt` contains 775 maximal non-ASCII ranges from Unicode 17.0.0,
generated with ICU4C 78.3. To reproduce it, iterate code points U+0080 through
U+10FFFF. Include exactly those for which
`U_GET_GC_MASK(cp) & (U_GC_L_MASK | U_GC_N_MASK)` is nonzero. For each run
write the decimal start and exclusive upper bound on one line, separated by
a single space. The scanner recognizes ASCII letters, digits and underscore
directly and binary-searches this table for a non-ASCII neighbor of a match.
