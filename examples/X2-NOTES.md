# X2 — acceptance packages `divrem` and `ledger`: notes

Work package X2 (rows 5 and 7 of `kotowari/06-bootstrap.md` §4). Owned paths:
`examples/divrem/**`, `examples/ledger/**`, `crates/kamotsu/tests/{divrem,ledger}.rs`, this
file. Tools built into `target/X2` (at the time a debug build of the Rust packages `kamotsu`
and `makotoc`, rebuilt once with `sha2` optimised, see F5; now
`sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto`); every command
below was run from the package directory with `KAMOTSU_JOBS=2` or `1`. Nothing outside the
owned paths was edited; nothing was committed.

Wording: "released" below means *a release Ofuda that `kamotsu verify` accepted under the
built-in strict policy at stage S0*; nothing more is claimed.

## Bringing the packages up

Both packages were copied from `crates/makoto-front/tests/packages/<p>` and given the full
`[verification]` table of `examples/transfer/Kamotsu.toml`. No `Kotowari.toml`: the built-in
strict policy (one positive and one negative example per public exec function) applies, and
both packages meet it (divrem: `quot` 3+/1−, `rem` 2+/1−; ledger: `transfer` 2+/1−).

**No source, specification or example was changed** in either package; the only additions
are the manifests' `[verification]` tables, the proof scripts under `proofs/` and
`Kamotsu.lock`. In particular no `.spec.mkt` file was edited.

## divrem (42 obligations)

`kamotsu prove` with the baseline portfolio (re-measured 2026-12-01, `ukehi_auto/1` as
provisioned at the time): 38 of 42 closed; open, all `W0006` (no evidence):

| Obligation | Why the portfolio fails | Script |
| --- | --- | --- |
| `divrem::truncation#d.lemma.2` (`abs(trem) < abs(y)`) | needs the bounds of the truncating remainder; the model is written with Euclidean `/`, the bounds are about `Int.tmod` | `proofs/divrem/truncation.proof` |
| `divrem::truncation#d.lemma.3` (`trem == 0 \|\| (trem < 0) == (x < 0)`) | needs the sign of `Int.tmod` | same file |
| `divrem::rem#s11.div_zero.1` | **true goal, portfolio limitation**: see finding F1 | `proofs/divrem/rem.proof` |
| `divrem::rem#s13.postcondition.1` | needs `Int.tmod x y = trem(x, y)` (nonlinear: `x - tquot * y`) and the nested join of F1 | same file |

The `rem#s11.div_zero.1` suspicion was checked first: the fixture's `rem` **does** guard both
exceptional cases before its `%` — `if y == 0 || (x == i32::MIN && y == -1) { None } else {
Some(x % y) }` — and the goal printed by `kamotsu explain` is valid (case analysis on the two
branch temporaries). So the program was not changed; the goal got a script.

Scripts: each first proves `sf_tquot x y = Int.tdiv x y` (Lean core
`Int.tdiv_eq_ediv_of_nonneg`, library `Makoto.Word.tdiv_of_neg`) and from it
`sf_trem x y = Int.tmod x y` (`Int.tdiv_mul_add_tmod`, `omega`), then uses Lean core
`Int.lt_tmod_of_pos`, `Int.tmod_lt_of_pos`, `Int.tmod_neg`, `Int.tmod_nonneg`,
`Int.neg_tmod`. The two `rem` scripts split on the branch temporaries `t0_0` and `t2_0`.
Every script was developed against the real generated base (Defs/Goals oleans of the run)
with the pinned Lean 4.30.0 and the provisioned producer library before being committed.

## ledger (77 obligations)

Open with the baseline portfolio, as in the integration snapshot:
`ledger::sum_update#s2.assert.1`, `#s4.assert.1`, `#d.lemma.1`, `ledger::@example1#d.example.3`.
Scripts in `proofs/ledger/sum_update.proof` and `proofs/ledger/@example1.proof`:

- `#s2.assert.1`, `#s4.assert.1` (the prefix of `s.update(i, v)` is `init`, resp.
  `init.update(i, v)`): pointwise with `Makoto.Seq.ext`, `len_subrange`, `len_update`,
  `get_subrange`, `get_update`, `get_update_miss`.
- `#d.lemma.1` (the conclusion): unfold `sum` once on `s.update(i, v)` and on `s` with the
  definition's equation `MakotoPkg.m_ledger.sf_sum.eq_def` (both non-empty; the domain guard
  of the updated sequence from `h1`, `h2` and `get_update`), then either the updated slot is
  the last one (`h7`, `get_update_hit`) or it is in the prefix (`h9`, the induction hypothesis
  `h8` obtained by the lemma's recursive call, `get_update_miss`, `get_subrange`); `omega`.
  The induction itself is the source lemma's recursive call (`decreases s.len()`), whose
  `termination` and `precondition` obligations the portfolio closes.
- `@example1#d.example.3` (the positive example, whose last conjunct is
  `sum([7, 3]) == sum([10, 0])`): `sum` evaluated on the two literals by three unfoldings
  each (`decide` on the literal lengths, prefixes and lookups), then `ukehi_auto` for the
  remaining conjuncts.

## Findings

### F1 (ukehi_auto, portfolio completeness; not a soundness issue)

A `div_zero` guarded by a short-circuit condition is not closed by the portfolio.

- Crate: the proof library's portfolio (`formal/lean/Makoto/Proof/Auto.lean`, `ukehi_auto/1`).
- Command: `kamotsu prove` (`KAMOTSU_JOBS=1 KAMOTSU_EVIDENCE_CACHE=off`) on

  ```
  fn rem_or(x: i32, y: i32) -> i32 {
      if y == 0 || (x == i32::MIN && y == -1) { 0 } else { x % y }
  }
  fn rem_if(x: i32, y: i32) -> i32 {
      if y == 0 { return 0; }
      if x == i32::MIN && y == -1 { return 0; }
      x % y
  }
  fn main() { let a = rem_or(7, 2); let b = rem_if(7, 2); }
  ```

- Expected: both `div_zero` goals closed (both are valid; the guards are identical).
- Actual: `main::rem_if#s10.div_zero.1` accepted (portfolio); `main::rem_or#s11.div_zero.1`
  open, `W0006` no evidence ("1 of 2 attempted obligations proved; 1 open").
- Diagnosis (from reading the portfolio): `||` and `&&` lower to nested joins, so the facts
  for the inner `&&` are implications under `t0_0 = false` *and* `t2_0 = true/false`
  (`h8`–`h12` of `kamotsu explain divrem::rem#s11.div_zero.1`). The `prepare` pass splits the
  disjunctive hypotheses and activates join facts once (`ukehi_join`); the inner disjunction
  `t2_0 = true ∨ t2_0 = false` only becomes a split after that, so the doubly-guarded
  implications are never forwarded. A three-line script (`cases t0_0 <;> cases t2_0 <;>
  simp_all`) closes it.

### F2 (kamotsu explain / Ukehi name map, cosmetic; already noted by K)

A ghost `let` and the well-formedness fact that follows it carry the same origin text:
`kamotsu explain ledger::sum_update#d.lemma.1` shows `h4: s0: ghost init = …` and
`h5: s0: ghost init = …`, where `h5` is the element-range `wf` of `init`.

### F3 (environment)

The host load average was 200–450 during most of this work (other projects' builds); every timing
below is inflated accordingly. No Saniwa provisioning failure (`W0002`) was seen.

### F4 (observation: orphan scripts after a renumbering edit)

Scripts are keyed by site ids (`rem#s11…`). Dropping the guard inside `rem` itself renumbers
`rem`'s sites, so `makotoc obligations` / `kamotsu prove` on that mutant stop with
`U0104 proofs/divrem/rem.proof:8: divrem::rem#s11.div_zero.1 is not an obligation of this
package` (A2 §7: orphans are errors) before any goal is attempted — a refusal, but not the
`div_zero` one. The rejection fixture therefore drops the guard from `quot`, whose goals have
no scripts. Not a defect; worth knowing when writing mutation fixtures for scripted items.

### F5 (observation: where the time goes)

`sample` of a running `kamotsu build --release` showed it inside
`saniwa::toolchain::locate → freeze_program → sha256 (soft)` for minutes: every command that
locates the kernel re-digests the pinned Lean installation in an unoptimised (debug) build.
Under this host load that dominated `build --release` and `verify`. Following the lead's tip,
the tools were rebuilt at 20:21 with
`--config 'profile.dev.package.sha2.opt-level=3'` (no source changed; the build digest, hence
the locks, unchanged — confirmed below) and the same `--config` was passed to the later
the Rust test runs. With it a locked `divrem` release took 1 min 48 s instead of 18 min and a
`verify` 33 s instead of 10–14 min.

## Commands and results

All from the package directory, `target/X2/debug/kamotsu`, `KAMOTSU_JOBS=2` unless noted
(`=1` where another of my pipelines ran at the same time). Wall times are under host load
200–450.

### divrem

| Command | Exit | Result |
| --- | --- | --- |
| `check` | 0 | 6 functions, 4 spec functions, 1 lemma, 7 examples |
| `fmt --check` | 0 | 4 files, 0 not canonical |
| `lint` | 0 | 0 lints |
| `test` | 0 | 9 of 9 (2 tests, 7 examples) |
| `test --native` | 0 | 9 agree, 0 disagree, 0 not run natively |
| `run` | 0 | `-3 -1 -3 1 undefined undefined undefined` (one per line) |
| `prove` (no scripts) | 1 | 38 of 42; open: the four goals above (5 min 36 s) |
| `prove` (with scripts) | 0 | 42 of 42: 38 portfolio, 4 scripts (7 min 51 s) |
| `build` | 0 | checked executable; its output equals `run`'s |
| `build --release` | 0 | 42 proved, Ofuda `sha256:dc43c489…ea23a`, artifact `sha256:e353e782…a8d63a`, "a second build reproduced the bytes" (20 min) |
| `verify target/release/divrem.ofuda target/release/divrem` | 0 | **accepted** (strict built-in policy `sha256:37b61be0…32cc`, stage S0; 42 replayed) (10 min) |
| `build --release --locked` (`JOBS=1`) | 0 | lock matched before proving; Ofuda, executable and lock byte-identical to the first release (18 min) |
| `verify …` again (`JOBS=1`) | 0 | **accepted**, same triple (14 min) |
| `explain divrem::rem#s11.div_zero.1` | 0 | "the lock records a proof by sha256:7405…" / "script in proofs/divrem/rem.proof" |
| `audit` | 0 | capabilities `[io]` confined; ledger 0 entries |
| tools rebuilt with optimised `sha2`: `build --release --locked`, `verify` (`JOBS=1`) | 0, 0 | committed lock still matches (same build digest); Ofuda and lock byte-identical; **accepted** (1 min 48 s; 33 s) |

Lock: 38 entries `portfolio/ukehi_auto/1`, 4 entries with script digests.

Rejection fixture (measured on a scratch copy with `prove --item divrem::quot`, then in
`tests/divrem.rs`): with `if x == i32::MIN && y == -1 { return None; }` removed from `quot`,
`divrem::quot#s4.div_zero.1` is open (false: `x = i32::MIN, y = -1`) and so is
`divrem::quot#s6.postcondition.1`. The latter is *valid* — the range fact for `x / y` that
follows the (open) `div_zero` obligation excludes `i32::MIN / -1` — but the portfolio does not
find the case split. The test requires the `div_zero` id and allows only that postcondition
besides it.

### ledger

| Command | Exit | Result |
| --- | --- | --- |
| `check` | 0 | 4 functions, 1 spec function, 1 lemma, 3 examples |
| `fmt --check` | 0 | 4 files, 0 not canonical |
| `lint` | 0 | 0 lints |
| `test` | 0 | 5 of 5 (2 tests, 3 examples) |
| `test --native` (`JOBS=1`) | 0 | 5 agree, 0 disagree, 0 not run natively |
| `run` | 0 | `true 70 50 30 false` (one per line); `main` returns 0 |
| `ukehi_auto` alone on the four scripted goals (scratch elaboration of the A1 §8.7 wrapper against the real base) | — | all four fail: `s2.assert.1` and `@example1#d.example.3` "left open goals", `s4.assert.1` and `d.lemma.1` "exhausted its search budget" |
| `prove` (with scripts, `JOBS=1`) | 0 | 77 of 77: 73 portfolio, 4 scripts (38 min) |
| `build` | 0 | checked executable; its output equals `run`'s, exit status 0 |
| `build --release` (`JOBS=1`) | 0 | 77 proved, Ofuda `sha256:36cabc3e…0d6eb`, artifact `sha256:7ad9e194…410f7`, "a second build reproduced the bytes" (20 min) |
| `verify target/release/ledger.ofuda target/release/ledger` (`JOBS=1`) | 0 | **accepted** (strict built-in policy `sha256:37b61be0…32cc`, stage S0; 77 replayed) |
| `build --release --locked` (`JOBS=1`) | 0 | lock matched before proving; Ofuda, executable and lock byte-identical to the first release (4 min) |
| `verify …` again (`JOBS=1`) | 0 | **accepted**, same triple (4.5 min) |
| `explain ledger::sum_update#d.lemma.1` | 0 | "the lock records a proof by sha256:0c57…" / "script in proofs/ledger/sum_update.proof" |
| `audit` | 0 | capabilities `[io]` confined; ledger 0 entries |

Lock: 73 entries `portfolio/ukehi_auto/1`, 4 entries with script digests.

Rejection fixture (measured on a scratch copy with `prove --item ledger::transfer`, then in
`tests/ledger.rs`): with `ledger[to] += amount;` changed to `ledger[to] += amount + 1;`, 34 of
38 `transfer` obligations close and exactly four are open:
`ledger::transfer#s24.postcondition.2` (`result ==> ledger[to] == old(ledger[to]) + amount`)
and `#s24.postcondition.6` (`sum(ledger) == sum(old(ledger))`) at the successful return, and
`#s19.overflow.1` (`amount + 1`) and `#s20.overflow.1` (the credit). The two overflow goals are
genuinely false for the mutant (`amount == u64::MAX`; `ledger[to] == u64::MAX - amount`), so a
static refusal of this mutant necessarily lists them too; no input choice can remove an
obligation. "Fixture inputs chosen so the mutant does not overflow first" is realised
dynamically: on the package's own inputs (`main`, the two `#[test]`s, the examples) the mutant
never overflows, and `kamotsu test` refuses it with `K0503 test
main::transfer_leaves_other_slots failed — contract check ledger::transfer#s24.postcondition.2
failed, … #s24.postcondition.6 failed` (and `K0504` for `@example1` and `@example3`), no fault.
The test asserts both.

### End-to-end tests

`crates/kamotsu/tests/divrem.rs` and `crates/kamotsu/tests/ledger.rs`, after
`tests/transfer.rs`, using the shared helpers of `tests/common` (not edited) and passing
`KAMOTSU_JOBS` through (default 2):

- `divrem_check_test_build_release_and_verify` / `ledger_check_test_build_release_and_verify`:
  check, `fmt --check`, lint, test (counts of tests and examples), `test --native` (no
  disagreement, nothing "not run natively"), `run` against the checked build's output,
  `build --release` (all obligations proved, 42 resp. 77; empty ledger; stage S0;
  reproducible; no "validated"/"verified" wording), the lock records a script digest for
  exactly the four scripted goals and `portfolio/…` for every other one, `verify` accepted,
  then `build --release --locked` (identical executable, Core and goal list) and `verify`
  accepted again.
- `dropping_the_min_by_minus_one_guard_leaves_div_zero_open`: copy, mutate `quot`, release
  refused (`K0301`), `divrem::quot#s4.div_zero.1` open, nothing open except it and
  `divrem::quot#s6.postcondition.1`, no `target/release`, no release directory, empty staging.
- `crediting_one_unit_too_many_leaves_the_postconditions_open`: copy, mutate the credit;
  `kamotsu test` fails with exactly the two contract violations above (no fault); release
  refused (`K0301`) with exactly the four open ids above; no release produced.

Runs of the Rust tests `divrem` and `ledger` (`KAMOTSU_JOBS=1`, plus
`--config 'profile.dev.package.sha2.opt-level=3'` for the optimised build). Now
`sh toolchain/package-tests/check.sh target/toolchain/makoto-seed example-divrem example-ledger`
checks the same:

| Run | Build | Evidence cache | Result |
| --- | --- | --- | --- |
| divrem | debug `sha2` | pre-filled from `examples/divrem` | 2 passed (57 min) |
| ledger | debug `sha2` | pre-filled | rejection test passed; stopped during the full-sequence test to rebuild per F5 |
| ledger | optimised `sha2` | pre-filled from `examples/ledger` and the scratch mutant | 2 passed (5 min) |
| divrem | optimised `sha2` | as left by the runs above | 2 passed (2 min 17 s) |
| both, `KAMOTSU_JOBS=2` | optimised `sha2` | **empty** (moved aside first; 232 objects produced afresh) | divrem 2 passed (94 s), ledger 2 passed (167 s); 4 min 22 s in all, host load had fallen to about 20 |

The cache is advisory (every status still comes from a fresh Saniwa replay); pre-filling it
only skipped evidence production, which the manual `prove` runs above had exercised cold.
