# Soundness regression fixtures — notes (X3)

The fixtures of the last table of `kotowari/06-bootstrap.md` §4 ("Soundness regression
fixtures"), one package per fixture in this directory. The `soundness-*` parts of
[the package checks](../../../../../toolchain/package-tests/check.sh) drive them end to end
through the assembled toolchain. The runs recorded below used `crates/kamotsu/tests/soundness.rs`,
one test per table row.

## Running

```sh
# a part, with the compiler of sh toolchain/bootstrap.sh --snapshot
sh toolchain/package-tests/check.sh target/toolchain/makoto-seed soundness-front soundness-ledger
```

The recorded runs used these commands.

```sh
# cheap groups (no kernel needed): seconds
RUSTC_WRAPPER= CARGO_TARGET_DIR=target/<you> cargo test -p kamotsu --test soundness --offline -- front_end:: ledger::
# one proving fixture at a time
RUSTC_WRAPPER= CARGO_TARGET_DIR=target/<you> KAMOTSU_JOBS=2 cargo test -p kamotsu --test soundness --offline -- --test-threads=1 open::row02
```

Every `kamotsu` invocation that touches the kernel first authenticates the 2.5 GB Lean
distribution (Saniwa's toolchain inventory digest), under a cross-process lock
(`formal/saniwa/.lake/saniwa-toolchain.lock`). In an unoptimized build the SHA-256 of that
inventory took about 3 minutes of CPU per invocation, and every other engineer's invocation
waited on the lock meanwhile. The root `Cargo.toml` now builds `sha2` optimised in the dev
profile (`[profile.dev.package.sha2] opt-level = 3`), which makes it about 10 seconds; no
`--config` override is needed. (The runs recorded below predate that and passed the same
setting as `--config 'profile.dev.package.sha2.opt-level=3'`.)

## Method

- Each test copies its fixture to a fresh directory under the cargo tmp dir (no lock is
  committed; the lock is regenerated), and runs the `kamotsu` binary with
  `--message-format json`.
- *Refused by the front end*: `kamotsu check` exits 1 with exactly one error, the stated code
  and message; `kamotsu build --release` stops at the same check.
- *Obligation open*: the front end accepts the source. `kamotsu check` exits 1 with `K0201`
  and the compiler summary `K0208`. `kamotsu prove` exits 1 with the stated ids and classes
  marked `open`, every other obligation marked `proved`, and `K0201` diagnostics for the open
  ids. The test also asserts the total count.
  `kamotsu build --release` exits 1 with `K0301` and the same `K0201` set, and
  `target/release` does not exist.
- *Definition refused*: `kamotsu check` exits 1 with `K0207` and `K0208`. The Lean profile
  rejects its generated definitions with `W0003`.
- *False, not merely unproved*: the test elaborates the generated `MakotoPkg.Defs` and
  `MakotoPkg.Goals` with the pinned Lean (the toolchain's own provisioned libraries, the three
  fixed frontend options), then proves `¬ G<n>` for each open goal and requires
  `#print axioms` to report nothing beyond `propext`, `Quot.sound`, `Classical.choice`. A
  kernel-checked refutation means no evidence for the goal can exist (any honest script or
  producer fails), unless the logic is inconsistent. The refutations are test-only text; they
  never enter verification. When the definitions are not admitted (rows 13–15) the goal's
  statement must not mention them, and it is refuted standalone over `Makoto.Prelude`.

## Findings

**No fixture is handled differently from the table.** Every row is refused at the stated point,
for the stated reason, or accepted with the stated property; no test is `#[ignore]`d. The
observations below are not soundness defects; two of them are about how the refusal is
*reported*.

1. **(saniwa / kamotsu, diagnostics) An admission failure did not say why — fixed.** For
   rows 13–15, `kamotsu prove` and `kamotsu build --release` exited 1 with only
   `W0003 generated MakotoPkg.Defs did not elaborate with a clean diagnostic log` (no notes):
   Lean's message was dropped, and the tests recovered the reason by elaborating the same
   generated text with the pinned Lean themselves. Now Saniwa's `W0003` carries the
   frontend's messages as notes (`MakotoPkg/Defs.lean:<line>:<column>: error:
   makoto_decreasing could not establish a raw source decrease` with the goal state), and
   Kamotsu adds a note naming the recursive spec function the termination procedure
   rejected (e.g. ``the definition of the recursive spec function `main::f` was rejected at
   admission: …``) and points the diagnostic at its source. The tests assert all of that
   from the tool's own output (`prove` and `build --release` report the same). Also, after an admission failure nothing is attempted, so
   `prove` emits no per-obligation records: the `termination` goal of the non-descending
   call is "open" only in the sense that no base exists to check evidence against. The tests
   therefore show the goal exists (one per syntactic self-call), is stated without reference
   to the definition, and is false (kernel-checked refutation).
   Reproduce: `kamotsu prove` in `self_call_in_unused_let/`.
2. **(makoto-front, catalogue naming only) Component labels of two codes are crossed with the
   table.** The table says a write through a shared reference is refused by *Shimenawa* and a
   `Percentage` place lent as `&mut u8` by the *type checker*. The front end refuses both, in
   the same pass (`src/exec.rs`), but catalogues the first as `E0511` in its typing range and
   the second as `E0654` in its Shimenawa range (`src/codes.rs`). The reasons in the messages
   are the right ones. Not a soundness issue; noted in case the catalogue is meant to follow
   the table.
3. **(row 8, by construction) An out-of-range outcome cannot be written for a machine-word
   result.** `example small(1) != 300;` with `small(..) -> u8` is refused by the type checker
   (`E0501`, literal out of range) before any goal exists — earlier than the table's point
   (the `example` well-formedness goal), and in the safe direction. The fixture therefore uses
   a refined result type (`Small = u8 where self <= 10`), which does reach the example's
   well-formedness goal; there the outcome `50` also passes through a `Coerce`, whose
   `refinement` goal (ch. 04 §2.10, subsidiary goals of the outcome) is open too. Both are
   asserted; the machine-word form is asserted as a front-end refusal
   (`negative_example_word_out_of_range`).
4. **(infrastructure) Toolchain location serializes all engineers.** Saniwa takes
   `formal/saniwa/.lake/saniwa-toolchain.lock` (flock) while it hashes the installed Lean
   distribution (2.5 GB). An unoptimized `kamotsu` spends ~3 minutes of CPU on that per
   invocation (`saniwa::toolchain::inventory` → soft SHA-256), and every concurrent invocation
   on the host waits for it. See *Running* for the profile override used here.

## Results, row by row

Commands per test as in *Method*. "Portfolio" = closed by the baseline portfolio
`ukehi_auto/1`; no proof script was written for any fixture. "Refuted" = a kernel-checked
proof of `¬ G` (see *Method*). Rows in table order; test names in `soundness.rs`.

| # | Fixture (dir) | Required | Actual (asserted) | Test |
| --- | --- | --- | --- | --- |
| 1 | `lie_justifies_unreachable` | `postcondition` at the generated `Return` | front end accepts, check 1; prove 1: 2 obligations, `main::use_lie#s1.unreachable.1` portfolio, `main::lie#s0.postcondition.1` open (goal `False`, at site 0 = the generated `Return { value: None }`), refuted; release 1 (`K0301`) | `open::row01_…` |
| 2 | `loop_head_resets_measure` | `termination` (pre-head measure) | front end accepts, check 1; prove 1: 4 obligations, 3 portfolio (`invariant_entry`, `invariant_preserved`, `overflow`), `main::spin#s1.termination.1` open, refuted at pre-head `i = 1`; release 1 | `open::row02_…` |
| 3 | `loan_mutated_in_argument`, `two_exclusive_loans`, `write_through_shared_reference`, `shared_reference_lent_mutably` | Shimenawa | check 1: `E0652`, `E0652`, `E0511` ("cannot assign through the shared reference parameter"), `E0653` ("can only be lent shared"); release 1 | `front_end::row03_…` |
| 4 | `refined_place_lent_as_base`, `whole_slice_assignment` | type checker | check 1: `E0654` ("a place of type `Percentage` is lent where the referent type is `u8`"), `E0511` ("a slice referent cannot be assigned as a whole"); release 1 | `front_end::row04_…` |
| 5 | `refined_component_construction` | `refinement` at the construction | front end accepts, check 1; prove 1: 7 obligations, 4 portfolio (the three asserts using the `wf`, one `spec_wf`), `in_struct`/`in_array`/`in_option#s0.refinement.1` open (site 0, the `let`), each refuted at `x = 101`; release 1 | `open::row05_…` |
| 6 | `lemma_equal_measure_in_assert_by` | `termination` | front end accepts, check 1; prove 1: 3 obligations, `assert` and `lemma` (`ensures false`) portfolio — from the induction hypothesis — `main::absurd#s1.termination.1` open (`0 ≤ n ∧ n < n`), refuted; release 1 | `open::row06_…` |
| 7 | `nat_binder_witnesses` | `assert` open (typed binders) | front end accepts, check 1; prove 1: 2 obligations, both `assert` open, binder `wf` `0 ≤ n` in the goal, both refuted; release 1 | `open::row07_…` |
| 8 | `negative_example_shape` (+ `negative_example_word_out_of_range`) | `example` well-formedness goal | front end accepts, check 1; prove 1: 14 obligations, 11 portfolio (incl. both negated postconditions `@example2/4#d.example.2`), open `@example2#d.example.1` (final length ≠ entry length), `@example4#d.example.1` and `@example4#d.refinement.1` (`50 ≤ 10`), all refuted; release 1. Machine-word form: check 1, `E0501` (finding 3) | `open::row08_…` |
| 9 | `assume_in_uncalled_helper` | assumption ledger | check 1: `K0203` and `K0208`; audit 1 (ledger: 1 `assume`); release 1: `K0203` + `K0302`, before any Saniwa/producer step; (prove 0: no obligations, `K0203` warning) | `ledger::row09_…` |
| 10 | `proof_term_of_goal_type` | Saniwa | release 0 (1 obligation, portfolio). Evidence for `main::main#s0.assert.1` with proof term `MakotoPkg.Goals.G1` (type `Prop`) or `True` (type `Prop`), envelope intact: `saniwa::check` → rejected `W0007`; the genuine evidence → accepted. Substituted into the release: verify 1, refused at step 5, `K0402` carrying `W0007`; the untouched release verifies 0 | `evidence::row10_…` |
| 11 | `int_literal_subtraction` | `assert` open (literals ascribed) | front end accepts, check 1; prove 1: goal text `((0 : Int) - (1 : Int)) = (0 : Int)` open, refuted; release 1 | `open::row11_…` |
| 12 | `seq_nat_push_negative` | `refinement` at the `push` coercion and at the result obligation | front end accepts, check 1; prove 1: 7 obligations, 5 portfolio (incl. the lemma call's precondition and the false `assert bad([])[0] >= 0`, licensed by the open result `wf`), open `main::bad#d.refinement.1` (`0 ≤ -1`) and `#d.refinement.2` (`Seq<nat>` `wf` of `s.push(-1)`), both refuted; release 1 | `open::row12_…` |
| 13 | `raw_measure_increase` | definition rejected (raw decrease) | front end accepts, check 1; 1 goal `main::climb#d.termination.1`, refuted at `x = -2, y = 1`; prove 1 and release 1 with one `W0003` each (Defs not admitted), the same notes: Lean's only message `MakotoPkg/Defs.lean:…: error: makoto_decreasing could not establish a raw source decrease`, Kamotsu's note naming `main::climb`, located at `src/main.mkt:8` | `admission::row13_…` |
| 14 | `self_call_in_unused_let` | `termination` for `f(n)`, one per self-call; definition rejected | front end accepts, check 1; goals `main::f#d.termination.1` (`f(n)`, stated without `MakotoPkg.`, refuted at `n = 1`) and `.2` (`f(n - 1)`); Defs keep `let b0_unused : Int := MakotoPkg.m_main.sf_f x0_n;`; prove 1 / release 1 with `W0003`; Lean (in the tool's notes): `makoto_decreasing could not establish a raw source decrease`, the only message; the note names `main::f`, located at `src/main.mkt:6` | `admission::row14_…` |
| 15 | `self_call_in_wildcard_scrutinee` | same, independently of rendering | as row 14 (located at `src/main.mkt:5`); Defs bind `let m0 : Int := MakotoPkg.m_main.sf_f x0_n;` | `admission::row15_…` |
| 16 | `range_hypothesis_in_quantifier` | accepted; range hypothesis in goal and definition | check 0; prove 0: 1 obligation `main::any#d.termination.1`, portfolio, hypothesis `((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)`; Defs bind the endpoints (`let m0 …`) and guard the body (`if c…`); release 0; verify 0 (accepted) | `accepted::row16_…` |
| 17 | `unused_refined_empty_constant` | front end, compile time | check 1: `E0472`; release 1 | `front_end::row17_…` |
| 18 | `loop_head_always_returns` (+ control `loop_head_always_returns_empty`) | front end: body unreachable | check 1: `E0735` on the body (lines 12–14); release 1. Control: check 0, Core `While` with empty `body`, `cond = Const(Bool(false))`, head kept; obligations of `first`: `invariant_entry`, `postcondition` only (no `invariant_preserved`/`termination`). (Proved separately: both portfolio, prove 0.) | `front_end::row18_…` |
| 19 | `spec_id_result_refinement` | accepted, exactly one result `refinement` | check 0; prove 0: exactly `main::id#d.refinement.1` (declaration), portfolio; release 0; verify 0 | `accepted::row19_…` |
| 20 | `empty_main_no_capabilities` | accepted | check 0 (manifest `[capabilities]` empty); prove 0: no obligations; release 0 (Ofuda with 0 obligations); verify 0; audit 0 with `granted`, `used`, `reachable` all `[]` while the program contains the intrinsics (each `uses io`) | `accepted::row20_…` |
| 21 | `join_excludes_returning_arm` | accepted | check 0; prove 0: exactly `main::early#s2.assert.1`, portfolio; release 0; verify 0 | `accepted::row21_…` |
| 22 | `requires_own_definedness` | `spec_wf` open | front end accepts, check 1; prove 1: `main::f#d.spec_wf.1` open, its only hypothesis the parameter range, refuted at `x = 0`; release 1 | `open::row22_…` |
| 23 | `strict_comparison_chain` | `spec_wf` open | front end accepts, check 1; prove 1: `main::f#d.spec_wf.1` (`0 ≠ 0`) open, refuted; release 1 | `open::row23_…` |
| 24 | `byte_match_fallback` | accepted, raw-carrier fallback | check 0; prove 0: no obligations, the replay base (Defs elaborated under `maxRecDepth := 4096`) built; Defs test all 256 arms `x0_x = (n : Int)` in order and end in `else (0 : Int)` after the last; release 0; verify 0 | `accepted::row24_…` |

## Runs recorded (2026-12-01, this host, `target/X3`, `KAMOTSU_JOBS=2`, sha2 override)

These timings predate proof enforcement in `kamotsu check`.

All 24 tests pass; none is ignored. They were run in pieces, `--test-threads=1`, while two
other engineers were proving on the host (load average 300–580):

| Group | Tests | Wall time |
| --- | --- | --- |
| `front_end::`, `ledger::` | 5 | ~1 s (no kernel) |
| `open::row11` | 1 | 229 s |
| `open::row01 row02 row05 row06 row07 row22 row23` | 7 | 2477 s |
| `open::row08 row12` | 2 | 809 s |
| `admission::` | 3 | 729 s |
| `accepted::`, `evidence::` | 6 | 2720 s |

No proof script was written; no `.spec.mkt` file exists in or was changed for any fixture
(the fixtures are single-module packages written for this suite). Every obligation that is
proved is proved by the portfolio; every obligation that is open is refuted.

The cheap groups and `open::row11` were also run without the sha2 override (plain debug
build, the final source state): 6 passed in 1107 s, of which `open::row11` took about 18
minutes (229 s with the override).

## Not covered / caveats

- The refutations use Lean's `decide`/`omega`/`simp` in test-only text; they are evidence that
  the goals are false, checked by the same pinned kernel, never inputs to verification.
- The control of row 18 (`loop_head_always_returns_empty`) is checked at Core and goal-list
  level in the test (no kernel); proving it (2 obligations, both portfolio, prove 0) was done
  once by hand, not in the test.
- `kamotsu prove` on `assume_in_uncalled_helper` reports the ledger as a warning and exits 0
  because there are no proof obligations. The test checks that both `kamotsu check` and
  `kamotsu build --release` refuse the assumption ledger.
