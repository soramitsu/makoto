# X1 — acceptance packages `search`, `fill`, `mask`, `codec`: notes

Work package X1 (ch. 06 §4 rows 1, 4, 6, 3). Owned paths: `examples/{search,fill,mask,codec}/**`,
`crates/kamotsu/tests/{search,fill,mask,codec}.rs`, this file.

Toolchain binaries: at the time a debug build of the Rust packages `kamotsu` and `makotoc`
in `target/X1`, now `sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto`;
every command below ran from the package directory with `KAMOTSU_JOBS=2` (`1` for single-item
exploration), on a host whose load average was 100–550 throughout, so wall times are long.

At 20:28, on the lead's advice, the tools were rebuilt with the hash crate optimised (no source
change): `--config 'profile.dev.package.sha2.opt-level=3'`,
and the later Rust tests (fill, mask) pass the same `--config`. Everything before that —
all four manual pipelines and the search and codec tests — ran with the plain debug build.
The build digest does not depend on the profile: with the rebuilt tools,
`kamotsu build --release --locked` in `examples/mask` matched the committed lock (toolchain
section included) and produced the same Ofuda and executable, in 8 s instead of ~10 min.

## Bring-up

Each package is the front end's fixture (`crates/makoto-front/tests/packages/<p>`) copied
unchanged, plus the full `[verification]` table of `examples/transfer` in `Kamotsu.toml`. No
`Kotowari.toml`: the built-in strict policy is what `verify` applies.

## search (row 1)

- `check`, `fmt --check`, `lint` (0 lints), `test` (3 tests, 5 examples), `test --native`
  (8 agree, 0 not run natively): exit 0.
- `run` = checked build = release executable: `3 / none / 0 / 5 / none / found at 4`, exit 0.
- `build --release`: exit 0; 53 obligations, 53 closed by `ukehi_auto`, 0 scripts (14 min).
- `verify target/release/search.ofuda target/release/search` (built-in strict policy): exit 0,
  accepted (17 min).
- `build --release --locked`: exit 0, lock matched before proving, lock file unchanged; same
  Ofuda (sha256:a33a02be…) and executable (sha256:dcc08295…) as the first release.
  `verify` again: exit 0, accepted.
- Rejection fixture (`crates/kamotsu/tests/search.rs`, `lo = mid + 1` → `lo = mid` in a copy
  with the committed lock): `check` exit 0 (the mutant is a well-typed program; 52
  obligations, the `mid + 1` overflow goal is gone); `build --release` exit 1, `K0301`, and
  exactly one `K0201`: `search::binary_search#s2.termination.1`. The rewritten lock records no
  proof for it and a goal digest different from the committed one; no `target/release`.
  Checked at the time with the Rust test `a_search_that_keeps_lo_at_mid…`: ok (24 min).
- The Rust test `search_check_test_build_release_and_verify` (the whole sequence
  in a copy: check … verify, `--locked` release with byte-identical executable, Core and goal
  list, verify again, committed lock equal to the regenerated one): ok (37 min). The two
  tests were run separately (`--test-threads=1` and a name filter) to keep the load down.
  Now both are in `sh toolchain/package-tests/check.sh target/toolchain/makoto-seed example-search`.

## fill (row 4)

- `check`, `fmt --check`, `lint` (0 lints), `test` (2 tests, 4 examples), `test --native`
  (6 agree, 0 not run natively): exit 0. `run` = checked build:
  `0 7 7 7 / 0 7 7 7 / 3 3 7 7` (a range ending at `len`, an empty range, a prefix), exit 0.
- `build --release`: exit 0; 54 obligations, 54 closed by `ukehi_auto`, 0 scripts (26 min).
- `verify target/release/fill.ofuda target/release/fill`: exit 0, accepted (Ofuda
  sha256:54b26298…, artifact sha256:bc347b60…). `build --release --locked`: exit 0, lock
  unchanged, same Ofuda and executable. `verify` again: exit 0, accepted.
- Rejection fixture (`crates/kamotsu/tests/fill.rs`, `while i < hi` → `while i <= hi`: the
  loop also writes `a[hi]`): `check` exit 0; `build --release` exit 1, `K0301`, exactly two
  `K0201`: `buffer::fill#s3.bounds.1` (the write at `i == hi == a.len()`) and
  `buffer::fill#s1.invariant_preserved.1`. The second is inherent, not noise: after the extra
  iteration `i == hi + 1`, so the invariant `lo <= i <= hi` is false; and any "one element
  more" mutation must also break something functional, since writing `a[hi]` when
  `hi < len` violates the frame. Nothing else is open (termination, the other invariants
  and both postconditions are still proved; the postconditions hold vacuously because the
  loop can no longer exit normally with the invariant). The test asserts exactly these two
  ids, that the bounds one is reported with class `bounds`, the regenerated lock, and no
  release.

## mask (row 6)

- `check`, `fmt --check`, `lint` (0 lints), `test` (1 test, 2 examples), `test --native`
  (3 agree, 0 not run natively): exit 0. `run` = checked build: `61455 / 61680`, exit 0.
- `build --release`: exit 0; 11 obligations, 11 closed by `ukehi_auto`, 0 scripts (13 min).
  The involution lemma `mask::toggle_twice#d.lemma.1` and its `assert … by bits` step are
  accepted with axioms `Classical.choice, Quot.sound, propext` only: no native-evaluation
  axiom anywhere in the release.
- `verify`: exit 0, accepted (Ofuda sha256:c9a10ffc…, artifact sha256:e8f9c0f9…).
  `build --release --locked`: exit 0, lock unchanged, same Ofuda and executable. `verify`
  again: exit 0, accepted.
- Rejection fixture (`crates/kamotsu/tests/mask.rs`, `x ^ m` → `x | m`): `check` exit 0;
  `build --release` exit 1, `K0301`, exactly one `K0201`: `mask::toggle#s1.postcondition.1`;
  regenerated lock, no release. (The test `toggle_twice_restores` still proves: it relies on
  `toggle`'s contract, which is unchanged.)

## codec (row 3)

- `check`, `fmt --check`, `lint` (0 lints), `test` (2 tests, 6 examples), `test --native`
  (8 agree, 0 not run natively): exit 0. `run` = checked build: `48879 / 52 18`, exit 0.
- Re-measured the portfolio (`prove --item codec::encode_decode`, no scripts): the lemma
  `codec::encode_decode#d.lemma.1` is still open (W0006). Its residue, reproduced in a scratch
  wrapper: `ukehi_auto` simplifies the hypothesis `(lo + 256*hi) % 256 = lo` to
  `lo % 256 = lo` but leaves the claim
  `push (push [] (lo % 256)) ((lo + 256*hi) / 256) = [lo, hi]` without splitting the list
  equation into its two cells. `codec::decode#s8.postcondition.1` is likewise still open:
  the decoder's value is `bor 16 false lo (hi * 256)` and the library lemma
  `Makoto.Word.bor_u16_bytes` is stated for `bor 16 false (hi * 256) lo`; the portfolio does
  not commute. Both are portfolio limits, not defects (the claims are true and close with
  library lemmas).
- Scripts written (A2 §7), `proofs/codec/encode_decode.proof` and `proofs/codec/decode.proof`:
  - lemma: `intro`, unfold both models, `rw [h2, h3]` (the two assertions of the lemma body),
    `rfl`. Kernel audit: no axioms.
  - decoder: `subst` the two index equations, `Makoto.Word.bor_comm` then
    `Makoto.Word.bor_u16_bytes` to get `t7 = t5 * 256 + t2`, unfold `decode_spec`, `omega`.
    Axioms: `propext`, `Quot.sound`.
- `build --release`: exit 0; 52 obligations: 50 closed by `ukehi_auto`, 2 by the scripts
  (the lock records their script digests) (24 min).
- `verify target/release/codec.ofuda target/release/codec`: exit 0, accepted (Ofuda
  sha256:2d5283fd…, artifact sha256:ee77585e…). `build --release --locked`: exit 0, lock
  unchanged, same Ofuda and executable. `verify` again: exit 0, accepted.
- Specification: unchanged. The acceptance row writes the models as `encode_spec(x)` /
  `decode_spec(b)`; the fixture states `decode_spec(lo, hi)` over the two bytes and
  `encode` element-wise (`result[k] == encode_spec(x as int)[k]`), because `[u8; 2]` viewed as
  `Seq<u8>` cannot be compared with or passed as `Seq<int>` (ch. 02 §2.1). The two lemmas
  state `decode_spec(encode_spec(x)[0], encode_spec(x)[1]) == x` for `0 <= x < 65536` and
  `encode_spec(decode_spec(lo, hi)) == [lo, hi]` for bytes `lo`, `hi` — the table's round
  trips — and `wire::round_trip` (separate module) gets `result == x` from the first.
- Rejection fixture (`crates/kamotsu/tests/codec.rs`, decoder only:
  `(b[0] as u16) | ((b[1] as u16) << 8)` → `(b[1] as u16) | ((b[0] as u16) << 8)`, in a copy
  with the committed lock and scripts): `check` exit 0; `build --release` exit 1, `K0301`,
  exactly one `K0201`: `codec::decode#s8.postcondition.1`. The committed script for it is
  reported stale (`K0204`), retried against the regenerated goal and not accepted (the
  regenerated claim is false, so its final `omega` cannot close it); the release does not
  rewrite the script; the
  rewritten lock records no proof for the obligation and a new goal digest; no
  `target/release`.
- Checked at the time with the Rust tests of `codec`: 2 passed (main sequence and rejection
  fixture), 28 min. Now with
  `sh toolchain/package-tests/check.sh target/toolchain/makoto-seed example-codec`.

## Toolchain findings

1. **kamotsu, `test --native --message-format json`: native results are not reported as the
   documented records.** `crates/kamotsu/NOTES.md` (Messages) documents `test` and `example`
   records with `name`, `mode` (`interpreter`/`native`) and `passed`. Actual
   (`src/native/harness.rs`, `compare_all`): a native *test* gets
   `{"kind":"test","mode":"native","name":…}` with no `passed` field — emitted after the
   judgement whether it agreed or not — and a native *example* gets no record at all, only
   the human status line. Input: any package, e.g. `examples/search`
   (`kamotsu --message-format json test --native`). Expected: 3 native `test` and 5 native
   `example` records with `passed: true`; actual: 3 `test` records without `passed`, 0
   `example` records. Not a soundness issue (disagreement still raises `K0505` and exit 1);
   it affects tools reading the JSON. My tests therefore check the `Native` summary status
   line (`N agree with the interpreter, 0 disagree, 0 not run natively`).

No toolchain defect blocks any of the four packages; nothing in the toolchain rejected a
correct program or accepted an incorrect one.

## Other observations (not defects)

- **Portfolio limits on codec** (above): no list-equation splitting through `Seq.push` on
  `[]` when the cells are rewritten by hypotheses; no commutation of `bor` to match
  `bor_u16_bytes`. Scripts close both with library lemmas.
- **Cost of kernel identity.** Every kernel-touching command hashed the 2.5 GB Lean
  distribution with an unoptimised `sha2` (and holds `formal/saniwa/.lake/saniwa-toolchain.lock`
  meanwhile); this dominated wall time (5–15 min per command under this load) until the
  rebuild noted at the top.
- **Producer wall-clock limit.** This run used a toolchain that stopped a producer step after 120 s
  and reported `W0006` (`no_evidence`), the same code as a failed tactic. Under a load of 300–550
  this could turn a slow but provable goal into a spurious open obligation. I saw no sign of
  it: the only `W0006` outcomes were the two codec goals before their scripts, whose
  portfolio failure reproduces in the scratch wrapper, and the mutants' genuinely false goals.
  Current Saniwa reports a timeout as inconclusive (`W0012`). The host may set
  `SANIWA_PRODUCER_SECONDS` as described in the verification specification.
- **`prove --item` without a lock** wrote a `Kamotsu.lock` holding only that item's 5 entries
  (of 52). Harmless (the next release rewrites it; `--locked` would refuse it), but a partial
  lock on disk is easy to mistake for a complete one. I deleted it before the codec release.
- **`explain`, cosmetic** (already known from WP K): consecutive facts carry the same origin
  text (`h2`/`h3`/`h4: s0: bounds check` for the index equation, its range and its bound).

## End-to-end tests

`crates/kamotsu/tests/{search,fill,mask,codec}.rs`, each after `tests/transfer.rs`: in a copy
of the package (manifest, lock, `src/`, `proofs/`): `check`, `fmt --check`, `lint`, `test`
(exact test and example counts), `test --native` (all agree, none skipped), `run` vs. the
checked build (exact output and exit status), `build --release` (Ofuda decodes strictly,
exact obligation count, all proved, empty ledger, stage S0, reproducible, only
`propext`/`Quot.sound`/`Classical.choice` as axioms, wording), the committed lock equal to the
regenerated one, `verify` accepted, `build --release --locked` (byte-identical executable,
Core and goal list), `verify` accepted again; and the rejection fixture as a separate test.
`KAMOTSU_JOBS` is passed through when set.

Final run, after the rebuild, with the Rust tests `search`, `fill`, `mask` and `codec`
(`KAMOTSU_JOBS=2`; now
`sh toolchain/package-tests/check.sh target/toolchain/makoto-seed example-search example-fill example-mask example-codec`)
→ 8 passed, 0 failed, no warnings (codec 59 s, fill 42 s, mask 27 s, search 52 s, with the
shared evidence cache warm; production may be skipped from the cache, replay never is).
Earlier cold-cache runs: search 24 + 37 min and codec 28 min (plain debug build, heavy
load), fill 2 min and mask 1 min (rebuilt tools).

## Summary

| Package | Obligations | `ukehi_auto` | Scripts | Release / verify / `--locked` / verify | Rejection fixture → open |
| --- | ---: | ---: | ---: | --- | --- |
| search | 53 | 53 | 0 | 0 / 0 accepted / 0 / 0 accepted | `search::binary_search#s2.termination.1` |
| fill | 54 | 54 | 0 | 0 / 0 accepted / 0 / 0 accepted | `buffer::fill#s3.bounds.1` (+ `buffer::fill#s1.invariant_preserved.1`) |
| mask | 11 | 11 | 0 | 0 / 0 accepted / 0 / 0 accepted | `mask::toggle#s1.postcondition.1` |
| codec | 52 | 50 | 2 | 0 / 0 accepted / 0 / 0 accepted | `codec::decode#s8.postcondition.1` |

Accepted means accepted by `kamotsu verify` under the built-in strict policy at stage S0.
No `.spec.mkt`, `.proof.mkt` or `.mkt` file was changed from the front end's fixtures.
