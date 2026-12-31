# std: what waits on which lane

Drafting-phase status of `std` (lane L12). Feature tags and lanes are those of the plan
(`_handoff/makoto-lang-plan.md` §1–§3). Nothing in `std` is type-checked or proved by a 0.2
toolchain yet, because none exists; what the 0.1 toolchain and the L1 parser accept today
is listed under "Checked today".

## Checked today

| what | tool | result |
| --- | --- | --- |
| `utf8`, `sip`, `digits` (0.1-syntax kernels) | baseline `kamotsu … check` (0.1, makoto-linear/3) | front end passes; `sip` fully proved; 18 obligations open: `digits` 6, `utf8` 12 (below) |
| all of `std/*.mkt` | L1's WIP `makotoc check` (f72d94e), 0.1 manifest | parses apart from the L1 requests below; every other refusal is 0.1 profile gating |
| `std/check/src/main.mkt` | the same | parses apart from three-segment `use std::m::Item` (E0224, owner decision) |

Open kernel obligations (native prover, makoto-linear/3):

- `digits::dec_digits` result well-formed at `Seq<u8>`: "unsupported sequence operation".
- `digits::write_u64` loop invariants 3, 4, 5 and postcondition 3: "native proof limit:
  number of branches".
- `utf8::decode` postcondition (3 return points) and `utf8::encode` postcondition 4
  (4 return points): branch limit.
- `utf8::utf8_concat`, `utf8::utf8_scalar`, `utf8::width_fits`, `utf8::span_step` (and its
  `spec_wf`): lemma statements with empty proofs, or a nested quantifier the native
  prover omits.

Proof work for these is L12's (write the lemma proofs, split the branchy functions) unless
L8/L16 raise the native branch limit first.

## Per module

| module | waits on (feature tag: lane) |
| --- | --- |
| `intrinsics.spec.mkt` (trusted, plan §4.2: two reviewers) | heap/sync record instantiation and `ClauseOrigin::Intrinsic`, U0007: L4; host shape check H1–H6, U0008: L6; `writes` / `written` / bodiless `spec fn` syntax: L1; Lean side: L7; `print_str` record shape and `DigestKind` contract: L0 |
| `prelude` | F1a payload enums, `Result`, `match`, methods: L2; F2a generics: L3; F2b closures (`map`, `and_then`, `map_err`): L3 |
| `cmp` | F2a traits, trait spec functions and lemmas, explicit law calls: L3 |
| `clone`, `default`, `convert` | F2a: L3; reflexive `impl<T> From<T> for T` (E0414 exemption): L3; `Vec`/`Box` impls F3a: L4 |
| `mem` | F3a `mem_replace` / `mem_swap`: L4; F2a: L3 |
| `boxed`, `shared` | F3a `Box` / `Shared`, drops: L4; F2a: L3 |
| `vec` | F3a `Vec`, capacity view: L4; F2a: L3; F1a: L2; lemma proofs need sequence update/subrange rules: L8 |
| `utf8`, `sip`, `digits` | nothing for checking (0.1 syntax); open obligations above |
| `string` | F2c struct invariants: L3; F3a: L4; F1d `str` / literals: L2 |
| `hash` | F2a: L3; F1c `u128` / `i128`: L2, L10a; F4a `rand` for `random_key`: L4, L6, L10b |
| `fmt` | F3a, F2c (via `String`): L4, L3; F1c: L2, L10a; F1d `&str`: L2 |
| `slice` | F2a: L3; F1b subslice loans for callers: L2; permutation/count lemmas: L8 |
| `collections` | F3b (this lane, on top of): F2a, F2c: L3; F3a: L4; F1a tuples, `match`: L2; F1b element loans: L2; map read-over-write and size rules, two-binder quantifiers in invariants (A3 §5): L8 |
| `io` | F1a payload enums: L2 |
| `task` | F5a tasks and parking: L4 (front end, `spawn` lowering to `Spawn`), L5, L6, L9, L10a, L10b; F2b closures: L3 |
| `sync` | F5b `Mutex` / `Atomic`: L4 (`with_lock` lowering to `WithLock`), L5, L6, L9, L10a, L10b |
| `time` | F4a `time`: L4, L6, L10b; F1a: L2 |
| `env` | F4a `env`: L4, L6, L10b; F3a: L4; F1a, F1b: L2 |
| `fs` | F4a `fs`: L4, L6, L10b; `#[linear]` attribute: L1, E0665: L4; F1a: L2 |
| `net` | F4b TCP, F4c TLS: L4, L6, L10b; F4d Linux runtime: L10b; `#[linear]`: L1, L4 |
| `check/` | everything above; std embedding in kamotsu and toolchain identity: L11 |

## Requests

- **L1 (syntax).** (1) A built-in type keyword as the first path segment, in examples and
  in expressions: `example u64::cmp(…)`, `example Option::map(…)`, `u8::default()`; std has
  164 such examples (cmp, clone, default, convert, hash, prelude). (2) The window clause
  `writes out[a .. b]` and the term `written(out)` (03 §6.2 and 04 §9.12 name them; 18 host
  declarations use them). (3) Bodiless `spec fn` for the eight H4 functions, in
  `std::intrinsics` only. (4) `#[linear]` (01 §8.3; refused today with E0117). (5) Type
  arguments in example callees and spec paths (`VecDeque::<u8>::new()`, `Map::<K, V>::empty()`),
  or a rule for instantiating an example whose arguments do not fix the type.
- **L0.** `print_str` record shape; `DigestKind` has no `intrinsic_contract`.
- **L3.** Reflexive `From`; `Copy` as a built-in bound; whether an impl lemma restates or
  inherits the trait lemma's clauses (std restates nothing; L13 restates); inherent impls of
  built-in types (`Option`, `Vec`, `Box`, `Shared`, `Mutex`, `Atomic`) inside std;
  `&String` / `&Vec<u8>` where `&str` / `&[u8]` is expected.
- **L4.** `task::spawn(f)` and `m.with_lock(|v| …)` are front-end forms (std declares
  their contracts, gives no body); `VecDeque::len` needs a fact that the lengths of two
  owned vectors sum below 2^64 (marked REVIEW in collections.mkt).
- **L8 / L16.** Native branch limit and nested-quantifier omissions above; map and list
  rules for the collections lemmas.
- **L11.** Embed `std/` and fold its digest and `std::intrinsics`' digest into the
  toolchain identity (05 §11.4, §11.5); L12 supplies the source list.

## Spec questions

1. 02 §10.1 does not place impl items; std follows the L1 parser (impls whole in `m.mkt`).
2. How an example writes a value of a type with a view and an invariant: std writes the
   view (`[1u8, 2u8]` for a `VecDeque<u8>`, `Map::empty().insert(…)` for a `HashMap`).
3. `String` / `&str` example values are written as byte strings of their views, because
   string literals as values are refused (E0216), as in L13's `amount` and `kvstore`.
4. Functions whose contract admits every outcome (`sync`, `task::yield_now` / `unpark` /
   `cancel` / `current` / `id`, `time::unix_seconds` / `unix_ms`) cannot have a negative
   example (05 §11.2); `sync` has no positive one either (no specification value). std
   covers them with tests in `check/`.
   Measured gaps (script over `std/*.mkt`, 338 public functions counted per impl, the 86
   intrinsic declarations excluded because their std wrappers carry the examples): no
   examples for `sync` (7: no specification value), `task::spawn` / `join` / `detach` /
   `cancel` / `current` / `id`; positive only for `task::unpark`, `task::yield_now`,
   `time::unix_ms`, `time::unix_seconds`, `mem::drop` (unit or unconstrained results).
   Also missing, for notation reasons: `Option::map` / `and_then`, `Result::map` /
   `map_err` / `and_then` (how an example writes a function value), `Vec::capacity` /
   `try_reserve` / `push_within_capacity` (how an example writes a capacity). The closure
   methods are exercised in `check/`.
5. `AllocError` is `pub struct AllocError {}` (written `AllocError {}`): the grammar has no
   unit structs, though L13 fixtures write bare `AllocError`.
6. Three-segment `use std::collections::HashMap` (E0224): std naming is an owner decision
   (L1 contract §5 point 2), shared with L13.
7. `os_send` returns at least 1 on success per 01 §8.11, but the 04 §9.12 table says
   `0 ≤ cr ≤ n`; the trusted file follows the table, and `send_all` turns 0 into `-EIO`.

## Owner decisions taken in the draft (to confirm)

- Helper modules beyond plan §1.9: `io` (the shared `IoError`), `sip` (SipHash-1-3
  kernel), `digits` (decimal kernel). The kernels are in 0.1 syntax so they can be checked
  now.
- `HashMap::new()` uses the public `hash::FIXED_KEY` (no effect, no allocation, so it
  matches L13's `HashMap::new()`); `HashMap::with_key(hash::random_key()?)` resists hash
  flooding. Internet-facing services (LL4/LL5) should use `with_key`.
- `VecDeque` is two stacks (amortised O(1), O(n) worst case on alternating ends);
  `BTreeMap` is a sorted vector (plan §1.9); `HashMap` chains in `Vec<Vec<(K, V)>>` and
  grows without moving anything until every new bucket is reserved.
- `Clone` is fallible: `try_clone(&self) -> Result<Self, AllocError>`.
- `env::snapshot` captures every argument; variables are captured by name with
  `Env::try_capture` (the host has no operation listing variables). A value longer than
  the caller's limit is refused with `-E2BIG`.
- `fs::File::write_all` and `net` `send_all` report a zero-byte transfer as `-EIO`.
  Error numbers std writes (2, 5, 7, 12) agree on Linux and macOS.
- No `Semaphore` in `sync`: plan §1.9 adds it only if LL5 needs it.
