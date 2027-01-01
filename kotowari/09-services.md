# 09 — Services profile 0.2

The second toolchain profile lets Makoto programs be network services: heap values,
generics, traits, `Result`, function values, tasks, locks and the operating-system boundary
of a server. The owner pulled these features ahead of S1 (D-164). Every 0.2 feature
therefore lands at assurance stage **S0**, with the larger trusted base of §3, until S1
formalises the 0.2 Core. The motivating workload is the Rust services of the Niue payment
gateway: about 129K non-test lines of actix-web, tokio, reqwest and serde code, using
Kasumi as the only state store. The rule of ch. 06 is kept: a feature whose verification
story is not sound is refused by the compiler, never accepted with weaker checking.

## 1. Language profile

| Area | Added in 0.2 (in addition to ch. 06 §1) |
| --- | --- |
| Types | `u128`, `i128`; tuples; enums with payloads; `Option<T>` of any executable type; `Result<T, E>`; `Box<T>`, `Vec<T>`, `String`, `str`, `Shared<T>`; `Mutex<T>`, `Atomic<T>`, `Task<T>`; plain and contracted function types; aggregate refinements and struct invariants; `#[linear]` structs; arrays and fields of any executable type |
| Statements | `for` over ranges and collections; `loop`; labelled `break` and `continue`; `let` with patterns and `let … else`; `if let`, `while let`; `match` with binding, tuple, struct, or- and range patterns; `?` |
| Expressions | tuple literals and fields; variant constructors; method calls; closures (`move` and call-scoped); string and byte-string literals as arguments; functional struct update |
| Functions | generics with trait and `Fn` bounds and `const N: usize`, monomorphised; methods and `impl` blocks; traits with spec functions, laws as lemmas, default methods, supertraits; `partial fn` |
| Ownership | path-disjoint loans of fields, elements, subslices, payloads and `Box` payloads with proved disjointness; static drops; linear values |
| Specification | `Vec`, `String` and collection views; `Map<K, V>`, `Set<T>`; trait laws; lock and atomic invariants as refinements; contracts on function types and closures |
| Effects | `alloc fs net time rand env thread`; the reclassified host table and the new `net` operations of ch. 01 §8.11; `print_bytes`, `eprint_bytes` |
| Concurrency | stackful tasks (`spawn`, `join`, `detach`, `cancel`, `park`, `unpark`); closure-scoped `Mutex`; sequentially consistent integer atomics |
| Library | `std` (prelude types, traits, `String`, collections, `fmt` builder, `utf8`, `task`, `sync`, `time`, `env`, `fs`, `net` wrappers), carried by the toolchain and verified with each program |
| Targets | host effects on `arm64-apple-macos`, `x86_64-unknown-linux-musl`, `aarch64-unknown-linux-musl` and the [Windows services subset](../docs/windows-services.md) on `x86_64-pc-windows-msvc` and `aarch64-pc-windows-msvc` |

Excluded, each refused with a `not supported in 0.2: <feature>` diagnostic that names the
feature (D-199): `dyn Trait`, `async`/`await`, returned or stored references, lifetimes,
raw pointers, `trusted fn`, `extern fn`, floating point, `char`, `isize`, macros (including
`format!` and derive macros beyond `Copy`, `Clone` and `Eq`), user `Drop` impls, associated
types and constants, blanket impls, specialisation, mutable statics, borrowing scoped tasks,
relaxed atomics, parameterised capabilities, generic or
effectful C exports, mutual recursion, nested modules, build scripts and independently
compiled libraries.

### 1.1 Front-end status for generics, traits and struct invariants

The compiler instantiates free functions, specification functions and lemmas on demand
from calls and examples.
It accepts unbounded type parameters, `Copy` and named trait bounds, and `const N: usize` array
lengths. Function and specification calls can supply explicit arguments with
`f::<T, N>(…)` or infer them from argument and result types. Lemma calls
infer them from the arguments. Each concrete instance has a canonical name and goes
through the ordinary contract, type, loan and effect checks. The compiler rejects
polymorphic recursion and chains deeper than 64 instances.

The compiler can specialize a generic record at one concrete argument list
per package. Every use and inherent implementation must agree on that list.
The [record tests](../toolchain/front/cases_tests.txt)
cover inconsistent arguments, nested layouts and depth through aliases.
Multiple layouts for the same generic record, generic methods and general
generic enum and trait implementations remain open.

A specification can use finite maps and sets and define a collection view
in an inherent implementation. The [standard table](../std/collections/src/collections.spec.mkt)
specializes `HashMap<String, Vec<u8>>` and projects both keys and values to
byte sequences. Native proofs cover [bounded literal operations](A3-native-linear.md#5-profile-makoto-linear4-02).
Native replay and the [independent Lean audit](../docs/native-proof-tasks.md#lookup-and-undo-in-the-linked-store)
cover the complete linked `kvstore` example, including symbolic lookup, insertion,
deletion and undo. The [allocation guarantee](01-language.md#errors-conditional-on-allocation-failure-02)
on `get` requires a failed reservation for any error. These proofs establish the emitted source obligations under
the [stage S0 assumptions](../docs/native-proof-soundness.md#store-result-lookup-and-path-rules).

Non-generic traits on named structs and enums support static dispatch, default
method bodies, supertraits, associated spec functions without preconditions and
laws with explicit proofs. An implementation inherits a method contract unless
it states its own. In that case Ukehi checks both directions of refinement
specified in ch. 04 §9.6. Restating a law also retains the original conclusion.
Any extra premises must be proved on entry. The linker checks ownership of the
trait or the implementing type. An integer implementation belongs in the
module that declares the trait. Generic traits and generic impls remain open.

`std::cmp` supplies `Ordering`, `Eq`, `Clone` and `Ord` with the four laws of
ch. 02 §11.3. The library implements them for `u64`. The `sorted` fixture
supplies its own lexicographic order for `Key`. Deriving `Eq` requires
structural equality. Deriving `Clone` expands to a checked implementation
that copies the value or reconstructs the record or enum from copyable
fields. Owners with non-copyable fields still need a handwritten implementation.

For a named-field struct with private fields, `invariant |s| …` lowers to a refinement
of a private Core struct. Constructors owe the predicate, constant initializers must
satisfy it, and field writes retain the refined root for Ukehi. Lending a component
with `&mut` requires an explicit postcondition giving its final value, such as
`ensures x == old(x) + 1`. The compiler recognises whole-value equations, Boolean
assertions and complete conditional branches. It rejects incomplete or circular
definitions with `E0667`. Ukehi still requires a proof of the enclosing invariant
at write-back (ch. 04 §9.4).

General aggregate refinement aliases, spec function calls and quantifiers in
predicates, and functional struct update remain open.
Run `sh toolchain/check-tools.sh target/toolchain/makoto-seed front` for the
front-end regressions. Proof and release qualification are separate gates under §4.

## 2. Deliverables

| Component | Deliverable |
| --- | --- |
| `makoto-core` | the additions of ch. 03 §6, with skip-if-default serialization and golden digests |
| `makoto-syntax` | the grammar of ch. 01 §8.1–§8.2, Misogi formatting for it, the 0.2 unsupported codes |
| `makoto-front` | generics and monomorphisation, traits and coherence, methods, payload enums and patterns, closures and defunctionalisation, path-disjoint loans, drop elaboration, linearity, the new effects, `partial`, lowering of every construct to 0.2 Core |
| `makoto-validate` | the rules of ch. 03 §6.3, intrinsic schemas, the printer |
| `ukehi` | rules version 2 (ch. 04 §9), the encoding of appendix A1 §11 |
| `formal/lean`, `saniwa` | prelude version 2 and profile `saniwa/0.2`, with portfolio lemmas for lists, constructors and maps |
| native profile | `makoto-linear/4` (appendix A3 §5), with its qualification |
| `makoto-interp` | the semantics of ch. 03 §6.4: tasks with a seeded scheduler, the allocation oracle, the world file |
| `makoto-cgen` | the layouts and lowering of ch. 05 §11.6; the host runtime with scheduler and context switch; recipes `/2` |
| `ofuda`, `kamotsu` | manifest, policy and Ofuda fields of ch. 05 §11; the commands of §11.3 |
| `std` | the toolchain library, including `std::intrinsics` with every intrinsic contract |
| frameworks | makoto-tokio, makoto-actix-web and makoto-serde-json at the acceptance level of §5 |

## 3. Trusted base at 0.2

The table of ch. 00 §4 applies with the S0 column grown as follows. Each item is named in
the certificate (ch. 05 §11.5) or in the toolchain identity.

| Component | 0.1 (S0) | 0.2 (S0) |
| --- | --- | --- |
| Front end | parse, resolve, type, ownership, lowering | also monomorphisation, trait resolution, closure conversion and defunctionalisation, drop elaboration, desugaring of `for`, `?`, methods and patterns |
| Core semantics | sequential, total | also tasks, cells, the allocation oracle and divergence (ch. 03 §6.4) |
| Ukehi | rules version 1 | rules version 2 |
| Intrinsic contracts | console output, `read_byte`, `os_wipe` | the `std::intrinsics` module: heap, host and synchronisation contracts (D-181) |
| Proof profiles | `makoto-linear/3`, `saniwa/0.1` prelude | `makoto-linear/4`, `saniwa/0.2` prelude version 2 |
| Back end | restricted C11 emitter | also enum unions, heap layouts, drop glue, `Spawn` and `WithLock` lowering, 128-bit integers, `restrict` |
| Runtime | `host_io.c`, OpenSSL, blst | also `host_net.c`, `rt_sched.c`, the context-switch assembly, and mimalloc on Linux |

Not trusted: `std` and the framework packages, which are verified source; the `.proto`
and codec generators, whose output is checked source; the interpreter's scheduler, which is
a test oracle.

## 4. Acceptance suite

Seven packages MUST pass ordinary compiler checking, build with `kamotsu build --release`
on `cc-macos-arm64/2` and on both Linux `/2` recipes, and pass `kamotsu verify`. The
verifier policy is the strict built-in policy with `[capabilities] allow` set to the
package's grant and, for `echo` only, `allow_partial = true`. The conventions of ch. 06 §4
apply: harness `main`, positive and negative examples, `#[test]`s, and a rejection
fixture checked with obligations regenerated.

| # | Package | Required proof | Rejection fixture → expected refusal |
| --- | --- | --- | --- |
| 1 | `amount` — NZD amount codec (`parse(&str) -> Result<u128, AmountError>`, `format(u128, &mut [u8]) -> usize`) using a payload error enum, `?`, methods, `for` with `break`, string literals and `u128` | parse ∘ format is the identity on minor units; format ∘ parse is the identity on canonical strings; at most two decimals, no sign, no leading zeros, nonzero; no overflow | accept a leading `+` → `postcondition` open (canonical-string clause) |
| 2 | `split` — in-place merge of two sorted halves of `&mut [u32]` through `&mut a[..m]`, `&mut a[m..]` and element loans | the result is sorted and a permutation of the input (multiset view by counting); both halves are disjoint | lend `&mut a[0..m + 1]` with `&mut a[m..n]` → `disjoint` open |
| 3 | `sorted` — generic `insertion_sort<T: Ord>(&mut [T])` and `binary_search<T: Ord>(&[T], &T) -> Result<usize, usize>`, instantiated at `u64` and at a user struct `Key` whose `Ord` impl proves the four laws | sortedness and permutation; `Ok(i)` points at an equal element; `Err(i)` is the insertion point; generic code uses only the trait laws | weaken `Key::cmp`'s `ensures` → `impl_contract` open; delete the `le_trans` proof → static error `E0431` |
| 4 | `router` — a `Vec` of routes holding a contracted `Handler` function type, handlers as functions and `move` closures, dispatch by method and path | every dispatched response satisfies `Handler`'s `ensures` (status in `100..600`, `content_length == body.len()`); an unmatched path yields 404 | coerce a handler that may return status 0 → `postcondition` open at the coercion span |
| 5 | `kvstore` — `HashMap<String, Vec<u8>>` from `std` with get, put and delete, and a `Box`-linked undo list | each operation meets the `Map` view model; on allocation failure `put` returns `Err` and leaves the map unchanged; the undo list replays to the previous view | `vec_push` without `vec_try_reserve` → `precondition` open (`len < cap`) |
| 6 | `fees` — the retail fee schedule over `u128` with `struct Schedule { … } invariant` (ascending tiers) | `payment_fee(u, c) = overage · (max(0, u + c − I) − max(0, u − I))`; scheduled fees add over splits; zero within the allowance; monotone tier selection; scheduled fee `= collected + waived` with a waiver per charge | compute the overage product in `u64` → `overflow` open |
| 7 | `echo` — a `partial` `main` that listens on loopback (port from `ECHO_PORT`), spawns one task per connection, frames lines with makoto-net's `lines::frame`, counts connections in an `Atomic<u64>` and bytes in a `Mutex<Stats>` with invariant `sent ≤ received` | each connection task sends back exactly the framed lines it received, in order; the stats invariant holds; data-race freedom and mutex deadlock freedom by construction; partial correctness only | a lock body calling `os_send` → `E0702`; verifying with `allow_partial = false` → policy refusal |

**Merging slices.** The [merge proof](../examples/0.2/split/src/split.proof.mkt)
joins the two sorted slices at an ordered boundary and adds their counts for
each value. The [interpreter test](../toolchain/package-tests/service-merge.sh)
compares the entire modified slice with an independently sorted copy for all 175
valid cuts of arrays of lengths 1 through 4 over `0`, `1` and `u32::MAX`. A second
test supplies enough ordered input for either loan and checks that extending the
left loan by one leaves only `disjoint` open at the isolated call. Run both with
`sh toolchain/package-tests/check.sh --program target/makoto/bin/kamotsu service-merge service-mutants`.
The current Apple ARM64 release of `split` uses `cc-macos-arm64/1` because it
needs no host or task runtime ([ch. 05 §11.6](05-toolchain.md#116-back-end-and-runtime)).

**Fee policy.** A charge waives the lesser of the scheduled fee and the cap at
the starting usage. In the [split example](../examples/0.2/fees/src/main.mkt),
usage starts at 8. A payment of 5 schedules 9 and collects 7. Splitting it into
3 and 2 schedules 3 and 6, with waivers of 2 and 4. The total collected drops
to 3. The [additivity lemma](../examples/0.2/fees/src/fees.proof.mkt) concerns
the scheduled 9 in both cases.

**Echo history.** For one connection, concatenate the bytes returned by successful
reads in order. At every step the bytes acknowledged by successful writes must be
a prefix of the input through its last LF. The task drains every complete line
before the next read and on normal close, read failure or a local limit. Only a
failed or stalled write may end the trace with a complete line still pending.
The property concerns bytes accepted by the host. It makes no claim about delivery
by a peer.

The [framer test](../toolchain/package-tests/service-frame.sh) runs the Makoto line
framer in the interpreter for every cut of an input into two reads.
`toolchain/package-tests/service-trace.sh`
rejects missing, duplicated, reordered and premature output. The loopback test also checks the reply
through EOF once the full server builds. In the [Lean trace model](../formal/lean/audit/NativeProof/EchoTrace.lean),
`sent_prefix` holds after every event, `exact_echo` gives the complete ordered
output at clean EOF and `segmentation` shows that chunk boundaries do not
affect it. The [send loop](../formal/lean/audit/NativeProof/EchoDelivery.lean)
checks each write window against the acknowledged offset. The
[connection model](../formal/lean/audit/NativeProof/EchoRound.lean) proves
the prefix and draining properties across finite receive rounds, including
interrupted writes. The [Core audit](../formal/lean/audit/NativeProof/echo_delivery.sh)
matches the released send loop and exercises concrete receive schedules.
Row 7 still needs a general proof relating every execution of the compiled
handler and its host calls to the model.

Gate-level tests, in addition to ch. 06 §4:

| Tampering | MUST be refused by |
| --- | --- |
| an entry removed from or added to `intrinsics`, or a contract digest edited | verify step 4 (regenerated certificate differs) |
| a runtime component digest edited, or `[runtime]` changed after release | verify step 4, and step 7 for the artifact |
| a function removed from `partial` | verify step 4 |
| a 0.2 certificate given to a 0.1 reader | strict decoder (unknown field) |
| a 0.2 package with `proof_profile = "makoto-linear/3"` | `O0920` before any build step |

Soundness regression fixtures. Unless marked *accepted*, each MUST NOT verify, at the
stated point:

| Fixture | MUST be refused by |
| --- | --- |
| S2-1 `match` on a borrowed enum that moves a non-Copy payload out | Shimenawa (`E0661`) |
| S2-2 `f(&mut a[i], &mut a[j])` with no fact relating `i` and `j` | `disjoint` open |
| S2-3 after `g(&mut a[0..2])`, asserting a fact about `a[1]` from before the call | `assert` open (the splice replaces `[0, 2)`); the same assertion about `a[3]` is *accepted* |
| S2-4 Core with a `Proj::Variant(1)` not dominated by a `VariantCheck` (Core fixture) | validator `E0920` |
| S2-5 a loop left by `break`, then asserting the negated loop condition | `assert` open (no `cond = false` on the break edge) |
| S2-6 `continue` before the invariant is re-established | `invariant_preserved` open at the `continue` site |
| S2-7 an impl method whose `requires` is stronger than the trait method's | `impl_contract` open |
| S2-8 a closure coerced to a contracted function type whose `requires` is weaker than the closure needs | `precondition` open at the coercion span |
| S2-9 a field write that breaks a struct invariant, restored by the next statement | `refinement` open at the first write |
| S2-10 code that indexes a `Vec` after `try_push` without testing the result | `bounds` open |
| S2-11 use of a `Box` after it is moved; a `Drop` of a moved place (Core fixture) | Shimenawa; validator `E0923` |
| S2-12 `&mut v` and `&v[0]` in one argument list | Shimenawa (`E0660`) |
| S2-13 a lock body with effect `net`; a lock body that breaks the content's refinement | `E0702`; `refinement` open in the body |
| S2-14 `spawn` of a closure that captures `&x` | `E0703`; and Core `Spawn` with a loan argument → validator `E0924` |
| S2-15 a total function calling a `partial fn`; a `loop` without `decreases` in a total function | `E0738`; `E0737` |
| S2-16 assuming `os_recv` filled the buffer: asserting `out[n-1]` equals a sent byte | `assert` open |
| S2-17 `u128` multiplication without a range fact; the same with `*%` | `overflow` open; *accepted* |
| S2-18 two `os_env_get` reads of one name asserted equal; the same through `env::snapshot` | `assert` open; *accepted* |
| S2-19 `f` calls `g` through a function value and `g` calls `f` | front end `E0740`; the Core form → validator `E0910` |
| S2-20 a value moved on one branch and live on the other, run natively under `--sanitize` | *accepted*, with no sanitizer report (static drop elaboration) |
| S2-21 a write through `Shared<T>`: `&mut *s` | Shimenawa (`E0662`); validator `E0927` |
| S2-22 the seven 0.1 acceptance packages and `libraries/norito` under the 0.2 front end | *accepted*, with Core digests byte-identical to those of the 0.1 front end |
| S2-23 an atomic store of a value outside the atomic's refinement | `refinement` open |
| S2-24 a fact about a `Mutex` content carried past the `WithLock` | `assert` open (the content has no logical value outside the body) |
| S2-25 a linear `TcpStream` that goes out of scope on an error path | `E0665` |
| S2-26 polymorphic recursion `f<T>` calling `f<Vec<T>>` | `E0419` |
| S2-27 a forged handle `os_recv(12345, …)` in a native test | *accepted* by the compiler; at run time the call returns `-EBADF` |
| S2-28 after `os_recv(h, out, 4, 8, d)`, asserting that `out[11]` kept its old value; the same about `out[2]` | `assert` open (inside the window even when `cr < 8`); *accepted* |
| S2-29 a dependency whose never-called function calls `os_connect`, with the root granting `net`; the same root not granting `net` | *accepted* (no `U0006`); `E0701` |
| S2-30 a package with manifest `0.1.0` calling `os_read`, under the 0.2 toolchain | `U0006` (rules version 1 unchanged) |
| S2-31 a `std::intrinsics` build in which `os_recv` has a `requires`, or a non-crypto record uses `written(out)` in an `ensures` | `U0008` |
| S2-32 two successful `os_x25519_public` calls on equal keys, asserting equal outputs; the same with two `os_random` calls | *accepted* (H4); `assert` open |

## 5. Framework packages

Each framework package is ordinary verified Makoto in its own repository (D-190). It MUST
pass `kamotsu check` and `kamotsu test --native` on both host targets, and its examples
MUST meet the strict example minima.

| Package | Repository | Acceptance |
| --- | --- | --- |
| `tokio` | soramitsu/makoto-tokio | `mpsc` FIFO and no loss (each sent value received at most once, by linearity, and in order); `oneshot`; `Semaphore` permits linear and never above the bound (lock invariant); `JoinSet`; `select` over two channels and a deadline; `TcpListener`/`TcpStream` wrappers whose `close` consumes them; a 10,000-task spawn-and-join test with seeds 0 to 15 in the interpreter |
| `actix_web` | soramitsu/makoto-actix-web | HTTP/1.1 request parsing proved total and bounded (header count, line length, body limit), with the parser's accept set specified; response writer `Content-Length` equal to the body length; router matching proved deterministic (first match in declaration order); JSON extractor with a size limit; CORS and default-header middleware; native keep-alive test against a reference client |
| `serde_json` | soramitsu/makoto-serde-json | tokenizer total and bounded by depth and size; exact-object decoding rejects unknown and duplicate keys; numbers as `u64`, `i64`, `u128` or decimal strings, never floats; canonical writer (sorted keys) proved to round-trip the value tree |

## 6. Performance gate

"At least as fast as the Rust it replaces" is a gate on **replacing a service**, not on a
language release. On one Linux x86-64 host, with the Makoto `/2` release build against the
Rust release build of the same function and the same worker count:

| Benchmark | Threshold |
| --- | --- |
| P1 HTTP/1.1 keep-alive, 64 connections, `GET /healthz` and a 1 KiB JSON echo route | throughput ≥ 1.00× actix-web 4; p99 latency ≤ 1.10× |
| P2 decode, validate and canonically re-encode the services' DTO corpus | ≥ 1.00× serde_json |
| P3 Ed25519 verify, AES-256-GCM over 64 KiB chunks, SHA-256 and HMAC-SHA-256 | ≥ 1.00× the services' crates (aws-lc-rs, RustCrypto) |
| P4 fee reconciliation over 10⁶ synthetic receipts | ≥ 1.00× |
| P5 resident memory with 10,000 idle keep-alive connections | ≤ 2.0× |

A service is replaced only when its port meets every threshold that applies to it and
replays the conformance corpus of D-198.

## 7. Definition of done

1. The toolchain builds from its stored snapshot (`toolchain/bootstrap.sh`), and
   `toolchain/check-tools.sh`, `toolchain/commands/check.sh` and
   `toolchain/package-tests/check.sh` pass.
2. The Lean project builds for both preludes, and the forbidden-token check passes.
3. Fixture S2-22: the ch. 06 suite and `libraries/norito` pass under the 0.2 toolchain,
   with byte-identical Core digests.
4. The seven packages of §4 pass checking, release build on the three host recipes, and
   verification, under `makoto-linear/4` with the Lean installation hidden and no open
   obligation. A feature is usable only when its package passes this way, not merely when
   it parses (A3 §5). Every rejection fixture, gate-level test and soundness fixture is
   refused at the stated point.
5. `kamotsu test --native` agrees with the interpreter on every admitted test and example,
   for scheduler seeds 0 to 15. `kvstore` passes with allocation failure injected at every
   allocation index of its tests.
6. `kamotsu test --native --sanitize` (AddressSanitizer and ThreadSanitizer builds) is
   clean on every acceptance package.
7. Two release builds of `echo` on each Linux recipe are byte-identical.
8. Every trusted-component change has passed the AGENTS.md native-proof qualification:
   supported goal, false goal, malformed evidence, and a build-and-verify round trip with
   Lean hidden, under `makoto-linear/4`; the gate list of AGENTS.md; and
   `core_witness.py --candidate-core` with an updated `AUDITED_CORE_DIGEST`.
9. Every library under `libraries/` that called a host operation has migrated from `uses
   io` to the effects of ch. 01 §8.11 and passes `kamotsu check`. Before 0.2 these
   libraries were refused with `U0006`.
10. The framework packages meet §5.
11. Fixture X-1: the headers that the 0.1 toolchain emits for the export test package and for
    `examples/norito/native_string` are byte-identical to the 0.2 output (ch. 05 §11.9). A
    C caller and a Rust caller of each link and run unchanged.
12. The host-contract conformance suite (ch. 04 §9.12) passes on the three host recipes for
    every `mk_os_*` function, including known-answer and determinism checks for the
    crypto records.
13. Proof economy (ch. 05 §11.10): cold and warm proof times of each acceptance package are
    recorded. A warm check after an edit to one function searches only the goals whose
    closure changed. Cold and warm releases produce byte-identical evidence.
14. Tool output and documentation satisfy the wording rules of ch. 00 §3 and ch. 05 §11.5.

## 8. Known limits of 0.2, stated for the record

- Stage S0, with a larger base than 0.1 (§3). An error in monomorphisation, closure
  conversion or drop elaboration would produce a certificate over the wrong program. The
  mitigations are those of ch. 06 §6, plus the instance names in Core, sanitizer builds and
  the S2 fixtures. S1 must cover the 0.2 Core (Q-9).
- Generic code is verified at each instance. A generic library function is checked only
  where it is instantiated, so its own tests must instantiate it.
- Without returned references, lookups copy or use closure-scoped access. Some Rust idioms
  cost a copy or a restructuring.
- For a concurrent program, the claim covers every interleaving the runtime permits.
  Channel and join deadlocks, starvation and fairness are not claimed. A partial program
  is claimed partially correct only.
- Intrinsic contracts describe the shape of each call, never the world. The behaviour of
  peers, files and clocks is input, and a property that depends on it must be checked by
  the program.
- The native checker is linear arithmetic with exact-shape preprocessing. Nested
  quantifiers, products without constant bounds, map extensionality and long closed
  evaluations stay open under `makoto-linear/4`. On the 2026-12-10 catalog sweep, only 2
  of 57 libraries passed `makoto-linear/3` outright. Of 1,056 open obligations, 394 were
  known-answer `assert`s in tests. Libraries that need more use `saniwa/0.2` scripts or
  are restructured. Known-answer vectors belong in differential harnesses until Q-14 is
  decided.
- Crypto host operations are uninterpreted. The Makoto crypto libraries remain development
  implementations until their timing behaviour, memory wiping and test vectors are
  qualified.
- Windows TLS 1.3 clients, servers and crypto operations require the
  [static provider](../docs/windows-services.md#static-tls-and-cryptography).
  Tasks do not migrate between workers.
- Releases with TLS or crypto operations on macOS and Linux require a
  [static provider](../docs/unix-services.md) that the compiler names (ch. 05 §11.6). None
  is named yet, so these releases are refused. The list binds bytes. That they were built
  from the pinned source rests on who made the entry and on repeated builds. BLS signing
  has no release on these systems.
- Performance parity for crypto kernels (P3) depends on back-end instruction kernels (ch. 05
  §7.3) and is the gate most likely to fail.
