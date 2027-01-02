# 06 — Bootstrap 0.1

(The next profile, 0.2, is chapter 09. This chapter stays the definition of 0.1.)

The first working toolchain verifies memory safety and conformance to the program's
explicit specification during compilation. Verification runs offline. A release also
lets a third party replay the proofs and reproduce the artifact. The bootstrap supports
one sequential, total, allocation-free language profile at assurance stage S0.
Every feature beyond that needs semantics or trust machinery the acceptance suite does not
exercise, and is excluded.

## 1. Language profile

| Area | Included in 0.1 |
| --- | --- |
| Types | `()`, `bool`, `u8 u16 u32 u64 usize`, `i8 i16 i32 i64`, scalar refinement aliases, fieldless enums, `[T; N]` of scalars, structs of scalars, arrays and structs (optionally `#[derive(Copy)]`), `Option<T>` of executable Copy payloads; reference and slice-reference parameters |
| Statements | `let` / `let mut` with initializer, assignment (plain and compound) to variables, fields and elements, calls, `if`/`else`, exhaustive `match` on `Option`, enums, integers and Booleans, `while` with invariants and `decreases`, `return`, `assert`, `assume`, `unreachable`, `proof { }`, `ghost let` |
| Expressions | checked and `%`-suffixed arithmetic, comparisons, structural equality, bitwise operators, shifts, `as`/`as%`, short-circuit `&&`/`\|\|`, array, byte string and struct literals, indexing, field access, `len()`, `T::MIN`/`T::MAX`, `if`/`match`/block expressions, constants |
| Functions | monomorphic `fn` with call-scoped loans; direct self-recursion with `decreases`; otherwise an acyclic call graph; `main` with return type `()` or `u8` |
| Specification | `requires`, `ensures`, `old`, `result`, `int`, `nat`, `Seq<T>` and its operations, typed and bounded quantifiers, `==>`, `<==>`, comparison chains, `spec fn` (non-recursive, or self-recursive within the fixed termination procedure), `lemma` (with induction), `axiom`, `example` |
| Proof | `assert … by` hints, `assert forall … by { }`, lemma calls, proof `if`/`match`, proof scripts under `proofs/` |
| Effects | `uses io`; manifest `[capabilities]` |
| Structure | binary packages and source libraries selected by path, exact pin or registry range (ch. 05 §3); root module `main` plus flat `mod name;` modules; `pub`, `use`; `.spec.mkt` / `.proof.mkt` companions; `#[test]` |

Excluded, each rejected with a "not supported in 0.1" diagnostic that names the feature:
independently compiled libraries, tuples, enums with payloads, `Result`, generics, traits,
methods and `impl`, closures, `for`, `loop`, `break`, `continue`, local reference bindings,
borrowing of elements or subslices, returned or stored references, struct invariants, heap
allocation, strings as values, floating point, 128-bit and `isize` integers, mutual
recursion, `partial fn`, `trusted fn`, `extern fn`, raw pointers, threads, macros, nested
modules, build scripts.

## 2. Deliverables

The names in parentheses are those of the first implementation. Its parts are
now programs under `toolchain/`, and the [retirement record](../docs/rust-retirement.md)
names the counterpart of each.

| Component | Deliverable |
| --- | --- |
| **Makotoc** | Lexer, parser and formatter (`makoto-syntax`); package loading, name resolution, type and mode checking, compile-time constant evaluation, Shimenawa (moves, initialization, loans, effects, totality), lowering to Core (`makoto-front`); the Core data model and its canonical serialization (`makoto-core`); the Core validator, printer and fixture builder (`makoto-validate`); mandatory replay of proof evidence before compiler output or execution; the `makotoc` binary |
| **Core interpreter** | Reference semantics with fault detection and dynamic contract checking; test and example runner (`makoto-interp`) |
| **Ukehi** | Total, ordered enumeration of obligations with canonical goals from Core; the closed emitter of trusted definitions and goals; digests; the proof-script store; the AI-protocol request writer; the provisional proof report (`ukehi`) |
| **Logic prelude and proof library** | The trusted prelude; the pinned termination-support module; the untrusted lemma library and the `ukehi_auto` portfolio, with a regression harness over generated goals (`formal/lean`) |
| **Saniwa** | Evidence format (appendix A2), strict decoder, pre-admission screen, kernel replay driver, axiom audit, exporter, sandboxed production; the `saniwa` binary (`saniwa`, `formal/saniwa`) |
| **Back end** | Restricted C11 emitter, host-target recipes, checked and release modes, import check, reproducible build (`makoto-cgen`) |
| **Ofuda and policy** | Manifest, lock, source inventory, interface digests, Ofuda writer and strict reader, certificate comparison, evidence bundle, Kotowari policy evaluation (`ofuda`); canonical JSON and domain-separated digests (`makoto-base`) |
| **Kamotsu** | The compiler's shared acceptance pipeline, release packaging and independent artifact verification, and the commands of ch. 05 §2 marked 0.1 (`kamotsu`) |
| **Misogi, Harae** | Formatter (in `makoto-syntax`); the lints of ch. 05 §9 (`harae`) |

Not delivered in 0.1: certified library ABIs, a hosted registry, a linker of our
own, Omoikane/Naobi provider invocation (`repair`, `prove --search`), debugger, documentation
generator, IDE support or management of reviewer keys. This checkout verifies
detached specification reviews at release and independent verification (D-204).

## 3. Constraints on the implementation

- **The toolchain is written in Makoto** and built from a C11 seed that it generates
  itself ([D-219](DECISIONS.md)). The toolchain build digest is recorded in every Ofuda.
  The first bootstrap compiler was a Rust program without `unsafe` code.
- **Dependencies are part of the TCB** and are kept to a short, pinned, vendorable list:
  serialization of manifests and JSON, SHA-256, Ed25519 for review signatures (D-204),
  and arbitrary-precision integers. Anything further
  needs a recorded justification.
- The **`saniwa/0.1` kernel** uses Lean 4.30.0 and core libraries. It is available to
  ordinary compilation for packages that select that profile, and is the legacy
  default for explicit proof production and release. Its identity in
  the base digest and in the Ofuda's `toolchain.kernel.build` is the tool-domain digest of
  the installed distribution's file inventory (appendix A1 §9); the release tarball digest
  is recorded as a separate provisioning pin, following `iroha/formal/lean`. Generated
  modules are elaborated with exactly three fixed frontend options: `autoImplicit := false`,
  `linter.unusedVariables := false`, `maxRecDepth := 4096`.
- The **`makoto-linear/3` kernel** is a Makoto program embedded in Kamotsu and run
  in the Core interpreter. Ordinary compilation tries it first. Packages within its
  fragment generate and replay evidence offline without Lean. Its base admits a
  guarded recursive sum and direct integer countdowns with a checked natural-valued
  decrease at every self-call. A definition outside these schemas prevents the native
  profile from accepting the linked program. [Appendix A3](A3-native-linear.md)
- **Native release targets** use one host-selected recipe each for macOS ARM64, Linux ARM64 and x86-64, and Windows ARM64 and x86-64. [Native build recipes](05-toolchain.md#73-build-recipes-01)
- **Offline**: no command of the toolchain touches the network.
- **One Core**: the interpreter, Ukehi and the back end consume the same Core value; none of
  them reads the AST.
- **Lean in exactly these places.** *Tool-owned*, built once with the toolchain and never by
  a package: the prelude, the pinned termination-support module (the fixed termination
  procedure, part of the replay base), the rest of the proof library and the portfolio
  (outside the replay base), the exporter and the replay driver. *Generated* by Ukehi's closed emitter: definitions and
  goals. *Package-provided*: proof scripts only, and those are elaborated only by producers,
  only in the sandbox. Forbidden in tool-owned and generated Lean: `sorry`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern`.
- **The Lean replay driver is a compiled executable** of the toolchain, invoked directly with a
  fixed module search path. Verification never runs a package's build configuration and
  never loads a package-provided module, plugin or compiled artifact.

Repository layout:

```
kotowari/            this specification
toolchain/           the compiler, the proof programs, the commands and the package driver
std/                 the standard library
crates/              the embedded arithmetic checker, the fixed C and Metal sources of the
                     back end, fixtures and recorded answers
formal/lean/         Makoto/Prelude (trusted), Makoto/Proof (termination support, in the replay
                     base; and the untrusted library and portfolio, outside it);
                     pinned lean-toolchain
formal/saniwa/       exporter and replay driver
examples/            the seven acceptance packages of §4, each with its lock and proof scripts
```

End-to-end, rejection, gate-level and soundness tests live with the commands
(`toolchain/commands/tests` and `toolchain/package-tests`). Shared fixtures are in
`crates/kamotsu/tests/fixtures`, and each component's recorded answers are in its own
directory.

## 4. Acceptance suite

Seven packages MUST pass ordinary compiler checking, then build with
`kamotsu build --release`, yielding an executable, an Ofuda and an evidence bundle.
Each MUST then pass `kamotsu verify` with the built-in strict policy. This runs offline
and needs no AI provider. Each package has a harness `main`,
positive and negative `example`s for every public exec function that is not exempt,
`#[test]`s, and a **rejection fixture**: a deliberate change that MUST be refused, at the
stated point. Check the mutants with obligations regenerated so that a stale lock
cannot account for the expected refusal.

No contract calls an executable function: where a property relates two functions, each is
specified against a pure `spec fn` model and the property is a lemma about the models.

| # | Package | What is proved | Rejection fixture → expected refusal |
| --- | --- | --- | --- |
| 1 | `search` — binary search on `&[u32]` | `Some(k)` is an in-range match; `None` excludes every index; empty slices and duplicates; midpoint safe; terminates | replace `lo = mid + 1` by `lo = mid` → `termination` open |
| 2 | `transfer` — two `&mut u64` balances, returning `bool` | success applies exactly the debit and credit and conserves their sum over ℤ; failure changes nothing; success iff funds suffice and the credit fits | debit before the failure return → `postcondition` open; pass the same balance twice → Shimenawa loan error |
| 3 | `codec` — little-endian `u16` in `[u8; 2]`, codec and caller in separate modules | `encode` and `decode` meet pure models over mathematical integers — `encode_spec(x)`, a two-element sequence that `encode`'s result equals element by element (a `Seq<u8>` is not comparable with a `Seq<int>`), and `decode_spec(lo, hi)`; lemmas: decoding the encoding of `x` gives `x`, and encoding the decoding of two bytes gives them back; the caller's round trip follows | swap the byte positions in the decoder only → `postcondition` open |
| 4 | `fill` — in-place range fill of `&mut [u32]` | every index in `[lo, hi)` holds the new value, every other index its entry value; empty ranges; ranges ending at `len` | extend the write by one element → `bounds` open (and with it the loop invariant that the extra iteration breaks) |
| 5 | `divrem` — `quot(x, y)` and `rem(x, y)`, each returning `Option<i32>` | each returns `None` exactly when `y == 0` or (`x == i32::MIN` and `y == -1`); otherwise the results satisfy `x == q*y + r`, `\|r\| < \|y\|`, and `r` is zero or has the sign of `x`, stated through a shared pure truncated-division model | drop the `MIN / -1` guard → `div_zero` open |
| 6 | `mask` — toggle a bit mask on `u32` | `toggle(x, m)` returns the pure model `x ^ m`; lemma: toggling the same mask twice restores the word, from bit-vector lemmas with no native axiom | replace `^` by `\|` → `postcondition` open |
| 7 | `ledger` — `transfer(ledger: &mut [u64], from, to, amount) -> bool`, requiring valid, distinct indices | with `sum(Seq<u64>) -> int` recursive: on success the two slots change by exactly the amount; on insufficient funds or a credit that would overflow it returns `false` and changes nothing; every other slot is unchanged; `sum` is conserved — with lemmas proved by induction | credit `amount + 1` → `postcondition` open — the credit and the sum-conservation clauses. Statically the mutant's two `overflow` obligations are open too, since `amount + 1` can overflow; dynamically, on the package's own inputs, it violates the postconditions without faulting |

Gate-level rejection tests, independent of any one package:

| Tampering | MUST be refused by |
| --- | --- |
| an obligation removed from the Ofuda | verify step 4 (goal list mismatch) |
| evidence for one goal presented for a genuinely inequivalent goal | Saniwa (kernel type check) |
| evidence whose envelope names another goal id or digest | Saniwa (envelope binding) |
| a spec helper changed after the Ofuda was written | verify steps 2–4 (source and interface digests) |
| an `assume` or `axiom` anywhere in the package, used or not | compiler and verifier (ledger not empty) |
| one byte of the executable changed | verify step 7 |
| a non-canonical Ofuda (reordered keys, extra whitespace, unknown field) | strict decoder |
| evidence carrying an auxiliary declaration its proof does not use; evidence bound to a base that differs only in another goal | Saniwa (reachability; envelope binding) |
| evidence naming a base constant whose dependence on a native hook or an unadmitted axiom is only through a theorem body, a constructor field type or a recursor rule | Saniwa (screen) |
| a stage, entry point or toolchain identity edited in the Ofuda; a native tool identity edited | verify step 4; verify step 7 |
| `verified_codegen = true` in the manifest | compiler assurance-policy check (stage S3 unavailable) |
| a function using `io` with `io` missing from `[capabilities]` | Komainu |
| an effect or mutation in spec or proof code; an exec call inside a spec | mode checker |
| evidence depending on `sorryAx`, on a native-evaluation axiom, or declaring an axiom | producer (export refused) and, presented directly, Saniwa (screen, admission or audit) |
| a proof script requiring a native-evaluation decision procedure | producer refusal; the obligation stays open |

Soundness regression fixtures — each a small program with the required outcome; unless
marked *accepted* it MUST NOT verify, and the point of refusal is given:

| Fixture | MUST be refused by |
| --- | --- |
| `fn lie() ensures false {}` used to justify an `unreachable` | `postcondition` at the generated `Return` |
| a loop whose head assigns the variable its measure reads, so that a post-head measure would decrease while the loop runs forever | `termination` (measure compared between pre-head states) |
| `f(&x, { x = 2; 0 })`; two exclusive loans of one root; a write through a shared reference | Shimenawa |
| lending a `Percentage` place as `&mut u8`; assigning a whole slice through `&mut [T]` | type checker |
| constructing a struct, array or `Some` with an out-of-range refined component, then using its `wf` | `refinement` at the construction |
| a lemma that calls itself with an equal measure inside an `assert … by` block | `termination` |
| `exists \|n: nat\| n < 0`; a negative witness for a `nat` binder | `assert` open (typed binders) |
| a negative example whose outcome changes a slice's length or is out of the result type's range | `example` well-formedness goal |
| `assume false;` in an uncalled helper | compiler and verifier (ledger) |
| evidence whose proof term has the *type* of the goal's definition rather than proving it | Saniwa |
| `assert 0 - 1 == 0;` over `int` — provable if a closed numeral were elaborated at the kernel toolchain's natural-number type | `assert` open (literals are ascribed their carrier) |
| a spec function returning `Seq<nat>` whose body pushes `-1`, then a lemma over `Seq<nat>` instantiated with its result to conclude that an element is non-negative | `refinement` at the `push` coercion, and at the function's result obligation |
| a recursive spec function whose raw measure goes from `(x, y)` to `(x + 1, y - 1)` with `x <= -2` | definition rejected (raw decrease not provable) |
| `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { let unused = f(n); f(n - 1) } }` — a non-descending self-call in the initializer of an unused binding | `termination` goal open for the call `f(n)` (one goal per syntactic self-call); the emitted definition, which keeps the `let`, is also rejected at admission |
| `spec fn f(n: int) -> int decreases n { if n <= 0 { 0 } else { match f(n) { _ => f(n - 1) } } }` — a non-descending self-call in the scrutinee of a wildcard-only match | `termination` goal open for the call `f(n)`, independently of how the definition is rendered; the emitted definition, which binds the scrutinee, is also rejected at admission |
| `spec fn any(n: int) -> bool decreases n { n > 0 && exists \|i in 0..n\| any(i) }` | accepted: the call's `termination` goal has the range hypothesis, and so does the emitted definition |
| `const Z: [Pos; 0] = [0u8; 0];` with `type Pos = u8 where self > 0;`, never used | rejected by the front end at compile time (the element's refinement predicate is evaluated during constant evaluation and is false; a constant raises no proof obligation) |
| a `While` whose head always returns, with a non-empty source body | front end: the body is structurally unreachable; Core has an empty `body` and `cond = false`, and Ukehi ends the path after the head |
| `spec fn id(x: u8) -> u8 { x }` | accepted, with exactly one result `refinement` goal |
| `fn main() {}` with an empty capability grant | accepted (an intrinsic's record uses no capability; its effect is charged at call sites) |
| `if b { return; } assert !b;` — MUST verify: the join records that the returning arm was not taken | accepted (completeness of joins) |
| `requires 1 / x == 1` with no other clause | `spec_wf` open (a clause is not assumed for its own definedness) |
| `1 < 0 < (1 / 0)` in a contract | `spec_wf` open (chains are strict) |
| a match listing all 256 values of a `u8` in a spec function | accepted, with the raw-carrier fallback arm in its rendering |

## 5. Definition of done

1. The toolchain builds from its stored snapshot (`toolchain/bootstrap.sh`), and
   `toolchain/check-tools.sh`, `toolchain/commands/check.sh` and
   `toolchain/package-tests/check.sh` pass.
2. The Lean project builds; the forbidden-token check passes.
3. All seven acceptance packages pass ordinary compiler checking, build in release mode
   and verify. All rejection fixtures, gate-level tests and soundness fixtures are refused
   for the stated reason. `kamotsu test --native` agrees with the interpreter on admitted
   tests and examples. In the order fixture, `a[1] = { print_bool(true); 0u8 };` on a
   one-element array MUST be refused with an open `bounds` obligation before execution.
   Internal interpreter and checked back-end conformance tests exercise the same Core
   statement directly and require a bounds fault with empty output.
4. Reproducibility, as two separate tests: (a) a second `kamotsu build --release` of an
   unchanged package yields byte-identical Core, goal list and executable; (b) the stock
   producer yields byte-identical evidence, and therefore a byte-identical Ofuda.
5. `kamotsu fmt --check` passes on every example; formatting is idempotent.
6. The published conformance vectors pass: canonical JSON, digests, the evidence decoder's
   boundary cases, golden Core bytes, the printer's golden definition and goal text, and
   goal lists for the acceptance packages including the program of appendix A1 §9 with two
   identical right-hand-side propositions at different sites (equal goal digests, distinct
   ids, statement bytes `54 72 75 65`), and parser tests for nested
   quantifiers, dependent binder bounds, `||` next to binders and a parenthesised `(a | b)`
   endpoint.
7. Tool output and documentation satisfy the wording rules of ch. 00 §3.

## 6. Known limits of 0.1, stated for the record

- Stage S0: front end, Ukehi and the back end are trusted and unverified. A missing fault
  edge in Core lowering would produce a certificate over the wrong program; the mitigations
  are one Core, the interpreter as an independent reading of it, and omission tests.
- The obligation rules, including the call-summary and induction rules, are argued sound on
  paper, not in the logic.
- The Lean profile trusts its elaborator to elaborate definitions and goals from
  generated text. The linear profile trusts its translation of regenerated Ukehi
  goals into integer inequalities (appendix A3).
- The proof-script language is the kernel's tactic language; proofs are not portable across
  kernel versions, though evidence terms largely are.
- Binary packages only; native layout and the C toolchain are trusted.
- Stack sufficiency (`E-STACK`) and successful output (`E-IO`) are assumed.
- Reviewer identity management is external. `kamotsu repair`, `prove --search` and any
  provider invocation are not shipped; only the request writer is.
- **Lean proof automation.** Of the 317 obligations of the seven acceptance
  packages, the Lean baseline portfolio discharges 307 and
  ten need committed proof scripts: a `div_zero` guarded by a combined `||` / `&&` condition
  (the same guard written as two `if`s is automatic), its dependent postcondition, and the
  two truncating-division laws (`divrem`); the equation of a two-element sequence built by
  `push`, and a word lemma stated with its operands in the other order (`codec`); the
  single-slot sum update, proved by induction, its two supporting assertions, and a closed
  evaluation of a recursive `sum` (`ledger`). Every one of them is a limit of proof search,
  not of what is provable, and each replays in the kernel like any other proof.
- **Scripts are keyed by obligation id, and ids contain site numbers.** An edit that
  renumbers an item's statements orphans that item's scripts, which is an error until they
  are re-keyed.
- **The producer sandbox** confines network, writes, reads outside its allow-list and
  process creation, and nothing else (ch. 00 §4.3): no metadata privacy, no resource quota
  beyond a host watchdog, and exfiltration through evidence is possible for anything the
  producer may read. It exists on the 0.1 host platform only; elsewhere production fails
  closed.
- **The Lean kernel identity is recomputed by each command using the Lean profile** by hashing
  the whole installed kernel distribution, under a lock that serialises concurrent commands on
  one host. It is correct and slow; a verifier that caches it must still be able to refuse a
  changed installation.
- **An admission failure is reported without its reason**: when the trusted definitions do
  not elaborate — a recursive spec function whose descent is not provable, for one — the
  tool says so but drops the elaborator's message.
- **The interpreter's contract checking is partial by design**: unbounded quantifiers are
  `uncheckable`, `assume` and axioms are not evaluated, and a refinement coercion failing
  inside a clause is reported as a well-definedness violation of that clause rather than
  under its own obligation id.
- **Literal inference is local to an expression**, so some programs need an annotation that
  a whole-function inference would not.
- The portfolio's published bounds (terms, tuples, instances, literal cells, heartbeats)
  are part of its version; a goal beyond them is open and needs a script.
- The message, proof-report and AI-request schemas are provisional (`…v0`).
