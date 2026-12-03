# Co-design round 1 — independent positions on the outline (Codex, gpt-6.2-astra, ultra)

Provenance: reply to the questions in `2026-12-01-round1-questions.md`, 2026-12-01. Input to `kotowari/`; where they differ, `kotowari/` is authoritative.

## 1. Guarantee statement

I would put this sentence on a Makoto v0.1 release certificate:

> For every certified entry point `f`, every well-formed initial state satisfying its published precondition, and every execution under the assumptions named in this certificate, the certified Core program returns in finitely many steps, takes no fault step, preserves all locations outside `f`’s write set, produces only effects declared by `f`, and satisfies `f`’s published postcondition on the entry state, result, and return state. This conclusion applies to the recorded native executable under the additional assumption that the recorded compilation, linking, loading, and execution chain preserves the Core observations.

A **fault** is an event in the specified semantics, including an invalid access, failed checked operation, failed assertion, or use of an uninitialized value. For a library, the caller supplies the precondition and valid argument storage. For a closed executable, the compiler also verifies that its generated entry adapter establishes `main`’s precondition. A precondition on `main` cannot silently turn into an assumption about the user.

The trust inventory has distinct classes:

| Class | What the claim depends on |
|---|---|
| Logic | The soundness of the pinned Lean kernel and its runtime on accepted inputs, its primitive type theory, and the exact foundational axioms used. The bootstrap allowlist is `propext`, `Quot.sound`, and `Classical.choice`, identified in the pinned environment. Each proof reports the subset it uses. |
| Source semantics | The chosen meaning of Makoto, the Rust parser and resolver, type and ownership checks, specification elaboration, lowering to Core, and Ukehi’s generation of a **complete and correctly interpreted** set of verification conditions. |
| Evidence and policy | Saniwa’s decoder, base-environment loading and target selection, Torii’s closure and policy checks, hash and signature implementations, integrity of the verifier host, and the operator’s trust roots. |
| Native execution | The C emitter and helpers, Apple clang, assembler, linker, startup code, SDK, ABI, loader, permitted runtime libraries, OS and processor. The binaries actually used to run the trusted tools, including the Rust bootstrap, need provenance. |
| Program and environment | Well-formed inputs, declared entry preconditions, adequate stack and execution resources, continued execution without external termination or corruption, and any explicitly admitted external behavior. The strict v0.1 profile admits zero package-specific axioms or trusted implementations. |
| Human intent | The reviewer selected the right specification. This is a condition for interpreting the theorem as meeting a requirement, outside the mathematical conclusion. |

The unconditional, independently observable fact is narrower: Saniwa accepted proof terms at the regenerated goal types, and Torii reproduced the recorded binary bytes under the recorded policy.

I would retire “if it compiles, it has been mathematically proven,” “independent of the compiler,” and the bootstrap log messages claiming validated native code and linking. `check` can succeed before proof. An omitted bounds VC can make a false source claim look green. A reproducible miscompilation is still a miscompilation. The enforceable release rule is that **Kamotsu issues a release Ofuda only after the required checks, and a Torii-controlled deployment accepts only the exact admitted artifact**. Security, constant time, consensus, liveness, and performance each require their own model and theorem. [Founder’s outline](~/dev/makoto/docs/origin/2026-12-01-outline.md)

## 2. Proof architecture

**Make Saniwa a restricted replay driver around the Lean kernel.** Use the installed Lean 4.30 Core and Std for the bootstrap. I reject a bespoke kernel for v0.1 because it makes the project responsible for a new logic before it can verify its first loop. I reject an SMT solver as the final authority because solver success does not establish that the solver received the right formula or returned a valid derivation.

Use this interface:

```text
Ukehi.enumerate(typedCore, contracts, profile)
    -> ordered [(siteID, kind, closedLeanGoal)]

Producer.prove(closedLeanGoal, hints)
    -> auxiliary safe declarations + closed proof term

Saniwa.check(pinnedBase, checkerSuppliedGoal, evidence)
    -> accepted(usedAxioms) | rejected | resourceExhausted
```

A site ID identifies a package, symbol, Core node, rule, and subgoal ordinal. Torii regenerates the entire list, including goals with trivial proofs. It checks one-to-one coverage, closed goal types, and the proof assigned to each site. A count of 1,842 proves nothing about whether site 1,843 was omitted.

The evidence format contains a bounded DAG of Lean expressions and universe levels, with closed safe definitions and theorems in dependency order. Saniwa constructs a fresh environment from its pinned base, checks each new declaration with the kernel, and supplies the expected type of the final theorem itself. It rejects new axioms, holes, metavariables, unsafe declarations, unknown constants, redefinitions, unverified opaque imports, and dependencies on disallowed axioms. The walk includes declaration **types and bodies**. An uploaded `.olean`, a tactic script, a solver’s `unsat`, and an AI response are each insufficient evidence. Producer code never executes in the gate.

Two consequences matter on this machine:

- Use `omega`, explicit lemma application, and proved Std bitvector identities immediately. In Lean 4.30 the LRAT path in stock `bv_decide` calls `nativeEqTrue`, which introduces a fresh axiom for a native computation. Stock `bv_check` shares that path even with a supplied LRAT file. Keep those tactics available for discovery. Strict replay accepts their output only when its actual dependency closure passes. Ship bitvector lemmas first. A later LRAT adapter can use parsed certificate actions and produce a kernel-checkable application of checker soundness. [Lean 4.30 bitvector frontend](https://raw.githubusercontent.com/leanprover/lean4/v4.30.0/src/Lean/Elab/Tactic/BVDecide/Frontend/BVDecide.lean) · [Certificate replay path](https://raw.githubusercontent.com/leanprover/lean4/v4.30.0/src/Lean/Elab/Tactic/BVDecide/Frontend/BVCheck.lean) · [Native evaluation axioms](https://raw.githubusercontent.com/leanprover/lean4/v4.30.0/src/Lean/Meta/Native.lean)
- Pin the checker by build digest and distinguish a bootstrap acceptance profile from an operator’s production trust list. Lean subsequently documented kernel soundness fixes relevant to hostile proof inputs. The stock 4.30 executable is suitable for a working bootstrap. I would require an audited, fixed checker build before accepting adversarial registry evidence in production. [Lean kernel soundness release notes](https://lean-lang.org/doc/reference/latest/releases/v4.34.0/)

**Ukehi’s VC generator is trusted in v0.1. Its proof search is untrusted.** Remove the former from the TCB in three steps:

1. Specify a typed, deeply embedded Core in Lean with explicit evaluation order, state, finite steps, returns, and faults. Give specification expressions a denotation and a definedness judgment. Publish a reference interpreter and rule tests. This makes errors visible but does not yet prove Ukehi sound.
2. Define a total-correctness weakest-precondition calculation, or a checkable derivation of its rules, and prove `AllVCs(core, spec, evidence) → TotalCorrect(core, spec)`. Cover progress, calls, frames, early return, loops, and faults. Require Saniwa’s final theorem to mention the **decoded program and contract themselves**. At this point Ukehi may propose derivations and goals freely. Dropping a goal no longer yields the required theorem.
3. Verify or independently validate surface-to-Core translation, including the specification translation. Address Core-to-native preservation separately. A verified WP over the wrong Core or the wrong postcondition still proves the wrong program.

## 3. Ownership and `&mut`

**Use second-class, call-scoped loans and mutable value semantics.** Keep familiar parameter spellings `x: &T` and `x: &mut T`. In v0.1 a reference can occur only as a formal parameter or an immediate call argument. It cannot be returned, stored, compared, cast, or captured.

- A loan is of a whole named root. An array can be passed as a whole slice. A callee can forward a parameter to a nested call.
- Shared loans of the same root can coexist. If an argument exclusively borrows or moves a root, that root cannot occur in another argument of the call. To pass its previous scalar value too, copy that value to a local first.
- Owned fixed arrays move as whole values. Words, Booleans, and `Option<word>` copy. All reads require definite initialization. Moving an array invalidates its source until whole-value reinitialization.
- Every live exclusive parameter denotes storage disjoint from every other live argument that could access it. Safe Makoto calls establish this structurally. A future foreign caller would have to establish liveness, extent, alignment and disjointness at the ABI boundary.

Translate `f(&mut a, &mut b)` into an **in-out relation**. Snapshot `a₀,b₀`, prove the callee precondition, introduce simultaneous fresh outputs `r,a₁,b₁`, and establish the caller continuation for **all** outputs satisfying the callee postcondition and frame. Roots outside the declared write set retain their values. A slice retains its extent. Inside a writable slice, every element may change unless the contract says more. The callee body must establish that relation and return. The logical snapshots generate no runtime copies.

I reject inferred lifetimes, escaping mutable references, and loans of `a[i]` and `a[j]` in this release. The whole-root restriction gives an engineer a decidable alias check and a verifier a substitution rule. Prophecies and backward functions address observable future values of escaping loans. The bootstrap has no such values.

## 4. Machine integers and arithmetic

Provide `u8/u16/u32/u64`, `i8/i16/i32/i64`, and target-sized `usize`. The first target fixes `usize = u64`. Signed words use two’s-complement interpretation. Arithmetic operands must have the same type. Literals are context-typed and range checked. Debug and release have identical source semantics.

Let `I_T(x)` be the mathematical integer represented by `x`, and `fits_T(z)` mean `min_T ≤ z ≤ max_T`.

| Expression | Meaning and mandatory VC |
|---|---|
| `x + y`, `x - y`, `x * y`, signed `-x` | Compute the mathematical result `z`. Require `fits_T(z)`. |
| `x / y` | Require `y ≠ 0`, and for signed words exclude `(MIN, -1)`. Quotient truncates toward zero. |
| `x % y` | Same guards as `/`. Result is `x − trunc(x/y)·y` in mathematical integers. Thus `-7 % 3 = -1`. Rejecting `MIN % -1` is intentional and shared with the quotient rule. |
| `x << k` | `k` has type `u32`. Require `k < width(T)` and `fits_T(I_T(x)·2^k)`. A representable negative signed result is valid. |
| `x >> k` | Require `k < width(T)`. Unsigned shift zero-fills. Signed shift sign-extends, equivalently floor division by `2^k`. Thus `-3 >> 1 = -2` while `-3 / 2 = -1`. |
| `&`, `\|`, `^`, `~` on words | Exact fixed-width bit operations. No arithmetic overflow VC. |
| `x as T` | Value-preserving integer cast. Require `fits_T(I_source(x))`, including signedness changes. |
| `wrapping_add/sub/mul`, `wrap_cast<T>` | Explicit modulo `2^width` operations. Interpret the resulting bits at the destination signedness. These are specified operations and appear as such in Core. |

Use **one word value**, canonically `BitVec w`, with proved unsigned and signed integer projections. Generate range, index, and variant obligations over mathematical integers. Generate bitwise identities over `BitVec`. Bridge the views with proved lemmas about extension, truncation, interpretation, and arithmetic within range. Keeping separate unconstrained integer and bitvector variables for a register would let the prover establish unrelated facts about the same value.

`omega` handles linear range facts and useful constant divisors. Variable multiplication and division remain supported operations even when their proofs need user lemmas. The logic encoding of signed `/` must implement truncation toward zero explicitly.

## 5. Panics, allocation, stack, and non-termination

| Event | v0.1 decision |
|---|---|
| Bounds error, failed checked arithmetic or cast, failed `assert`, reachable `unreachable` | Generate a VC at the operation under its path condition. For `unreachable`, the VC is `path → False`. Release requires discharge. No unwinding or catchable panic. |
| Ordinary failure such as a failed lookup | Represent it as data, initially `Option<word>` or a Boolean. The postcondition describes both outcomes. |
| Heap exhaustion | The language subset has no heap allocation, including implicit boxing or growing arrays. A later allocator must expose an `alloc` effect and a fallible result. |
| Stack exhaustion | An explicit environmental assumption of the native claim. Core storage is abstract. An acyclic call graph and known local array sizes give useful estimates, but clang’s actual frames, spills, startup stack, and available stack determine the native bound. |
| Non-termination | All v0.1 functions are total under their preconditions. The call graph must be acyclic. Every `while` has a well-founded variant. A watchdog timeout never counts as a proof. |
| OS kill, hardware fault, starvation | Outside ordinary language return and fault semantics. The native theorem names the continued-execution assumption. |

For a loop, prove invariant initialization, guard definedness, safety of each entered iteration, invariant preservation, and strict decrease of a natural-valued measure on each back edge. An early `return` proves the function postcondition directly. On ordinary loop exit the continuation receives `invariant ∧ ¬guard`. A future `partial fn` can promise safety of every finite prefix and correctness on return. Reactive liveness will need a separate theorem with explicit fairness assumptions.

## 6. Specification language

Use four modes with a one-way information boundary.

| Mode | May express |
|---|---|
| `exec` | Runtime values, control flow, moves, loans, and declared effects. |
| `spec` | Pure total expressions over values, mathematical integers, finite sequence snapshots, words and propositions. First-order, acyclic named definitions in v0.1. |
| `proof` | Lemmas, cases, introduction of quantified variables, explicit instantiation, rewriting, and calls to proof producers. Results inhabit propositions. |
| `ghost` | Erased immutable bindings of snapshots or mathematical values at named program points. An executable branch, result, address, or loop bound cannot depend on ghost or proof data. |

Give contracts and loop clauses explicit delimiters. Public declarations live in `.spec.mkt` and match an implementation signature exactly. A fragment of the proposed grammar is:

```ebnf
contract ::= "pub fn" name "(" params ")" "->" type effects
             { "requires" "{" prop "}" } "ensures" "{" prop "}"
             { "ensures" "{" prop "}" } ";"
loop     ::= "while" "(" execExpr ")" ("invariant" "{" prop "}")+
             "decreases" "{" mathExpr "}" block
quant    ::= ("forall" | "exists") "(" id ":" mathType
             [ "in" mathExpr "..<" mathExpr ] ")" "{" prop "}"
lemma    ::= "lemma" name "(" params ")" "proves" "{" prop "}" proofBlock
refine   ::= "refine" name "(" id ":" wordType ")" "{" prop "}" ";"
```

Repeated clauses conjoin. `int` and `nat` are mathematical types available only in erased modes. `math(x)` projects a machine word to `int`. In specifications `len(a)` is a mathematical length. A range binder over `int` includes its lower endpoint and excludes its upper endpoint. A bounded universal expands to an implication, a bounded existential to a conjunction.

A specification must itself be well-defined. For `P && Q` and `P ⇒ Q`, check `Q` under `P`. A specification read `a[i]` needs `0 ≤ i < len(a)` at that point. An arbitrary default from a total Lean array accessor must never make a malformed contract provable.

`old(e)` evaluates `e` in the function-entry snapshot, including array contents. Its free program variables must exist at entry. In `ensures`, a bare mutable parameter denotes its final value, and `result` denotes the returned value. Elsewhere a bare variable denotes its current value. An author who wants a loop-entry snapshot writes `ghost let before = snapshot(a);` at that point. There is no implicit future value of a reference.

For example, this is the full public claim for the outline’s search:

```text
pub fn binary_search(a: &[u32], target: u32) -> Option<usize> !{}
    requires { sorted(a) }
    ensures {
        match result {
            Some(k) => math(k) < len(a) && a[math(k)] == target,
            None    => forall (i: int in 0 ..< len(a)) { a[i] != target }
        }
    };
```

`sorted` quantifies over two **valid** indices, with `i ≤ j` implying `a[i] ≤ a[j]`. In the branch `a[mid] < target`, introduce an arbitrary newly excluded `i`, establish `i ≤ mid`, and instantiate `sorted` at `(i, mid)`. In the other branch instantiate at `(mid, i)`. Allow `instantiate h(i, mid)` as a proof command whose premises become subgoals. There is no trigger syntax in v0.1. Later search hints may suggest substitutions while leaving the formula and required evidence unchanged. I checked through Lean 4.30 stdin that explicit instantiation followed by `omega` proves the left-cut implication, and that `omega` proves `lo ≤ lo + (hi-lo)/2 < hi` from `0 ≤ lo < hi`.

Support scalar refinements such as `refine Percentage(x: u8) { math(x) <= 100 };`. Construction, assignment to a refined place, mutable writeback, and return must re-establish the predicate. Unwrapping to the base word is pure. General object invariants with temporary opening and closing are deferred. Future traits must bind laws to the selected implementation. An `Ord` instance used by search needs a proved total order, consistency of comparison with equality, purity, and termination. A trait name alone supplies none of these.

The outline leaves the end of `forall i in 0..n: P`, the ownership of the next `{` after a contract or variant, and the scope of `self` in `type ... where self ...` to parser convention. The explicit range token, clause braces, and refinement binder fix these. Use `return None;` in executable blocks, require exhaustive `match`, and omit the redundant `terminates` clause in a total-only edition. The generic `binary_search<T: Ord>` is a future example. The monomorphic example above is a bootstrap requirement.

## 7. Unsafe and trusted boundaries

**Give every unproved premise an identity.** I would distinguish these mechanisms in the language design:

| Mechanism | Semantics and evidence |
|---|---|
| Verified raw access | A future primitive requires a live allocation identity, offset, extent, alignment, initialization, and a ghost permission. A write consumes and returns exclusive permission. Address arithmetic must preserve provenance. A proof against the memory model adds no package axiom. The model and its native implementation remain named trust dependencies. |
| `trusted fn` | The body is used for execution and its contract is assumed by callers. Record the exact contract, effects, frame, target, implementation hash, origin, and approval. |
| `extern fn` | A contract for one ABI symbol in one provider artifact. Record calling convention, layout, ownership and lifetime obligations, effects, return behavior, and provider digest. Binding a different library invalidates the evidence. |
| `axiom` | An explicit logical premise with an exact statement and origin. Record every theorem depending on it transitively. An inconsistent premise can invalidate every conclusion that uses it. |

The strict v0.1 parser rejects user raw pointers, `trusted`, `extern`, `axiom`, inline assembly, and `assume`. The emitter’s private C pointers and runtime entry adapter are named backend trust, visible even with zero package assumptions. For future conditional certification, elaborate discretionary premises as named hypotheses in the theorem, propagate them across calls, and require a deployer allowlist keyed by kind, statement and provider digest. I reject a block-level `unsafe` marker because it gives a consumer no proposition to assess and no implementation identity to revoke.

## 8. Effects and capabilities

Use explicit upper bounds on every callable signature:

```text
fn exchange(a: &mut u32, b: &mut u32) -> () !{write(a), write(b)}
fn find(a: &[u32], x: u32) -> Option<usize> !{}
```

`write(p)` permits mutations observable through that parameter. Mutating an unescaped local is internal. Shared reads require a valid argument loan and consume no ambient capability. At a call, substitute actual roots for parameter names, take the union of possible effects across branches and callees, and require inclusion in the caller’s declaration. A mutable parameter omitted from the write set must emerge unchanged.

Reserve `network`, `filesystem`, `threads`, `alloc`, and `hardware` as ambient effect names. The first profile admits no operations with those effects. A future higher-order signature may bind a rank-one effect variable, as in `fn apply<E: effects>(f: fn(u32) -> u32 !{..E}, x: u32) -> u32 !{..E}`. Instantiate it at the call and check row inclusion. Effect variables and function values are outside v0.1.

`[capabilities]` sets a package ceiling. Missing entries mean `false`. For each locked package, compute the union of ambient effect bounds on its functions and in its entire dependency closure. Require that union to fit the package ceiling and the deployer ceiling. Check this at **every** package. A dependency cannot obtain filesystem access through an intermediary whose caller denied it. An unused `threads = true` grants permission in the manifest but cannot introduce an unsupported operation. Toolchain reads of source files belong to a separate build environment. Package build scripts are excluded.

Termination is a totality judgment. Treating divergence as an ordinary permission would allow an effect union to weaken a caller’s progress theorem inadvertently.

## 9. Specification triviality

Require three independently checkable things for a public functional claim:

1. **A sealed interface.** `.spec.mkt` can import other sealed specifications and total model definitions. It cannot import an executable body, generated implementation helper, or `.proof.mkt` definition. Bind the public signature, pre/postconditions, frame, effects, totality, invariants, transitive spec definitions, and semantics edition into the interface digest. Changing `sorted` changes the digest of search.
2. **Review of that exact interface.** The operator supplies trusted reviewer identities. A reviewer signs the interface digest, raw spec-source digest, and acceptance scenarios. Require a separately authenticated implementation submitter and distinct authorized principals. A code or proof repair may proceed against that digest. A specification change requires a new endorsement. Distinct credentials establish role separation. They cannot establish that the reviewer understood the requirements.
3. **Logical non-vacuity and independent observations.** Require a checked witness to `∃ input. WF(input) ∧ Pre(input)` for each export and for every review-designated input case. Require signed positive examples and a signed forbidden observation where the output domain permits one. Verify that the positive example satisfies the contract and that a well-typed, frame-compatible forbidden outcome on an admissible input violates it. Explicitly classify a singleton-observation interface, such as a pure unit-returning function, in review. Give it credit for its safety and totality properties.

Reject circular specification imports, unknown review identities, stale attestations, and `requires false`. A public `ensures true` with a choice of observable outcomes cannot pass the forbidden-observation check. For a release advertised as backward compatible, also prove `Pre_old → Pre_new`, postcondition refinement on old admissible inputs, and no widening of effects or frame.

These checks still permit a poor specification. A function required only to return an even number has a satisfiable precondition and excludes odd answers. It can always return zero. The requirement owner must decide whether zero is acceptable. I reject a numeric “spec quality score” as a deployment guarantee.

## 10. Ofuda and Torii

Use an **unsigned, canonical Ofuda payload with detached endorsements**. Define its hash as `SHA-256(CBOR(["makoto.ofuda", 1, payload]))`. Use RFC 8949 core deterministic encoding, fixed-position arrays for records, shortest integer encodings, definite lengths, UTF-8 strings, and byte strings for digests. Forbid floats, tags, indefinite lengths and alternative encodings. Sequences representing sets have a prescribed bytewise order and unique keys. A decoder rejects noncanonical input. Hash raw source and executable blobs byte for byte. Give other object kinds distinct domain tags. [CBOR deterministic encoding](https://www.rfc-editor.org/rfc/rfc8949.html#section-4.2)

```text
payload = [
  schema, semanticsEdition, profile, target, entrySymbols,
  packageGraph, sourceTreeID, specInterfaceIDs, lockID, policyID,
  coreID, contractTableID, effectAndFrameTableID,
  goalTable, proofBaseID, checkerBuildID, axiomAndAssumptionInventory,
  toolchainAndSDKIDs, buildRecipeID, generatedCID, linkedInputs,
  executableSize, executableSHA256, codegenEvidenceKind, reviewSubjects
]

goalRow = [siteID, ruleKind, closedGoalID, proofDAGID, usedAssumptionIDs]
depEdge = [callerPkgID, calleePkgID, interfaceID, symbol, implementationCoreID]
```

The bundle supplies each referenced blob directly or through an offline content-addressed store. The source tree lists unique normalized relative paths and raw blob digests. Reject path traversal, symlinks and path collisions on the target filesystem. The build recipe includes exact tool invocations, environment allowlist, target ABI and deployment minimum, SDK and runtime identities, and link order. Record generated symbol identities and verify that the implementation linked at each call is the one whose contract was used.

Use domain-separated Ed25519 signatures for review and release endorsements. A review signs its subject from §9. A release endorsement signs the completed Ofuda digest and policy identity. A signature never covers itself. `Kamotsu.lock` may contain proof blob IDs. Neither the lock nor the executable embeds the resulting Ofuda digest. [Ed25519 specification](https://www.rfc-editor.org/rfc/rfc8032.html)

**An independent Torii performs these operations:**

1. Load the deployer’s trusted policy, approved tools, reviewer keys and revocation snapshot. A policy included by the publisher cannot grant itself authority.
2. Validate canonical encoding and all blobs. Resolve the entire locked source and specification graph. Regenerate typed Core, contracts, symbol bindings, effects, frames and VCs from source. Compare exact identities and exact coverage.
3. Replay every proof against its regenerated goal. Recompute assumption dependencies and check the signed review subjects.
4. Re-emit C and rebuild in a clean pinned target environment. Compare generated C, link inputs, executable length, and **every byte of the final Mach-O**, including its ad hoc signature. Check the artifact presented for deployment against that same digest.
5. Return a decision for `(OfudaID, executableSHA256, policyID)`. An auditor without the native environment can report successful **source-proof replay**. Full bootstrap deployment acceptance requires the binary check too.

I would give the outline’s `[verification]` keys these exact v0.1 meanings. The defaults are the accepted values below. Unknown keys, values, and requested unsupported guarantees fail closed.

| Key | Bootstrap semantics |
|---|---|
| `memory_safety = "required"` | Mandatory ownership, initialization, extent, bounds, and frame checks for all admitted Core. Downgrade rejected. |
| `arithmetic_safety = "required"` | Mandatory §4 definedness and range VCs. Explicit wrapping remains legal. Downgrade rejected. |
| `functional_correctness = "required"` | Every public item has a sealed reviewed contract, checked implementation, and §9 evidence. Every private contract used modularly must also have a checked body. |
| `concurrency_safety = "required"` | Establish race freedom by exclusion of concurrency. Check the entire closure has one language thread, no shared mutable globals, callbacks, foreign writers, or thread primitives. Record `sequential-only` as the evidence. |
| `verified_dependencies = true` | Resolve and recheck the complete locked transitive package and proof closure. Reject `false`. Platform runtime components are listed explicitly in the native TCB. |
| `verified_codegen = false` | Permit `codegenEvidenceKind = trusted-native-rebuild`. `true` requires a checked semantic-preservation proof through the delivered machine artifact and **fails on every v0.1 native build**. |
| `allow_unproven_assumptions = false` | Require an empty set of discretionary package assumptions across the closure. The pinned foundational basis, caller preconditions, environment, and native TCB remain visible. Reject `true` in v0.1. |

The outline’s sample manifest therefore fails as written on `verified_codegen = true`, even if all 1,842 VCs pass. Requirements from a dependency or the deployer can strengthen the effective policy. A parent package cannot disable a stronger requirement.

## 11. Determinism

Separate **finding evidence** from **checking a release**.

- `kamotsu prove` may use tactics, time-limited search or Omoikane. It materializes closed proof DAGs. After checking them it can update the proof section of the lock. Two different valid proofs may have different IDs.
- `kamotsu build --release --locked` consumes exactly the pinned evidence. Release and gate replay have no network, AI, SAT search, proof regeneration, or dependency resolution by version range. Missing artifacts produce an incomplete build.
- Key a VC by its canonical closed proposition, semantic package inputs, rule version, logic base, target profile, and relevant assumptions. Key the witness separately by its bytes. The **semantic** dependency-lock projection used to derive VC IDs excludes proof IDs, preventing a hash cycle. A cache hit supplies bytes to check.
- Define deterministic limits on input bytes, DAG nodes, binder depth, proof counts and search fuel where applicable. Pin versions, traversal order and checker configuration. A host timeout or out-of-memory condition yields **inconclusive** and denies release. It supplies no evidence of falsity. Wall-clock duration is outside certificate identity.
- Pin native tool and SDK contents, paths visible to tools, environment, basename, deployment target, link order, and flags. Use reproducible linker mode, stable input ordering, no embedded build time or host paths, and a fixed signing recipe. A later timestamped signature or binary edit creates a new artifact identity. Never erase differing bytes to make a rebuild appear equal.

## 12. Compilation backend

**Emit restricted C11 from the same typed Core consumed by Ukehi, and use Apple clang for one `arm64-apple-macos` target.** This fits the installed Rust 1.94 bootstrap without requiring an LLVM development installation. Cranelift would add a backend dependency while leaving the semantic-preservation problem intact. A bespoke native emitter would put instruction selection and the ABI ahead of the proof language.

Keep the emitter small enough to inspect:

- Sequence operations into temporaries in Makoto evaluation order. Lower short circuit and branching explicitly. Avoid relying on C argument evaluation order.
- Represent words with fixed-width unsigned storage where practical. Implement signed interpretation, signed division, and sign-extending shifts through audited helpers with defined behavior on their specified domains. Account for C integer promotions, particularly `uint16_t * uint16_t` promoted to signed `int`. Never emit a signed left shift of a negative operand.
- Use structs for owned arrays and tagged options, with a sentinel representation for the zero-length array. Pass slices internally as a base and length. Preserve alignment and object extent. Exclude reads of padding or inactive payloads and unchecked foreign aliases.
- Generate one closed translation unit in stable order for the package closure. Check target widths and layout assumptions at C compile time. Inspect the linked symbol/import table against the permitted runtime and entry adapter.

Realistic v0.1 validation consists of canonical Core-to-C regeneration, explicit layout checks, symbol checks, differential execution against the Core interpreter, boundary-value tests, sanitizer runs in testing, and independent byte rebuild. These can catch wrong code. Their evidence label remains `trusted-native-rebuild`.

For verified codegen, I would eventually lower Core to a small explicit control-flow IR and then to a limited AArch64 subset. Prove or validate each function’s instructions against its IR, including memory layout, calling convention, progress and faults. Validate final instruction bytes, relocations, entry adapter, and actual link image. This establishes a route to `verified_codegen = true` without first verifying all of clang or a general-purpose linker.

## 13. v0.1 scope and acceptance programs

**Ship one sequential, terminating, allocation-free language profile.**

| Area | Included |
|---|---|
| Executable types | `()`, `bool`, the words from §4, scalar word refinements, `[W; N]` for a word `W` and literal `0 ≤ N ≤ 65535`, and built-in `Option<W>`. Whole-root shared/exclusive parameters for scalars and word slices. |
| Statements | Initialized `let` and `let mut`, whole-value assignment, indexed word load/store, direct calls, `if/else`, exhaustive `match` on options, annotated `while`, `assert`, `unreachable`, and explicit `return`. Pure expression operands evaluate left to right. A call that borrows a root is a statement or a complete assignment/initializer RHS. |
| Structure | Named monomorphic functions, a statically resolved acyclic call graph, local path packages with content-locked identities, library exports, and executable `main() -> u8 !{}` through a fixed adapter. |
| Specifications | Preconditions, postconditions, frames, effects, `old`, immutable ghost snapshots, scalar refinements, mathematical integers/naturals, sequence reads and lengths, first-order quantifiers, acyclic predicates, loop invariants, one natural-valued variant, and checked auxiliary lemmas. |
| Excluded | Heap, strings, floats, arbitrary user ADTs, trait dispatch, user generics, recursion, closures, first-class references, mutable subslices, raw pointers, FFI, threads, async, exceptions, macros, build scripts, registry publication, and temporal logic. Each needs semantics or trust machinery beyond the acceptance suite. |

Deliver **Makotoc** in Rust 1.94 for parsing, typing, ownership, Core interpretation and C emission. **Ukehi** enumerates VCs and manages proof production. **Saniwa** replays proofs. **Kamotsu** locks the local graph and orchestrates builds. **Ofuda** is the portable evidence bundle. **Torii** is a separately invokable verifier. Omoikane is an optional external producer. A standalone linker, registry, repair agent, IDE and deployment service add nothing to the first demonstration of the theorem.

```text
kamotsu check                         # types, ownership, effects, spec definedness goals
kamotsu prove                         # produce, check and lock proof artifacts
kamotsu test                          # Core/native fixtures and rejection fixtures
kamotsu run                           # development execution
kamotsu build --release --locked      # executable plus Ofuda after release checks
saniwa check <goal-bundle> <proofs>    # independent proof replay
torii verify <ofuda> <binary> --policy <operator-policy>
```

Require these **six end-to-end programs**. Each ships with reviewed input cases, an executable harness, and a deliberate change that the gate must reject.

| Program | Required theorem | Rejection fixture |
|---|---|---|
| Binary search on `&[u32]` | `Some` gives an in-range match, `None` excludes every valid index, including for empty slices and duplicates. Prove midpoint safety and termination. | Replace `lo = mid + 1` with `lo = mid`. The strict-decrease VC fails. |
| Two-account transfer | For distinct exclusive balances, success applies exactly the debit and credit and conserves their mathematical sum. Insufficient funds or destination overflow returns failure and changes neither account. | Debit before the failure return, or pass the same balance twice. |
| Little-endian `u16` codec | `decode(encode(x)) = x`, and encoding after decoding preserves both bytes. Put codec and caller in separate locked local packages. | Swap byte positions in only the decoder, or substitute a different linked dependency. |
| In-place range fill | For a valid half-open range every selected element has the new word and every other element equals its entry snapshot. Include empty ranges and writes ending at `len`. | Extend the write by one element. Bounds or the frame postcondition fails. |
| Signed quotient/remainder | Return `None` in the two exceptional domains. Otherwise establish `x = q*y+r` in mathematical integers, `abs(r) < abs(y)`, and the dividend-sign rule. Use separate word-option entry points for quotient and remainder. | Drop the `MIN/-1` guard or use floor division on negative inputs. |
| Bit-mask toggle | Toggling the same mask twice restores every original bit. Establish the word-level identity using checked Std lemmas and exercise zero and all-ones masks. | Replace XOR with OR, or submit a proof depending on a fresh native-evaluation axiom. |

Also require gate-level rejection tests for a missing VC, proof of a different goal, changed spec helper under an old review, forbidden transitive assumption, and one changed executable byte. I checked the `u16` mathematical decomposition and the double-XOR Std lemma through Lean 4.30 stdin. These and the two search checks are **proof-fragment checks**. The six programs above are acceptance criteria for the proposed toolchain.

## 14. Biggest risks

1. **Proving an incomplete translation.** A missing fault edge, stale callee binding, or misinterpreted signed operation can yield a fully green certificate. Use one typed Core for interpretation, VC generation and emission. Make omission tests mandatory. Prioritize the kernel-checked `AllVCs → TotalCorrect` theorem over adding language features.
2. **Proof engineering costs outrun compiler engineering.** Binary search already needs a specific quantified fact at specific indices. Give each VC a stable source site, its path facts, and an explicit instantiation mechanism. Invest in a small checked arithmetic, sequence, and word library. Make all six programs replay with the AI and network disconnected.
3. **A verified package badge hides weak requirements or inherited trust.** A dependency can weaken a predicate; a build can link a different implementation; a signer can approve a meaningless contract. Bind the entire semantic interface and dependency closure, require independent review and concrete observations, and report native trust separately on every release.

## Disagreements I expect

- **Lean as Saniwa.** I favor a pinned existing kernel with restricted proof inputs. A bespoke kernel becomes attractive only if there is a concrete assurance or replay problem the Lean-based checker cannot meet.
- **Second-class loans.** I would give up returning `&mut` and borrowing two indexed elements to obtain a simple, inspectable frame rule in the first edition.
- **Strict bitvector evidence.** I would reject otherwise successful stock `bv_decide` proofs when they introduce native-evaluation axioms. This choice has an immediate proof-authoring cost.
- **Totality by default.** I would make the first infinite loop a future language extension. It forces the bootstrap to implement progress and loop rules correctly.
- **Checked `<<` and checked `as`.** I would make silent bit loss an explicitly named operation. Systems programmers accustomed to modular shifts and narrowing casts may prefer different defaults.
- **Reviewed interfaces as a release requirement.** I would allow unrestricted local experimentation and require signed, hash-bound public contracts for the functional release claim.
- **C and byte-for-byte rebuilds.** I would ship a native bootstrap that openly trusts clang and rejects `verified_codegen = true`. The first milestone worth defending is a third party checking exactly what was proved and exactly which executable was built.