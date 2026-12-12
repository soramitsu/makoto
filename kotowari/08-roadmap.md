# 08 — Roadmap

Ordered by what most reduces the risk of the project failing, not by what is most visible.
The three ways it is most likely to fail technically, and what addresses each:

1. **Proving an incomplete translation** — a certificate that is green over the wrong
   program. Addressed by one Core, omission tests, and above all by milestone **S1**.
2. **Proof effort outrunning compiler effort** — every loop needing a hand-written proof.
   Addressed by the portfolio, the first-order certificate route shared with Kotodama, a
   growing verified library, and a proof workflow built for AI producers.
3. **A verified badge hiding weak requirements or inherited trust.** Addressed by sealed
   interfaces, examples as non-vacuity evidence, verifier-side policy, and Ofudas that always
   name the trusted base.

| Milestone | Content |
| --- | --- |
| **0.1** | Chapter 06: the bootstrap, stage S0 |
| **0.2 — services** (pulled forward, D-164) | Chapter 09, stage S0: `u128`/`i128`, tuples, enums with payloads, `Result` and `?`, methods, `for`/`loop`/`break`/`continue`, element and subslice loans with proved disjointness; generics by monomorphisation, traits with laws, struct invariants and aggregate refinements, contracted function types and closures; `Box`, `Vec`, `String`, `Shared` with fallible allocation, static drops, linear handles, `partial fn`; the effects `alloc fs net time rand env thread` with trusted per-call intrinsic contracts; stackful tasks, closure-scoped mutexes, atomics; Linux host runtime; makoto-tokio, makoto-actix-web, makoto-serde-json |
| **0.3 — reach** | Library packages with a described, digest-bound ABI and an external-caller model (certifying the 0.2 C and Rust export route); the first-order certificate route (ch. 07 §4.2); reviewer identity management and provider invocation for the AI protocol (`kamotsu repair`) |
| **S1 — foundational** | The **0.2** Core and its semantics, tasks and the allocation oracle included, formalised in the logic; a kernel-checked theorem `AllGoals(core, contract) → Correct(core, contract)` for rules version 2; the final theorem of a package mentions the decoded Core program itself, so Ukehi leaves the TCB. This precedes every language extension after 0.2 (D-11 as amended by D-164) |
| **0.4 — abstraction II** | Generic code verified once with parametric goals; `dyn Trait`; associated types and constants; a verified core library beyond `std` |
| **0.5 — memory II** | Raw pointers with ghost permissions; first-class references with lifetimes, modelled by prophecies; returned `&mut`; iterators over borrowed data |
| **S2 — validated front end** | Surface-to-Core translation validated: the Core contract is re-derived from the sealed interface by an independent path; monomorphisation, closure conversion and drop elaboration included |
| **0.6 — concurrency II** | Lock-order obligations for blocking primitives (deadlock freedom of channels and joins), atomic invariants with ghost state for linearizability, relaxed orderings, task migration, scoped tasks |
| **S3 — verified code generation** | Per-artifact translation validation from Core to machine code (ch. 05 §7.2), following the precedent of Kotodama's Level 3; the 0.2 runtime's scheduler and context switch verified or validated |
| **Ecosystem** | Registry with Ofudas as first-class metadata and policy-aware resolution; Omoikane and Naobi providers; documentation generator; debugger; editor support |
| **Workloads** | Norito codecs, IVM instruction execution, transaction validation and ledger state transitions, proved against the existing Lean instruction models (ch. 07 §4.4); the Niue payment gateway services, ported kernel-first (D-198) |
| **S4 — self-hosting** | The toolchain rewritten in Makoto and verified; an independent verified kernel for Saniwa |

## Status (2026-12-12)

0.1 is implemented at S0 (chapter 06). The owner moved the services features ahead of S1
(D-164). They are specified as profile 0.2 (chapter 09 and the [0.2] sections of chapters
01 to 05 and appendices A1 and A3). Implementation is partial. The
[acceptance inventory](../docs/native-proof-tasks.md#services-profile-02)
separates source replay, native release and unsupported constructs. This order
keeps more of the translation trusted for longer. The
mitigations are a monomorphic Core with few new node kinds (D-165), the S2 soundness
fixtures, sanitizer and differential testing, and starting S1 on the 0.2 Core as soon as
chapter 03 §6 is frozen (Q-9).

### Immediate qualification priorities

1. Keep the fee package reproducible under the signed-review and ordinary release
   gates. Measure changes in proof attempts, failed checks and reviewed requirements
   alongside runtime ([repair workload](../scripts/check-contracts.py)).
2. Keep all 394 split goals closed, including the mutable-slice reassembly
   obligations. Extend the independent list proofs to the Rust matcher. Keep
   the overlap and incorrect-result controls.
3. Connect the ordered echo trace to the complete server once the closure and host
   rules are available. The frame interpreter test covers a component only.
4. Advance S1 against the actual generated obligations. Check progress against
   the [independent source audit](../docs/native-proof-soundness.md). The
   [linked-image proofs](../docs/arm64-qualification-inventory.md) have a separate
   domain and cannot raise a source certificate's stage.
