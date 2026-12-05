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
| **0.2 — reach** | Library packages with a described, digest-bound ABI and an external-caller model; local path dependencies with content-locked identities and closure-wide verification; the first-order certificate route (ch. 07 §4.2); enums with payloads, tuples, `Result`; methods; `for` over ranges; borrowing of elements and subslices with proved disjointness; verification of review attestations; provider invocation for the AI protocol (`kamotsu repair`) |
| **S1 — foundational** | Core and its semantics formalised in the logic; a kernel-checked theorem `AllGoals(core, contract) → Correct(core, contract)`; the final theorem of a package mentions the decoded Core program itself, so Ukehi leaves the TCB. This precedes every large language extension |
| **0.3 — abstraction** | Generics by monomorphisation; traits with laws that implementations must prove (`Ord` is a total order, or `binary_search<T: Ord>` cannot be stated); struct invariants; aggregate refinements; a verified core library |
| **0.4 — memory** | Heap allocation behind the `alloc` effect with fallible results; raw pointers with ghost permissions; first-class references with lifetimes, modelled by prophecies; `partial fn` |
| **S2 — validated front end** | Surface-to-Core translation validated: the Core contract is re-derived from the sealed interface by an independent path |
| **0.5 — concurrency** | Threads, `Send`/`Sync`-style confinement, lock-order obligations for deadlock freedom, atomic invariants with ghost state for linearizability |
| **S3 — verified code generation** | Per-artifact translation validation from Core to machine code (ch. 05 §7.2), following the precedent of Kotodama's Level 3 |
| **Ecosystem** | Registry with Ofudas as first-class metadata and policy-aware resolution; Omoikane and Naobi providers; documentation generator; debugger; editor support |
| **Workloads** | Norito codecs, IVM instruction execution, transaction validation and ledger state transitions, proved against the existing Lean instruction models (ch. 07 §4.4) |
| **S4 — self-hosting** | The toolchain rewritten in Makoto and verified; an independent verified kernel for Saniwa |
