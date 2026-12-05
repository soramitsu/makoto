You are co-designing a new programming language with another senior language designer (who is drafting in parallel and will not see your answer until you finish). Work read-only: do not modify any files. Your entire deliverable is your final message.

Read `docs/origin/2026-12-01-outline.md` in this repository. It is the founder's rough outline for **Makoto (誠)**, a proof-first systems programming language meant to succeed Rust, with an ecosystem (Kamotsu package manager, Ukehi proof engine, Saniwa proof kernel, Omoikane AI prover, Ofuda certificates, Torii deployment gate, ...).

The goal of this round is to turn the outline into a specification precise enough that (a) it is honest about what is actually guaranteed, and (b) a team of engineers could implement a working v0.1 bootstrap toolchain from it. Give me your independent positions; do not hedge with surveys of options. Where you recommend something, say what you would reject and why.

Local facts that constrain v0.1: bootstrap compiler in Rust 1.94; Lean 4.30 is installed (core + Std only, no Mathlib); no Z3, cvc5 or LLVM installed; Apple clang is available. In a quick experiment `omega` and `bv_decide` work well, while `grind` failed to instantiate a quantified sortedness hypothesis `∀ i j, i ≤ j → f i ≤ f j` on its own.

Answer each of these, in order, with a concrete decision and a short justification:

1. **Guarantee statement.** Write the exact theorem-shaped sentence Makoto may truthfully claim for a release build, and enumerate the trusted computing base and assumption classes it is relative to. What claims in the outline are overreach and must be reworded?
2. **Proof architecture.** Should the trusted checker (Saniwa) be the Lean 4 kernel, an SMT solver with proof reconstruction, or a bespoke kernel? How do untrusted producers (tactics, SMT, AI) hand proofs to it? How is the soundness of VC generation itself handled — is Ukehi in the TCB, and what is the staged path to remove it (deep embedding of core semantics, verified WP, etc.)?
3. **Ownership model and `&mut` reasoning.** Rust-style borrows with lifetimes, second-class references / mutable value semantics, or something else? How are mutable borrows modelled in verification conditions (prophecies, in-out translation, backward functions, separation logic)? What subset is right for v0.1?
4. **Machine integers and arithmetic.** Semantics of `+ - * / % << >>` and casts, how overflow obligations are stated, and the encoding in the logic (bounded Int vs BitVec vs both).
5. **Panics, allocation failure, stack overflow, non-termination.** Which are obligations, which are effects, which are declared environmental assumptions?
6. **Specification language.** Modes (exec/spec/proof/ghost), mathematical types, quantifier syntax and trigger/instantiation story, `old`/final values, type invariants, refinement types, trait laws. Flag syntax in the outline that is ambiguous or unparseable and propose the fix.
7. **Unsafe / trusted boundary.** Concrete mechanism replacing `unsafe`: raw pointers with ghost permissions, `trusted` items, `extern` contracts, axioms — and how each is surfaced in the certificate and policy.
8. **Effects and capabilities.** Effect-set syntax in signatures, effect polymorphism, how `[capabilities]` in the manifest bounds a package and its dependencies, whether termination is an effect.
9. **The spec-triviality problem.** Mechanisms that stop an AI from proving code against a vacuous or self-serving specification: separation of `.spec.mkt`, hash-bound review attestations, vacuity checks, anything else that is actually enforceable.
10. **Certificate (Ofuda) and gate (Torii).** Exact contents, canonical encoding, what binds proof to binary, what an independent third party re-checks, reproducibility requirements, and the semantics of each `[verification]` key in the outline's manifest (several are currently undefined — define them or delete them).
11. **Determinism of verification.** How builds remain reproducible when proof search is probabilistic or time-limited (proof artifacts, caches, lockfile, deterministic resource limits).
12. **Compilation backend for v0.1 and the long-term verified-codegen path.** C emission + system compiler, Cranelift, LLVM, own backend; what translation validation is realistic.
13. **v0.1 scope.** The precise language subset (types, statements, spec features), toolchain components and CLI commands that should exist in the first working bootstrap, and 5–8 flagship example programs that must verify end-to-end. Be strict about what to exclude.
14. **Biggest risks.** The three most likely ways this project fails technically, and the design choice that mitigates each.

Finish with a list titled **Disagreements I expect** — the positions above where a reasonable co-designer would most likely choose differently, so we can resolve them quickly in the next round.

Be specific and technical. Prefer exact grammar fragments, rule statements and data layouts over prose. Length is not a concern; vagueness is.
