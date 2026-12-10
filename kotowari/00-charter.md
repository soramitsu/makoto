# 00 — Charter

## 1. Purpose

Makoto is an **AI-first systems programming language** with native performance and manual
control over memory. Makoto is designed for AI agents to write programs, invariants and
proofs, including annotations that would be labor-intensive to maintain by hand. Humans
review the explicit specification that defines the program's obligations.

Rust makes memory safety a requirement of compilation. Makoto's compiler requires both
memory safety and conformance to an explicit specification. Compilation succeeds only
after static checks and independent acceptance of every mandatory proof obligation.

> **Finding a proof can be expensive and is untrusted. Checking a proof is deterministic
> and performed by a trusted kernel.**

Verified arithmetic and ownership also support automatic parallelization. The native
compiler identifies loops whose iterations read and write independent elements and
preserve their results under reordering. It can run eligible maps across macOS cores
when the input is large enough. Chapter 05 §7 describes the alias checks and scheduling
conditions.

AI-authored source, discovered invariants, proof search and repairs are untrusted inputs.
The trusted compiler components are listed in §4.

## 2. Goals and non-goals

Goals:

1. Performance and control comparable to Rust: no garbage collector, no mandatory runtime,
   predictable layout, zero-cost abstractions; proofs and specifications are erased.
2. Memory safety, arithmetic safety, fault freedom, termination, effect confinement and
   declared functional contracts are *proof obligations*, not conventions or optional tooling.
3. A small, explicit, shrinking trusted computing base (TCB), stated in every certificate.
4. Verification that is reproducible: the same sources, evidence and toolchain give the same
   verdict on every machine, with no dependence on wall-clock time, network or AI services.
5. A workflow in which AI agents produce code and proofs at scale while humans review a small,
   separately tracked, hash-sealed specification surface.

Non-goals:

- Proving properties nobody wrote down. Makoto proves conformance to specifications; it cannot
  establish that a specification says what its authors meant.
- Full automation. Undecidability is accepted; the answer to an unprovable obligation is more
  annotation or a better proof, never a silent waiver.
- Compatibility with Rust source or the Rust ABI.

## 3. The compiler guarantee

Checking, building and executing a Makoto program through the compiler require the same
source-level proof acceptance. It applies to the complete linked program. A release adds
an Ofuda for independent replay and artifact reproduction.

> **Guarantee G-Core (source level).** For every **package-defined function** `f` of a
> Makoto Core program accepted by the compiler or an independent verifier, for
> every well-formed entry frame satisfying `f`'s precondition, every admissible instantiation
> of `f`'s ghost parameters and every stream of byte or EOF responses, execution of `f`
> under the Core semantics:
>
> 1. terminates normally, by executing a `Return`. A console intrinsic takes the primitive
>    transition specified in ch. 01 §6.4. Output calls return unit. An input call
>    consumes one response and returns `Some(byte)` or `None`;
> 2. incurs no executable fault (no out-of-bounds access, checked-arithmetic or
>    checked-conversion failure, division by zero, invalid shift, reachable `unreachable`);
> 3. makes every assertion and every invariant true at its designated observation point;
> 4. changes caller-owned storage only within the referents of the call's `&mut` arguments,
>    and consumes input responses or extends the output trace only through effects in `f`'s
>    declared effect set, which lies within the program's granted capability set. The `io`
>    effect of a console intrinsic is charged to the invoking function;
> 5. returns a value and leaves final `&mut` referents that are well-formed at their types
>    and satisfy `f`'s postcondition.
>
> In particular this holds of the accepted entry point `main`, which has no precondition
> and no parameters, so every Core execution terminates without fault and its
> output trace is produced only by declared effects.
>
> This holds under the assumptions (L) that the selected proof kernel and logic are sound
> and (S) that the source-semantics components are correct. These components include the
> front end and its lowering to Core, the logic prelude, the translation of regenerated
> definitions and goals, and Ukehi's obligation rules, including the call-summary and
> induction rules of ch. 04 §2. The compiler and the verifier both enforce (A), an empty
> source assumption ledger.
>
> **Guarantee G-Native (artifact level).** The same conclusions hold of the generated
> executable under the additional assumptions (N) that its code
> generator, C compiler, linker, runtime, loader, operating system and processor preserve the
> observable behaviour of the Core program, and (E) the stated environment assumptions.
> An independently verified Ofuda binds this claim to a reproduced artifact by digest.

The **observable behaviour** of a binary is the bytes of its output stream and its outcome:
an exit status, or a fault at a site. A well-formed entry frame is one in which every
parameter value is well-formed at its type and every exclusive referent is disjoint from
every other argument (ch. 01 §4.3).

0.1 checks binaries and source libraries over their complete local dependency closure.
An accepted source library carries G-Core for its functions under their preconditions.
Its release publishes canonical Core and evidence. Every consuming binary discharges the
caller obligations again as part of its linked program. `makotoc emit-c --library` and
`--header` export public functions as C for external callers (ch. 05). Certifying a native
library ABI for those callers is future work.

The compiler establishes that the kernel accepted evidence for the entire regenerated goal
list and that the source assumption ledger is empty. Independent release verification also
reproduces the recorded artifact bytes. Specification adequacy is the responsibility of the
specification author. Claims about side channels, constant-time behaviour, performance or
stack sufficiency require additional models and proofs.

Makoto documentation and tool output MUST qualify correctness claims as *against the
program's specification, relative to the trusted base and assumptions*. A bootstrap build
reports native code as "generated" and identifies its trusted back end.

## 4. Trusted computing base and assurance stages

Every Ofuda names its **assurance stage**. A stage is defined by what is in the TCB.

| Component | S0 bootstrap | S1 foundational | S2 validated front end | S3 verified codegen | S4 self-hosted |
| --- | --- | --- | --- | --- | --- |
| Saniwa kernel and replay driver | trusted | trusted | trusted | trusted | trusted, itself verified |
| Logic prelude (meaning of spec vocabulary) | trusted | trusted | trusted | trusted | trusted |
| Elaboration of generated definitions and goals into the logic | trusted | trusted | reduced | reduced | reduced |
| Core semantics | implicit in Ukehi and the interpreter | trusted, formal, in the logic | trusted | trusted | trusted |
| Ukehi obligation generator | **trusted** | untrusted: `AllGoals → Correct(core, contract)` is proved in the logic and the final theorem mentions the program itself | untrusted | untrusted | untrusted |
| Front end: parse, resolve, type, ownership, effects, lowering to Core | **trusted** | **trusted** | reduced: translation validated against Core | reduced | untrusted (verified) |
| Back end: C emission, C compiler, linker, runtime | **trusted** | **trusted** | **trusted** | untrusted (translation validated or verified) | untrusted |
| Ofuda encoding, policy check, hashing | trusted | trusted | trusted | trusted | trusted, verified |
| Verifier host, OS, firmware, hardware | trusted | trusted | trusted | trusted | trusted |

Never trusted, at any stage: tactic automation, SMT solvers, Omoikane and any other AI system,
Naobi, proof scripts, the proof library and portfolio, evidence, proof caches, the registry
and its transport, formatter, linter, IDE.

The bootstrap toolchain of chapter 06 is **S0**. The 0.2 services profile of chapter 09 is
also **S0**, with a larger trusted base: the monomorphiser, closure conversion and drop
elaboration in the front end, Ukehi rules version 2, the intrinsic contracts of
`std::intrinsics`, and the concurrent host runtime (D-164, ch. 09 §3). Its Ofudas list the
intrinsics and runtime components they rely on. The stage of an Ofuda is that of the
implementation that produced it, and a verifier takes it from its own running implementation,
never from the certificate. Policies MAY demand a minimum stage; a policy that demands a stage
the toolchain cannot reach MUST fail rather than be approximated. The outline's
`verified_codegen = true` requires S3 and is unsatisfiable before then.

The kernel is pinned by build digest. A pinned kernel can have soundness defects that are
fixed upstream later; because the Ofuda names the exact kernel build, a verifier's policy can
refuse evidence checked only by a build it does not accept. The stock toolchain kernel is the
*bootstrap* kernel; accepting adversarial third-party evidence in production calls for an
audited kernel build.

### 4.1 Assumption ledger

Anything proved *from* rather than proved is an assumption. The **assumption ledger** of a
package lists every `axiom` item and every `assume` statement in its sources — each with its
identity, exact statement and span — whether or not it is used or reachable. An obligation is
conditional on the ledger (status `assumed`, ch. 04 §1.2) if its item, or any function or
lemma its item transitively calls, contains an `assume` or calls an `axiom`.

| Kind | Source construct | 0.1 |
| --- | --- | --- |
| `axiom` | `axiom` item: a proposition accepted without proof | available for proof diagnostics; refused by the compiler and verifier |
| `assume` | `assume` statement: a local fact accepted without proof | available for proof diagnostics; refused by the compiler and verifier |
| `trusted` | `trusted fn`: body not checked against its contract | future |
| `extern` | `extern fn`: a foreign symbol assumed to satisfy its contract and effects | future |
| `native` | proof steps accepted by running compiled code instead of kernel reduction | never accepted in 0.1 |

**Compiler and verifier acceptance require an empty ledger**, independent of reachability and of whether any
proof uses an entry. An assumption never becomes an axiom of the logic: it enters a goal only
as an explicit hypothesis of that goal (ch. 04 §2.12), so the kernel's own axiom set is the
same for every package.

### 4.2 Environment assumptions

Recorded by identifier in the Ofuda; a toolchain MUST list every one it relies on.

| Id | Statement |
| --- | --- |
| `E-HW` | The target hardware implements its ISA; memory is not corrupted externally |
| `E-OS` | The operating system and loader honour the platform ABI and do not kill the process |
| `E-STACK` | The stack is sufficient for the execution; exhaustion, if it happens, is fail-stop |
| `E-IO` | Writes to the output stream succeed, complete and preserve order |
| `E-CC` | (S0–S2) The C compiler, linker and C runtime preserve the semantics of the emitted C |
| `E-INPUT` | In programs that call `read_byte`, each requested external read completes and supplies a byte or reports clean EOF |
| `E-WORKSPACE` | In packages using `scratch_bytes`, the allocator supplies fresh storage for simultaneously live workspaces |

### 4.3 The producer sandbox

Evidence production elaborates proof scripts, which are untrusted programs. Nothing they
output is believed — Saniwa checks the exported term against a goal it selected itself — so
the sandbox is no part of what makes a verdict sound. It protects the *host* on which
evidence is produced, and its guarantee is stated here as exactly what it is.

In 0.1 a producer runs under a deny-by-default operating-system profile (macOS Seatbelt).
A producer process **cannot** open a network connection or listen; create, overwrite, append
to, delete or hard-link any file outside its scratch directory; read or list files outside
its allow-list; or create a process (other than re-executing its own image, inside the same
profile). Production **fails closed**: before any script text is elaborated, the producer
programs are started under the profile and must answer correctly; if the profile cannot be
applied — an unsupported host, a refusing outer sandbox, a loader that aborts under it — no
script runs and no evidence is produced.

The profile does **not** hide: the metadata of any path (existence, size, times, owner,
mode); the entry names of the root directory; the contents of its allow-list — the pinned
kernel distribution, the proof library, the verifier's import snapshot and the system
libraries; read-only system information (host name, OS version, hardware model). Whatever a
producer can read can leave the sandbox inside its outputs — as a literal in a proof term
that still replays, or in the residue of a failed attempt. It imposes **no** quota on disk,
memory, CPU or threads; the only hard bound is a host watchdog on each producer process
(ch. 04 §5). Running producers on hosts that hold secrets readable by the producer's
allow-list is therefore outside what 0.1 protects.

## 5. Component map

Names follow the outline, with corrections recorded in the decision log: **Torii is an Iroha
component and is not part of Makoto**, and the release gate is therefore not a separate named
tool but the `kamotsu verify` operation, which applies Kotowari policy to an Ofuda. A
deployment system — Iroha's Torii, for one — can demand an Ofuda and run that verification at
its own admission boundary.

| Name | Role | S0 trust |
| --- | --- | --- |
| **Makoto** 誠 | The language | — |
| **Kotowari** 理 | This specification; also the verification policy and its file `Kotowari.toml` | normative; policy check trusted |
| **Makotoc** | Compiler: front end, lowering to Core, mandatory proof replay, back end | trusted |
| **Shimenawa** 注連縄 | Ownership, loan, effect and capability checking; also the process sandbox for untrusted tools | trusted |
| **Ukehi** 誓約 | Generates proof obligations from Core and encodes them in the logic; drives proof production | generator trusted, production untrusted |
| **Saniwa** 審神者 | Proof kernel and replay driver | trusted |
| **Omoikane** 思兼 | AI proof and invariant synthesis | untrusted |
| **Naobi** 直毘 | AI repair of code and annotations | untrusted |
| **Ofuda** 御札 | Verification certificate | trusted format |
| **Kamotsu** 貨物 | Build tool and package manager; shares compiler acceptance and adds release packaging and independent verification | orchestration |
| **Harae** 祓 | Linter, including specification-quality lints | untrusted |
| **Misogi** 禊 | Formatter | untrusted |
| **Komainu** 狛犬 | Dependency, capability and assumption auditor | trusted for confinement |
| **Fumi** 文 | Documentation generator | untrusted |
| **Kagura** 神楽 | Debugger | untrusted |

The 0.1 package manager resolves version ranges from local registry snapshots. A hosted registry and a linker driver have pending names in the decision log.

## 6. Relationship to Kotodama, Norito, IVM and Iroha

Makoto is the general-purpose systems language; Kotodama remains the smart-contract language.
The logic prelude, the Saniwa evidence format and the Ofuda format are designed to be shared
by both, and Makoto's design follows the practice established by the Kotodama verification
work in the Iroha repository (chapter 07 records the correspondence). The first real workloads
are Iroha components with crisp specifications — Norito codecs (round-trip correctness), IVM
instruction semantics, transaction validation and ledger state transitions (conservation of
assets) — chosen because their correctness statements are short and commercially meaningful.
