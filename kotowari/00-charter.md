# 00 — Charter

## 1. Purpose

Makoto is a systems programming language with native performance and manual control over
memory, in which **a release artifact cannot be produced unless every mandatory proof
obligation of the program has been accepted by an independent proof kernel**.

Rust made memory safety a requirement of compilation. Makoto makes *proven conformance to an
explicit specification* a requirement of release, and is designed for a world in which most
code and most proofs are written by AI systems that are not trusted.

The design rests on one asymmetry:

> **Finding a proof may be probabilistic, expensive and untrusted. Checking a proof is
> deterministic, cheap and performed by a small trusted kernel.**

Everything creative — code generation, invariant discovery, proof search, repair — sits on the
untrusted side. Only checking sits on the trusted side.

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

## 3. The release guarantee

The outline's slogan "if it compiles, it has been mathematically proven to satisfy its
specification" is shorthand, and as literally stated it is false: checking (`kamotsu check`)
succeeds before any proof, and a proof is only ever relative to trusted components. The claim
Makoto makes has two layers and nothing stronger.

> **Guarantee G-Core (source level).** Let *O* be a release Ofuda accepted by an independent
> verification. For every **package-defined function** `f` of the certified Makoto Core
> program, every well-formed entry frame, every admissible instantiation of `f`'s ghost
> parameters and every input satisfying `f`'s precondition, execution of `f` under the Core
> semantics:
>
> 1. terminates normally, by executing a `Return`. A console intrinsic invoked during such
>    an execution takes the primitive transition specified in ch. 01 §6.4 on the validated
>    call operands — the literal bytes of `print_str` included — and returns unit; the
>    frame, output and termination guarantees below include every such transition;
> 2. incurs no executable fault (no out-of-bounds access, checked-arithmetic or
>    checked-conversion failure, division by zero, invalid shift, reachable `unreachable`);
> 3. makes every assertion and every invariant true at its designated observation point;
> 4. changes caller-owned storage only within the referents of the call's `&mut` arguments,
>    and extends the output trace only through effects in `f`'s declared effect set, which
>    lies within the certified capability set — the `io` effect of a console intrinsic is
>    charged to the function that invokes it, never to the intrinsic's own record;
> 5. returns a value and leaves final `&mut` referents that are well-formed at their types
>    and satisfy `f`'s postcondition.
>
> In particular this holds of the certified entry point `main`, which has no precondition
> and no parameters, so every execution of the program terminates without fault and its
> output trace is produced only by declared effects.
>
> This holds **assuming** (L) the proof kernel and logic named in *O* are sound; (S) the
> source-semantics components named in *O* are correct: the front end and its lowering to
> Core, the logic prelude, the elaboration of generated definitions and goals into the logic,
> and Ukehi's obligation rules, including the call-summary and induction rules of ch. 04 §2
> under which the proved goals jointly imply the statement above; and (A) the assumption
> ledger of *O* is empty, as every release requires.
>
> **Guarantee G-Native (artifact level).** The same conclusions hold of the executable whose
> digest is recorded in *O*, under the additional assumptions (N) that the recorded code
> generator, C compiler, linker, runtime, loader, operating system and processor preserve the
> observable behaviour of the Core program, and (E) the environment assumptions named in *O*.

The **observable behaviour** of a binary is the bytes of its output stream and its outcome:
an exit status, or a fault at a site. A well-formed entry frame is one in which every
parameter value is well-formed at its type and every exclusive referent is disjoint from
every other argument (ch. 01 §4.3).

0.1 certifies binaries and source libraries over their complete local dependency closure.
A source library publishes canonical Core and carries G-Core for its functions under
their preconditions. Every consuming binary discharges the caller obligations again as
part of its linked program. Exporting a native library ABI to external callers is future work.

**What verification literally establishes**, with no assumptions beyond the verifier's own
host: the kernel accepted proof terms at exactly the regenerated goal propositions, the goal
list is exactly the list the verifier regenerated from the sources (none missing, none
extra), the assumption ledger is empty, and a rebuild reproduced the recorded artifact bytes.
Everything else in G follows from that only through (L), (S), (A), (N), (E).

**What G does not claim**: that the specification is adequate; that trusted components are
bug-free; that hardware is fault-free; liveness of non-terminating programs; absence of side
channels, constant-time behaviour, performance bounds or stack sufficiency. Each of those
needs its own model and its own theorem.

A sentence of the form "Makoto proves the program correct" MUST NOT appear in Makoto
documentation or tool output without the qualifier *against its specification, relative to the
trusted base and assumptions in its Ofuda*. Tool output MUST NOT describe trusted steps as
verified: a bootstrap build reports native code as "generated", never "validated".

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

The bootstrap toolchain of chapter 06 is **S0**. The stage of an Ofuda is that of the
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
| `axiom` | `axiom` item: a proposition accepted without proof | accepted by `prove`; refused by release |
| `assume` | `assume` statement: a local fact accepted without proof | accepted by `prove`; refused by release |
| `trusted` | `trusted fn`: body not checked against its contract | future |
| `extern` | `extern fn`: a foreign symbol assumed to satisfy its contract and effects | future |
| `native` | proof steps accepted by running compiled code instead of kernel reduction | never accepted in 0.1 |

**A release requires the ledger to be empty**, independent of reachability and of whether any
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
| **Makotoc** | Compiler: front end, lowering to Core, back end | trusted |
| **Shimenawa** 注連縄 | Ownership, loan, effect and capability checking; also the process sandbox for untrusted tools | trusted |
| **Ukehi** 誓約 | Generates proof obligations from Core and encodes them in the logic; drives proof production | generator trusted, production untrusted |
| **Saniwa** 審神者 | Proof kernel and replay driver | trusted |
| **Omoikane** 思兼 | AI proof and invariant synthesis | untrusted |
| **Naobi** 直毘 | AI repair of code and annotations | untrusted |
| **Ofuda** 御札 | Verification certificate | trusted format |
| **Kamotsu** 貨物 | Build tool and package manager; the developer's single entry point; hosts the release gate | orchestration |
| **Harae** 祓 | Linter, including specification-quality lints | untrusted |
| **Misogi** 禊 | Formatter | untrusted |
| **Komainu** 狛犬 | Dependency, capability and assumption auditor | trusted for confinement |
| **Fumi** 文 | Documentation generator | untrusted |
| **Kagura** 神楽 | Debugger | untrusted |

Linker driver, registry: see the decision log for naming; neither exists in 0.1.

## 6. Relationship to Kotodama, Norito, IVM and Iroha

Makoto is the general-purpose systems language; Kotodama remains the smart-contract language.
The logic prelude, the Saniwa evidence format and the Ofuda format are designed to be shared
by both, and Makoto's design follows the practice established by the Kotodama verification
work in the Iroha repository (chapter 07 records the correspondence). The first real workloads
are Iroha components with crisp specifications — Norito codecs (round-trip correctness), IVM
instruction semantics, transaction validation and ledger state transitions (conservation of
assets) — chosen because their correctness statements are short and commercially meaningful.
