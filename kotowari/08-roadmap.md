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

## Development status on 30 December 2026

The [qualification record](../docs/native-proof-tasks.md#self-hosted-qualification-on-30-december-2026)
identifies the compiler, comparison inputs and reproduction commands.
Keep the [retirement inventory](../docs/rust-retirement.md) and the
[bootstrap instructions](../toolchain/README.md) together when switching
a caller. Each row below records a partial result.

| Workstream | Measured result | Remaining qualification |
| --- | --- | --- |
| 0.2, S1 and S2 | The self-hosted verifier replayed 651 obligations across seven fixtures. All 8,672 earlier reference rows across four groups matched. Both signed regressions passed. The combined independent replay reached Amount after SHA2, Norito, Router and Sorted. | Complete the 28-package run, kernel checks and changed-input controls. Review each proposed reader change and repeat the translation checks on the final export. |
| Profiles, 0.3 and ecosystem | With Lean hidden, two historical builds each repeated 116 checks including 56 explicit unavailable-profile refusals and twelve lock or item failures. | Preserve the requested profile through the self-hosted driver. Repeat provider, installation, policy and publication checks. |
| 0.4 and 0.5 | A separate Makoto binder resolved six nominal trait members on the Learn inputs. Both builds rejected 24 changed streams. | Lower generic calls, borrowed and mutable receivers and proof members. Check the full streams with their contracts and replay the memory and ownership work on the same compiler. |
| 0.6 and S3 | The isolated host runtime run passed 42 cases. Three scheduling streams matched 424,130 lines. | Review the separate path-handling change, repeat the full matrix and establish scheduler and machine-code correspondence. The scheduling model remains abstract. |
| Workloads | Four positive Boolean-slice streams translated and 47 changed inputs were refused on the proposed compiler. | Exercise the real Iroha transitions, old balances, accounting, writer and backend controls. The historical Niue writer still has 266 unresolved differences. Preserve the distinction between a reconstructed model and authentic sources. |
| S4 | Two compiler generations matched. The locked package driver reproduced the seed. | Run the standalone distribution on one immutable export. Extend source proofs for the three pinned libraries and check release policy. |
| Learn | The 161 existing Makoto files matched the recovered code. The proposed additions restore 3,717 sources and manifests. Nine direct cases matched across three earlier implementations, including all 23 trials. Both new projection builds reproduced the edited inputs and rejected 17 bad cases each. | The isolated Bit comparison matched 20,736 pairs. Both full Learn streams still stop at traits. Requalify all command modes, library tests and performance after lowering succeeds. Requalify the proposed emitter. |
| Scientific examples | Replaying 45,760 rows preserved the adverse findings. Ten-unit mean coverage was 97.3301811225316% against the 97% ceiling. The reserved steep-binomial case reached 93.8325%. | Preserve both gates. Evaluate changes on independent designs, including numerical failure rates and interval width. |
| Kasumi | Both native modes exercised the 2,057-case cancellation driver, 1,540 synthetic preparations and 66,049 seek positions. | Check the real caller, accounting, routing and low-credit behavior. Finish the frozen campaigns before comparing timings on an idle host. |

The [cursor translation](../docs/native-proof-tasks.md#shared-cursor-decisions-in-norito)
replayed all 911 earlier records. Four new decisions bring the
combined Norito example to 76 and the ordered corpus to 915.
The two overlapping unsigned examples rebuilt byte for byte.
Full SHA-2, SIMD UTF-8 and Norito release gates remain open.

The source translator must resolve a model in the declaration that
contains the reference. Word/9 incorrectly accepted a false exported
contract when a proof-local model shared the imported name. The
word/10 repair passed seven positive and eight negative binding cases.
The word/11 translation also requires a previously proved local callee
and the same recursive model in the caller. Keep all experimental
profiles out of production pending independent review.

The [compiler proposal](../toolchain/src/compiler.mkt) supports signed
vectors, owned errors and moving an active match field. Two concrete
receiver types implement one imported trait. Table and Always exercise
their original measure bodies with a specialized helper. Both compiler
modes passed the [receiver checks](../toolchain/scalar-traits-test.sh),
including the separate error paths. The full Bit and general programs
still need generic dispatch and broader trait support. All twelve
comparisons of the earlier full inputs retained their rejection
diagnostics. Seven wide teachers
on an earlier command build matched across three engines and both
strategies on 217,074 ordered predictions. The first five Bit cases
made 62,392 additional calls against a historical total of 62,397.
The differing probe schedules first diverged at query 372 in two
teachers. Their counts changed by +27 and −32. On the latest schedule,
two independent frozen reference builds agreed on 61,713 calls for
these five teachers and 29,082 for the next two using 128 training
rows. The corresponding Feedback totals were 7,216 and 3,292. Keep
these results separate from the 64-row benchmark and from evidence
of parity with interpreted and native Makoto.

A shared comparator now accepts one indexed operand on either side.
The [record tests](../toolchain/scalar-traits-test.sh) include 20,739
pairs, 18,705 searches on duplicate keys, nine gap and empty queries
and five high-bit or endpoint pairs. A missing membership comparison
must fail even if the lower bound is in range. Generic provider calls,
nested index expressions and the associated proof blocks remain open.

Both selector versions agreed with a 54,121-case oracle. On the actual
42-name and 97-name inputs, median retired instructions fell by about
90% and 96% respectively. The larger 2,048-name inputs used more memory.
These measurements used repeated standalone selections on a loaded
host. Complete all three command modes on one candidate before release.

The EPS proposal preserves positive line widths and dash lengths.
Both projected builds passed 1,310,740 precision checks each. Another
change corrects the ASCII85 line limit. On 4,962 focused cases per
build it removed all 30 failures. The contour and boundary images had
no pixel differences. The test used a buffer adapter. Complete writer
translation still requires floating-point operations.

A separate Makoto decimal reader matched the binary64 result for
all 501 distinct spellings used by the eight writer streams, plus 26
additional cases. The two builds agreed on 17,466 occurrences. The
exact midpoint suite exercised 192 cases at 48 boundaries, including
subnormal, zero, carry and overflow cases. These are conversion
tests. A limited compiler extension permits signed finite literal
returns and explicit bit observations. Both modes returned 716 exact
encodings and the validator accepted the same corpus. All three tools
rejected 61 unsupported, malformed or overflowing examples. The
combined build passed the [number tests](../toolchain/number-test.sh).
Complete floating-point arithmetic, full source proofs and regenerating
the gallery remain open.

A separate approximation study improved expected coverage at slope 32
in a Gaussian calculation while increasing width and worsening the
interval score at slope zero. The recorded binomial observations remain
unchanged. For paired outcomes, substituting the conditional exact null
test for the specified score membership would change the interval
definition and increase mean coverage at ten pairs.

Even moving every paired endpoint inward by 0.001 leaves at least
97.306946% mean coverage. At most 112,599 of 120,000 steep-binomial
outcomes lie in the span of the two intervals. Reaching 95% requires
at least 1,401 more inclusions outside that span. Keep both gates
unchanged and qualify any alternative independently.

The private integration on
`03bd3231d7c367be58a794fdef06ecb31a7cc43d9cf9ad17bb20f95813aafb12`
uses the source patch with SHA-256
`5739a8abe9856a34f0d1752a8bf703521acc85f80770aff641b723cd6e893f21`.
A fresh replay verified 189 original files and 4,027 resulting paths,
including 149 compiler and proof paths. The complete frozen build
input has 6,913 files. It includes signed reserved writes, typed
floating locals, indexed record comparisons and the word/14 checker.
Successive generations produced identical C and executable bytes.
The package driver rebuilt itself byte for byte and its locked
build reproduced the seed C. Standalone qualification remains open.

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
