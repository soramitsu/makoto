# Kotowari（理）— The Makoto Language Specification

*Truth, by construction.*

Kotowari is the normative specification of the Makoto language and its toolchain. It refines
the founding outline in [`docs/origin/2026-12-01-outline.md`](../docs/origin/2026-12-01-outline.md).

| Chapter | Contents |
| --- | --- |
| [00 — Charter](00-charter.md) | Goals, the compiler guarantee, trusted computing base, assurance stages, component map |
| [01 — Language](01-language.md) | Lexical structure, grammar, types, ownership, effects, dynamic semantics |
| [02 — Specification and proof](02-specification.md) | Modes, contracts, quantifiers, well-definedness, refinements, lemmas, the trusted boundary, sealed interfaces, examples |
| [03 — Makoto Core](03-core.md) | The single typed intermediate language, its well-formedness and its semantics |
| [04 — Verification](04-verification.md) | Obligations and canonical goals, rules, the logic, Saniwa, evidence, determinism, the AI protocol |
| [05 — Toolchain](05-toolchain.md) | Pipeline, Kamotsu, manifest, policy, Ofuda, independent verification, back end |
| [06 — Bootstrap 0.1](06-bootstrap.md) | Exact scope of the first working toolchain, acceptance suite, definition of done |
| [07 — Shared infrastructure with Kotodama](07-kotodama.md) | Correspondence with the Kotodama verification work and the convergence plan |
| [08 — Roadmap](08-roadmap.md) | From bootstrap to a verified, self-hosted toolchain |
| [09 — Services profile 0.2](09-services.md) | Scope, trusted base, acceptance suite and definition of done of the 0.2 services profile |
| [A1 — Logic encoding](A1-logic-encoding.md) | Carriers, well-formedness, operator encodings, name encoding, shapes of generated definitions and goals |
| [A2 — Evidence, replay and proof scripts](A2-evidence.md) | The evidence wire format, the replay algorithm and its limits, proof-script files |
| [A3 — Native linear evidence](A3-native-linear.md) | The native proof profile, its checked arithmetic witnesses, limits and trusted components |
| [Decisions](DECISIONS.md) | Decision log with rationale, departures from the outline, open questions |

## Conventions

- **MUST**, **MUST NOT**, **SHOULD**, **MAY** are used as in RFC 2119.
- A section marked **[0.1]** is in scope for the bootstrap toolchain. A section marked
  **[future]** is part of the language design but out of scope for 0.1; a 0.1 implementation
  MUST reject programs that use it with a clear "not supported in 0.1" diagnostic rather than
  accept them with weaker checking.
- A section marked **[0.2]** belongs to the services profile of chapter 09. A 0.1
  implementation rejects it. A 0.2 implementation implements it and rejects what chapter 09
  §1 excludes, with "not supported in 0.2" diagnostics. A [future] feature that a [0.2]
  section adds is governed by that section.
- Grammar is EBNF: `x?` optional, `x*` repetition, `x+` one or more, `'tok'` literal token.
- "The kernel" means the proof checker of the selected profile.
- The appendices are normative.

## Status

Draft 0.1, with the 0.2 services profile drafted (chapter 09). Nothing here is stable.
