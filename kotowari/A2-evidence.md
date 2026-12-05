# Appendix A2 — Evidence, replay and proof scripts

Normative. This appendix fixes what chapter 04 §4–§5 leaves to an appendix: the evidence
wire format, the replay algorithm, its limits, and the syntax of proof-script files. It
defines replay profile **`saniwa/0.1`** over the pinned Lean 4.30.0 kernel.
The Ofuda identifies the profile used for all its obligations. New packages select
`makoto-linear/3`, which checks arithmetic witnesses against regenerated Ukehi
goals. Its evidence format, trusted normalization and recursive definition
admission are specified separately. [Appendix A3](A3-native-linear.md)

## 1. Roles

| Object | Written by | Trusted? | Read by |
| --- | --- | --- | --- |
| proof script (`proofs/…`) | package authors, AI producers | no | producers only, in the sandbox |
| evidence (this format) | the exporter, or anyone | no — hostile input | Saniwa |
| base (kernel library, prelude, termination support, definitions, goals) | the verifier, from the pinned toolchain and the sources | yes | Saniwa |

Evidence contains kernel-level terms only. Nothing in it is executed, and nothing in it
chooses what is proved: Saniwa takes the goal from the base.

## 2. Encoding and envelope

An evidence object is one Makoto canonical JSON value (ch. 05 §6.1) with exactly these
members; any other member is a rejection. Its digest has kind `evidence` over its canonical
bytes. (A binary encoding may replace JSON under a new format version; the structure below
is what such an encoding would carry.)

```jsonc
{
  "evidence": 1,                         // format version
  "profile": "saniwa/0.1",
  "base": "sha256:…",                    // base digest (appendix A1 §9) this was produced for
  "goal": { "id": "search::binary_search#s9.bounds.1", "digest": "sha256:…" },
  "names":  [ … ],                       // §3.1
  "levels": [ … ],                       // §3.2
  "exprs":  [ … ],                       // §3.3
  "decls":  [ … ],                       // §4
  "proof":  1234                         // index into exprs: the proof term
}
```

**Envelope binding.** Saniwa rejects the object unless `evidence` is a version it
implements, `profile` is its own profile, `base` equals the **base digest** of the base it
built — over the kernel build (the tool-domain digest of the installed distribution's file
inventory, not the release-archive checksum; appendix A1 §9), the termination-support
modules, the prelude, the definitions
and the complete ordered list of `[id, goal digest]` pairs (appendix A1 §9), so that a
change to *any* goal of the package, not only the selected one, is a different base —
`goal.id` is the goal it was asked to check, and `goal.digest` equals the digest of that
goal as it regenerated it. An individual goal digest does not include the base digest. The envelope prevents
confusion; it is not what makes a proof valid — a term that does not prove the requested
goal is rejected by the kernel whatever its envelope says.

**Bundle.** The evidence that accompanies an Ofuda is, in 0.1, a directory
`<name>.evidence/` containing one regular file per distinct selected evidence object, named
by the 64 lower-case hex digits of its digest. A verifier checks each file's canonical bytes
against the digest that names it before using it.

## 3. Tables

All references are zero-based indices. **Every reference inside entry *i* of a table to the
same table is less than *i***, so each table is a DAG in topological order and can be
decoded without recursion. Every entry of every table, and every declaration, MUST be
reachable from `proof` (§6 step 3).

### 3.1 Names

| Entry | Meaning |
| --- | --- |
| `["a"]` | the anonymous name. `names[0]` MUST be this entry, and no other entry may be |
| `["s", parent, text]` | `parent` extended by the string component `text` |
| `["n", parent, k]` | `parent` extended by the numeric component `k`, an integer in `0 ..= 4294967295` |

Names are structural: a name is never parsed from, or compared by, its printed spelling.

### 3.2 Universe levels

| Entry | Meaning |
| --- | --- |
| `["z"]` | zero |
| `["s", l]` | successor |
| `["m", l₁, l₂]` | max |
| `["i", l₁, l₂]` | imax |
| `["p", name]` | a universe parameter of the enclosing declaration |

There is no encoding of level metavariables.

### 3.3 Expressions

| Entry | Meaning |
| --- | --- |
| `["b", n]` | bound variable with de Bruijn index `n` |
| `["u", level]` | sort |
| `["c", name, [levels…]]` | a constant of the **base**, with its ordered universe arguments |
| `["x", d, [levels…]]` | the auxiliary declaration `decls[d]` of this evidence, with its universe arguments |
| `["a", f, arg]` | application |
| `["l", name, type, body]` | lambda; `name` is the binder name |
| `["p", name, type, body]` | dependent function type |
| `["z", name, type, value, body]` | let |
| `["n", "digits"]` | natural-number literal: decimal digits, no leading zero unless the literal is `0` |
| `["t", "text"]` | string literal |
| `["j", name, k, e]` | projection of field `k` (zero-based) of the structure `name` from `e` |

Not representable, and therefore rejected by construction: free variables, metavariables,
metadata annotations. An exporter strips metadata recursively before encoding.

Binder information (implicit, instance, …) is not encoded: it has no effect on type
checking, and replay uses the default. Binder names are kept. A let is replayed as a
dependent let. Literal types (`Nat`, `String`) are those of the base.

**Constants and auxiliaries are different node kinds.** A `c` node can only name something
that already exists in the verifier's base; an `x` node can only name an earlier declaration
of the same evidence. Evidence cannot introduce a name, so it cannot shadow or collide with
anything.

## 4. Declarations and the proof

`decls` is an ordered list. Each element is an object with exactly these members:

| Kind | Members |
| --- | --- |
| definition | `"k": "def"`, `"lp": [names…]`, `"ty": e`, `"val": e`, `"hint": h` |
| theorem | `"k": "thm"`, `"lp": [names…]`, `"ty": e`, `"val": e` |

- `lp` are the universe parameter names, distinct, in order. Every `["p", name]` level
  reachable from `ty` or `val` MUST name one of them.
- `h` is the reducibility hint: `["a"]` (abbreviation), `["o"]` (opaque hint), or
  `["r", height]` with `height` in `0 ..= 4294967295`. Hints steer the kernel's unfolding
  order and are replayed as given; they cannot make an ill-typed term check.
- `ty` and `val` MUST be closed: no bound variable escapes its binders. Closedness and the
  use of universe parameters are checked separately at each declaration root — `ty` and
  `val` of each declaration, against that declaration's `lp` — and at `proof`.
- An `x` node reachable from `decls[k]` MUST refer to an index less than `k`.

There is no kind for axioms, inductive types, constructors, recursors, quotients, opaque
declarations, mutual blocks, or unsafe or partial definitions. A proof that needs one of
them beyond the base is not expressible; in particular a proof that needs a new inductive
type is unsupported.

`proof` is a closed expression with no universe parameters.

## 5. Limits of profile `saniwa/0.1`

Checked on the encoded input before any table is materialized, and during decoding before
any allocation proportional to a declared size.

| Quantity | Limit |
| --- | --- |
| evidence object, bytes | 134 217 728 |
| `names` entries | 262 144 |
| name component text, bytes | 1 024 |
| `levels` entries | 262 144 |
| `exprs` entries | 2 097 152 |
| `decls` entries | 16 384 |
| universe parameters per declaration; universe arguments per constant | 32 |
| binder nesting depth of any expression | 4 096 |
| height of the expression DAG | 16 384 |
| natural literal, digits | 4 096 |
| string literal, bytes | 65 536 |
| kernel work per checked admission | `min(200 000 000, ⌊2 000 000 000 / m⌋)` native interrupt checks, `m = decls.size + 1` |

The limits are mutually consistent: an `exprs` table at its limit, with every entry at its
longest (a `let` node with four seven-digit references, 41 bytes with its separator), is
under 86 MiB and fits the object limit together with the other tables at typical sizes; the
byte limit is the one that binds when several tables are large at once. The height of the
DAG counts a leaf as 1 and is computed over the shared DAG, without expanding it to a tree;
binder depth increases only in the body of a binder.

**Kernel work.** The pinned kernel exposes no count of the work an admission consumed, so a
budget cannot be pooled across admissions. Instead each checked admission — every auxiliary
declaration and the final theorem, `m` in all — runs synchronously on a **fresh dedicated
native worker** with no earlier kernel work, no cancellation token, and a non-zero ceiling
of `min(200 000 000, ⌊2 000 000 000 / m⌋)` of the kernel's native interrupt checks. Only
the checked environment is carried forward. The partition is deliberate: it bounds the total
at two billion checks and can exhaust a single admission earlier than a shared pool would.
Kernel work is deterministic for a given kernel build.

Exceeding a structural limit is a **rejection**. Exhausting kernel work, host memory or host
stack during checking is **inconclusive**.

## 6. Replay

For one goal, in this order. Every step that fails ends the replay with the stated outcome.
The goal is selected by its obligation id; its constant is `MakotoPkg.Goals.G<n>`, `n` being
the id's 1-based position in the goal list the verifier regenerated together with the
generated text — the generated modules themselves carry no ids.

1. **Decode.** Parse as canonical JSON; check members, tags, arities and the limits of §5.
   → rejected.
2. **Bind.** Check the envelope (§2). → rejected.
3. **Validate structure.** Backward references only. **Reachability starts at `proof`
   alone**: follow expression, level and name references, and follow each `x` node to its
   declaration's ordered universe parameters, type and value; every declaration and every
   table entry left unmarked is a rejection — evidence carries nothing the proof does not
   use. Loose-variable demand and universe parameters are checked separately at each
   declaration root and at `proof`; `x` references are ordered; binder depth and height are
   computed bottom-up over the tables. → rejected.
4. **Screen.** Before any declaration is admitted, screen: the selected goal constant `G`;
   every base constant named by a `c` node; and every structure named by a `j` node. A base
   constant is *permitted* unless it is, or transitively depends on:
   - a native-reduction hook: `Lean.reduceBool`, `Lean.reduceNat`;
   - an axiom other than `propext`, `Quot.sound`, `Classical.choice` — which excludes
     `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` and `sorryAx`;
   - any reachable base declaration for which the kernel library's `ConstantInfo.isUnsafe`
     or `ConstantInfo.isPartial` is true — definitions, opaque declarations, inductive
     types, constructors and recursors alike;
   - a name missing from the base.

   Dependence is traversed through everything the kernel can inspect: the constant's type;
   the value of a definition, **and of a theorem or opaque declaration, read explicitly**
   (the library's default accessor hides those); projection structure names inside types
   and values; for an inductive type, every type of its mutual group and all their
   constructors; for a constructor, its inductive type; for a recursor, its inductive
   types, their constructors and the right-hand sides of its rules. Permission is computed
   over this dependency graph, cycles included, and a positive result is memoized only once
   the whole strongly connected component is known to be clean. It is a property of the
   base alone and gives the same answer in every verifier. → rejected. The screen runs
   before the kernel sees any declaration, so that native evaluation is never invoked
   during replay; the audit of step 7 would be too late for that.
5. **Admit auxiliaries.** Starting from the base — afresh for every goal — add each
   `decls[k]` in order through the kernel's checked admission: a safe definition with the
   given hint, or a theorem, under the Saniwa-assigned name `_saniwa.aux.<k>`; an `x` node
   referring to `d` is the constant `_saniwa.aux.<d>`. The namespace `_saniwa` is reserved:
   a base that contains a name in it is not a valid base. Each admission runs under the
   kernel-work profile of §5. Only environments returned by a successful admission are
   carried forward. → rejected on a type error; inconclusive on exhaustion.
6. **Admit the goal.** Add a theorem named `_saniwa.goal`, with no universe parameters,
   whose **type is the constant `G`** — the goal's proposition-valued definition, looked up
   by the verifier in the base from the requested goal id — and whose value is `proof`.
   Whether `proof` has type `G` is decided by the kernel's own definitional equality,
   including unfolding of `G` and structure eta; Saniwa implements no equality test of its
   own. → rejected / inconclusive as in step 5.
7. **Audit.** Collect the axioms `_saniwa.goal` depends on, through types and values, with
   the kernel library's collector over the checked environment. The set MUST be a subset of
   `{propext, Quot.sound, Classical.choice}`, compared by exact internal name. → rejected.
8. **Verdict.** `accepted`, with the axiom set of step 7.

Unchecked insertion into an environment, and any option that skips kernel checking, MUST NOT
be used anywhere in replay.

**The base.** The authenticated replay base is the pinned private import closure of
`MakotoPkg.Goals`: `MakotoPkg.Defs`, `Makoto.Prelude`, the pinned termination-support module
`Makoto.Proof.Termination` (which `MakotoPkg.Defs` imports for the fixed termination
tactic), and the pinned kernel library. The helper declarations of the termination-support
module are base constants like any other, subject to the screen of step 4. The portfolio
and the rest of the proof library — everything else a producer imports — are **outside** the
replay imports. The replay program loads the base from compiled modules that the verifier
itself produced or authenticated, with a sanitized module search path and the kernel
library's import of compiled modules at trust level 0, with no plugins, without loading
extensions, and with access to private declarations, so that theorem bodies can be read by
the screen and the audit. An import, or a compiled artifact, whose digest is not the
approved one is a rejection. Loading compiled modules is not a re-check of their contents;
they are trusted because of where they came from — the pinned distribution, and the
verifier's own elaboration of regenerated text under ch. 04 §3.2 — never because a package
supplied them.

## 7. Proof-script files

A proof script is package source, in the tactic language of the pinned kernel toolchain. It
is untrusted and is only ever elaborated by a producer, in the sandbox.

**Location.** `proofs/<module>/<item>.proof`, one file per item that needs scripts, where
`<item>` is the item component of its obligation ids (`@example<k>` for an example). UTF-8;
LF or CRLF.

**Syntax.**

```
-- anything before the first header: blank lines and `--` comment lines only

-- @goal search::binary_search#s4.invariant_preserved.2 sha256:9f2c…
intro x0_data x0_target x1_lo x1_hi t3_0 h1 h2 h3 h4 h5 b7_i hb
have hs := h3 b7_i t3_0 (by omega)
omega

-- @goal search::binary_search#s21.postcondition.1 sha256:41ab…
…
```

- A **header** is a line consisting of exactly `-- @goal`, one space, an obligation id, one
  space, a goal digest. It starts in column one.
- The **script** of an entry is every line after its header up to the next header or the end
  of the file. Its digest (kind `script`) is computed after normalization: CRLF becomes LF,
  trailing lines that contain only ASCII spaces or tabs are removed, and the remaining lines
  are joined by LF with **no** terminal LF added.
- A line that begins with `-- @goal` but is not a well-formed header is an error.
- **Duplicates** — two entries for one obligation id anywhere in the package — are errors.
- **Orphans** — an entry whose obligation id is not in the regenerated obligation list, or
  does not belong to the item its file is named for — are errors.
- A **stale** entry — its recorded digest differs from the regenerated goal digest — is
  retried against the regenerated goal. If Saniwa accepts the result, `kamotsu prove`
  rewrites the digest in the header; otherwise the obligation is `open` and the file is left
  as it is. `--locked` builds never rewrite.

**Meaning.** The script is the tactic proof of the canonical goal: the producer elaborates a
theorem whose statement is the verifier-generated goal with the script as its tactic block,
inside the fixed wrapper of appendix A1 §8.7, in an environment containing the base and the
proof library. Appendix A1 §8 gives the shape of goals and the names of their binders and
hypotheses. An obligation with no
entry is attempted with the baseline portfolio. Nothing a script does is believed: only the
exported term is checked, against the goal Saniwa supplies.

## 8. Export

Normative for the stock producer; any other producer need only emit evidence that replays.

1. In the sandbox, process the wrapper text of appendix A1 §8.7 for one goal against the
   producer environment (the base plus the proof library), with asynchronous elaboration
   disabled. Require a clean message log and a completed kernel check of the theorem, and
   read the theorem `MakotoEvidence.ev` from the resulting environment.
2. Take the theorem's value from the kernel environment. Traverse values *and* types
   transitively. A referenced constant is **external** only if it belongs to the frozen
   verifier base; projections are followed through their structure names, which a plain
   constant traversal does not report.
3. Every reachable non-base constant MUST be a safe definition or a theorem; it becomes an
   auxiliary declaration, with its own reachable non-base constants before it. Anything else
   — an inductive type, an axiom, an opaque, partial or unsafe declaration — makes the export
   fail, and the obligation stays `open` with that reason. In practice the stock portfolio
   leaves matchers, auxiliary `_proof_` lemmas and arithmetic certificate terms, all over
   datatypes of the base.
4. Strip metadata; fail on free variables or metavariables.
5. Emit deterministically, so that the same term always yields the same bytes. Auxiliaries
   are discovered depth-first from the proof in first-reference order, a declaration's type
   before its value, and numbered in completion order, so each follows the declarations it
   references. Children and level arguments are visited left to right; normalized records
   are interned by **structural equality** (two structurally equal nodes are one entry,
   whatever their identity in memory); children are emitted before parents; name 0 is the
   anonymous name.
6. Write the envelope for the base and goal the producer was given, and hand the object to
   `Saniwa.check`. An exporter never exports an environment and never asks Saniwa to import
   a producer module.

## 9. Conformance vectors

The toolchain ships vectors for this appendix, each with its expected outcome: a minimal
accepted proof; evidence at each structural limit and one past it — each limit tested
independently, with the other limits lifted in the decoder's test harness, and the
effective limits tested together under the production profile; a forward reference; an
unreachable table entry; an auxiliary declaration the proof does not use; an open term; an `x` reference to a later declaration; a `c`
reference to each excluded base constant; a proof whose type is `Prop` rather than a proof
of the goal; a proof of a different, inequivalent goal; an envelope for another goal id; an
envelope for another base, including a base that differs only in another goal; a `c`
reference to a constant whose permission fails only through a theorem body, a constructor
field type or a recursor rule; a term whose check exhausts the per-admission budget.
