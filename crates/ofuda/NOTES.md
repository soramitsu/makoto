# ofuda — notes

Work package O (Ofuda, policy, manifest, lock, source inventory). Spec read as of
2026-12-01 ~14:45 (after the round-3 edits that added `base` to the Ofuda and re-split
`kamotsu verify` into steps 1–8).

## Spec questions

Each entry: the question, and the reading implemented (chosen to be the most consistent with
chapters 00–04 and to fail closed).

1. **`verified_codegen = true` / `allow_unproven_assumptions = true`: parse error or refusal?**
   §5.2 says the first "fails on every bootstrap build" and the second "is rejected for
   release builds"; ch. 06 §4 says `verified_codegen = true` is refused by the *release
   build*. Reading: both parse (they are well-formed claims), become package-policy
   requirements, and refuse every evaluation (`O0918`, `O0919`) even with every proof
   accepted; `Policy::static_refusals` reports them before proving. Values that §5.2 says are
   "not accepted"/"rejected" without qualification (`memory_safety = "optional"`,
   `verified_dependencies = false`, …) are manifest errors (`O0005`).
2. **The outline's sample manifest.** As written it is also refused by the 0.1 manifest
   parser before any policy evaluation: it has no `[toolchain]`, a non-empty
   `[dependencies]` (`O0007`) and the capability names `network`, `filesystem`, `threads`
   (unknown, `O0003`). Its `[verification]` table alone refuses a perfect certificate on
   `verified_codegen = true` and nothing else (tested both ways).
3. **Absent `[verification]` keys** add no requirement (the floor still applies);
   `[verification]` and `[capabilities]` are optional, `[package]` and `[toolchain]` required.
4. **Absent keys in a `Kotowari.toml`** take the built-in strict values (fail closed). A
   package policy never has `reviewers` (error `O0201` if written); it is `None`, the identity
   of intersection.
5. **`kernels = []`** ("exactly the running toolchain's"): modelled as `None` — no list beyond
   the running kernel, which verify step 4 enforces by comparing the toolchain identity. A
   non-empty list additionally requires membership. Composition intersects with `None` as
   identity; disjoint lists give `Some(∅)`, which accepts nothing.
6. **Policy digest preimage** is not defined. The package policy spans two files and the
   strict policy has none, so the digest (kind `policy`) is over the canonical JSON of the
   *resolved* policy record (`Policy::to_json`, schema in its doc comment).
7. **`functional_correctness = "required"` "example minima met"**: which minima? Reading:
   the shorthand implies `public_contracts_in_spec_files = true` and minima of at least the
   strict policy's (1 positive, 1 negative); a `Kotowari.toml` can raise them.
8. **`concurrency_safety` "recorded as `sequential-only`"**: §6.2 has no field for it. Not
   recorded; the requirement is satisfied by exclusion in 0.1 (no capability can create a
   thread). Needs a field or a sentence in §6.2.
9. **`public_contracts_in_spec_files` cannot be evaluated from an Ofuda** (no field says
   where a contract was declared). `evaluate` takes regenerated `Facts` alongside the Ofuda
   (§6.3 step 6 speaks of "source-checkable policy predicates", which supports this).
10. **Capability ceiling** (`[capabilities] allow`): applied to granted ∪ used ∪ reachable.
11. **Example counting**: an example counts toward a minimum only when all of its goals are
    in the obligation list and `proved`.
12. **Exemption vocabulary**: only `"singleton outcome"` (the `io`-returning-`()` case of
    ch. 02 §10.2 is the same reason); an exempt record must have no negative examples.
13. **Script file names for examples**: resolved by the A2 §7 edit — `proofs/<module>/@example<k>.proof`.
14. **Source roles** are not enumerated by the spec. Implemented: `manifest`, `policy`,
    `module` (including `src/main.mkt`), `spec`, `proof` (`.proof.mkt`), `script`.
15. **Tree digest preimage**: canonical JSON of the record list sorted by path,
    `[{"digest","path","role"},…]` — exactly the Ofuda's `sources.files` value.
16. **Interface digest preimage**: canonical JSON of
    `{"edition", "spec": <source digest of the spec file>, "uses": [{"interface","module"},…]}`
    with `uses` ascending by module, self-uses ignored. Interfaces are recorded only for
    modules that have a spec file; a use of a module without one is an error, as is a cycle.
17. **Canonical list orders in the Ofuda** (beyond canonical JSON): files by path,
    interfaces by module, examples by function, set-valued lists ascending, environment in the
    table order of ch. 00 §4.2; obligations, assumptions, entry points, example uses and goals
    in production order. The reader rejects other orders and duplicates (`O0609`).
18. **What the strict reader checks vs. what `compare` checks.** The reader checks schema,
    vocabulary, syntax, order and per-record consistency (class vs id, evidence present iff
    status ≠ `open`, no negatives under an exemption, example goals of class `example`). It
    does not check relations between parts (tree vs files, summary vs obligations, example
    goals listed): those are normative fields compared against the regenerated certificate,
    so that e.g. "an obligation removed" is refused by step 4 as ch. 06 §4 requires. The floor
    additionally checks summary consistency and nested capability sets (defensive).
19. **Compare grouping**: `codegen.evidence_kind` and `codegen.target` are compared with the
    source fields (they follow from the running toolchain's stage and single target); recipe,
    tools, generated C, `reproducible` and `artifact` with the native part (step 7);
    `depends_on` after replay (step 5 lists "dependencies"); `base` with the source fields.
20. **Lock format** is not specified. Implemented: TOML in one canonical form (written by
    `Lock::to_text`, required byte for byte by `Lock::parse`), entries sorted by id, every
    obligation listed (no `proof` key when unproved), proof `sha256:…` or `portfolio/<version>`
    with `<version>` the toolchain's portfolio id (e.g. `portfolio/ukehi_auto/1`), toolchain
    identity = the Ofuda's `toolchain` record. `prove --item` replaces the entries whose id's
    `<module>::<item>` matches.
21. **Spans in an Ofuda** must be `path:line:col`; a generated construct's `<generated>` is
    not accepted (every obligation and ledger entry must carry a source location).
22. **`package_policy.verdict`** vocabulary: `pass`, `fail`. **Ledger kinds** accepted: `axiom`,
    `assume` (others are future/never). **Back-end evidence kind**: only
    `trusted-native-rebuild`. **Package kind**: only `bin`. **Tools**: exactly `cc`, `linker`,
    `sdk`.
23. **Package names and versions** are not specified: names are an ASCII letter then letters,
    digits, `_`, `-` (≤ 64 bytes, they name the artifact); versions are `MAJOR.MINOR.PATCH`
    without pre-release or build metadata.
24. **Unicode normalization collisions** (§6.3 step 2): source names derive from ASCII
    identifiers, so every non-ASCII candidate name is rejected (`O0410`); with ASCII-only names,
    normalization cannot collide and case folding is ASCII.
25. **Non-source files** in `src/` (not `*.mkt`) and in `proofs/<m>/` (not `*.proof`) are
    ignored, not rejected, so OS and editor litter (`.DS_Store`) does not break verification;
    they are never read, so they cannot influence anything hashed or compiled. The evidence
    bundle, by contrast, rejects *anything* else (as specified).
<!-- milestone 8, package D: `[updates]` -->
26. **`[updates]` in a `Kotowari.toml`** (D-144) is the update policy of a consuming root,
    read by `parse_update_policy` into `UpdatePolicy { require_certified }`. `parse_policy`
    checks the table for the package role and leaves `Policy` untouched, so no policy record
    or digest moves; for the verifier role the table is refused (`O0202`).
<!-- end milestone 8, package D -->

## Requests

1. **makoto-core**: `Func` has no flag saying that its contract is declared in a `.spec.mkt`
   file (`SpecFn` has `sealed`). For a public function with no clauses, `ClauseOrigin` cannot
   tell. Requested: `pub sealed: bool` on `Func`, so the driver can compute
   `Facts::public_fns_outside_spec_files` from Core alone. Workaround: the driver computes it
   from the front end.
2. **Spec, ch. 05**: define (or adopt from questions 6, 15, 16, 20) the preimages of the
   policy, tree and interface digests, the lock format, the source role names, and where
   `sequential-only` is recorded.
