# FPToFixed callers and lane traces

Run `sh formal/native/reconciliation/fixed_closure/test.sh` with Kamotsu,
jq, awk, xxd and shasum. The optional argument supplies a frozen binary.
The synthetic example has the full numbers of sites, forms and programs.
It also exercises 25 changes to the parent modules, source tables,
callers, decoder tags, lane schedule and input frames.

The [shared host](../integrated_float_trials.sh) accepts `--run-fixed`
for the [complete packet](../closure_vector.md). It supplies the earlier
vector packets and the exact local Lean files. The
[primitive reader](../vector_fixed/README.md) continues to bind all 17 C
definitions and the Sail and runtime sources in each model. The
[SIMD trial generator](../simd_trials/README.md) emits the independent
expected states. In live runs the host compares those bytes with the
linked observers.

Each command verifies the digest of [the profile](profile.json).

* `names PROFILE INPUT` checks the three inherited proof files, then
  returns the two handler names and 40 decoder names needed for binding.
  The input contains the parent packet texts and local modules.
* `bind PROFILE INPUT BODIES` checks the SHA-256 digest of every
  requested body and exactly one FPToFixed invocation in each handler.
  It returns the 80 integer forms in issue order and the decoder table.
* `traces PROFILE RECORDS FORMS` consumes records with a category,
  lane byte, hexadecimal trace hash and little-endian counted words.
  A lane of 255 identifies a control program. The reader checks every
  expected event and lane, including the absence of a denormal trap at
  width 16. The final instruction must be the selected conversion. One
  JSON line contains counts, ordered byte offsets, trace hashes and
  totals. The original program bytes follow.

## Differential verification

The two drivers produced identical results for all 15 files of a
comparison packet. They rejected 52 changes to the modules, bodies
and site sets and agreed on the first differing state slot for changed
control and exception snapshots. Lean 4.30.0 and leanchecker verified
nine modules, 82 declarations and rejection of 15 false claims.

The comparison used a reconstructed dispatch subset and decoder parent
tables derived from its bindings. Of the 17 additional generated
definitions, 16 matched the reader directly. In a private copy of
`zFPProcessException`, the final explicit `InputDenorm` test and the
unreachable match-failure branch were replaced by the exhaustive final
arm expected by the original reader. The original reader and the new
reader both refused to publish the resulting report under the pinned
production digest.

The separate execution test kept the reconstructed C model unchanged.
The Clang/GMP observer linked against that object and the repaired
runtime matched all 1,174 programs, 155,132 steps and 156,306 snapshots.
The full packet still needs the archived decoder evidence and both
matching object links.
