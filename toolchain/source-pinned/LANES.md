# Source proofs for fixed arrays and bounded word loops

The Keccak fixture uses language 0.1 and frozen catalog revision
67db9261c7f903964d22c282b5618dd68b18fd10. Keep the manifest, license,
implementation and specification together. Keep the pin with the
trusted verifier. This command checks functional correctness against
the library's own contracts and published interoperability examples.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v9 "$d/keccak" "$d/keccak.pin"
~~~

The identity 'makoto-source-archive/9 archive-coverage-v160' covers
the source closure and the 763,272 bytes of declarations and ordered
statements reconstructed in memory. There are 210 statements. All 25
reads in the fixed output array have distinct bounds obligations.
Earlier identities retain their original renderers and inference rules.
The older renderer produced only 185 statements for this package and
cannot reproduce this inventory.

The new renderer evaluates the elements of fixed list assignments in
order before assigning the completed list. The declared length must
match. This path admits up to 128 elements. Inferred and repeated
constructors retain a narrower syntax restricted to integer literals.

The existing checks establish 195 statements and the added checks
cover the remaining 15.

| Check | Count | Scope |
| --- | ---: | --- |
| lane_shapes | 6 | Checks array length and word bounds by induction on a bounded count, and shift widths by checking each literal in the actual table and establishing the index bounds. |
| lane_transitions | 7 | Checks the guarded rotation, four loop steps, loop exit, and construction of all 25 output words against the matched definitions. |
| lane_literals | 2 | Evaluates two closed assertions on zero input, using both tables read from the declarations. The claimed values are read from the assertion. |

These rules recognize bounded recursive equations for 25-word states,
their typed parameters, the domain guards and the supplied hypotheses.
The checker substitutes preceding equality hypotheses under explicit
size and depth limits. Raw proof coverage on a supplied statement
archive alone does not authenticate a package. Use the source command
with a trusted pin for that purpose.

The renderer, declaration checks, Prelude interpretation and inference
rules remain trusted. This source check does not certify compiled
execution, assess cryptographic strength or produce a native release.
The verifier consumes neither a production report nor witness files.
Unsupported inputs return 1. A matching inventory with open claims
returns 3. Run toolchain/source-library-v9-test.sh with the verifier
path to check the original fixture, repinned edits, pin integrity,
the preceding profile and a separate renamed rotation example.
