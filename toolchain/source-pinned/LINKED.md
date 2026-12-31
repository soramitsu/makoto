# Source proofs across a library boundary

The language 0.1 fixture pairs hmac at
5c73f55134b3c071d2c152cb346a2687076c84ed and its sha2 dependency at
d3277a3caff94e7aec624b071895c2e5054f87a3. Both directories contain
their manifests, implementations, specifications and licenses.

From the repository root use the following command with a trusted pin.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v6 "$d/hmac-closure/hmac" "$d/hmac.pin"
~~~

The pin begins `makoto-source-archive/6 archive-coverage-v157` and
binds both packages, the 3,200,475-byte generated inventory and the
804-statement count. The verifier resolves the original dependency.
The renderer can now use a single nested record field as the operand
of a borrow, in addition to the previous supported forms.

The added checks establish 14 statements about calls, list equality,
typed record fields, projections, conditional paths and bounded updates.
Three return refinements follow from a list of eight residues and a
bounded recurrence preserving the length and byte range of an output.
The other 787 statements use earlier rules. The new methods require
their complete supported equations. A failed or unsupported check
cannot contribute a successful proof.

These checks address the existing functional and safety contracts.
They establish no security property of the algorithms. The additional
negative pin corresponds to two deliberately false test assertions.
It is used only by the test suite.
