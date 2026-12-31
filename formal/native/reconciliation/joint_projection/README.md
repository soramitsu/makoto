# Joint execution projection

Run `sh formal/native/reconciliation/joint_projection/test.sh` with a
Kamotsu built from this checkout. The portable fixture covers all 3,909
decoder keys, 2,573 execution keys and 11,235 call positions with synthetic
names. It checks modified declarations, missing coverage and byte changes
in each prior evidence group. The fixture hash for `definitions.json` comes
from the original comparison driver.

For a release use [the integrated replay](../integrated.md). The
[`--joint` host](../effect_graph.sh) supplies the pinned input files,
independently generated effect rows and the old observations. The Makoto
`catalog` command reads the three C listings, checks the policy digest
and compares selected definitions byte for byte at their own offsets.
It emits the sorted hash table followed by the execution bodies and
the two ordered sets of keys used by the count and value readers.

`report` reconstructs the site and value indices, checks the graph tables,
count rows, value tables and Lean source against the archived bytes, and
renders the sorted report including its final newline. The host checks
the published report digest before writing or comparing the two files.
These checks establish agreement of the projections, subject to the
readers. The Lean simulation assumptions are described in the guide.
