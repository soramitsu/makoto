# Source proofs for optional records with fixed-size arrays

The bundled language 0.1 serialization package matches ed25519 revision
7a8af286ddae8e12ebee51f49f33a4ecf92abf3f from the current catalog. The
license, manifest, implementation and contract are included.

From the repository root, use the following command with a trusted pin.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v4 "$d/ed25519" "$d/ed25519-current.pin"
~~~

The version 4 pin uses the same fields as version 3 and starts with
`makoto-source-archive/4 archive-coverage-v155`. The verifier derives a
262,961-byte inventory from the exact package and establishes all 97
statements. Seven use the existing fixed-buffer proof rules, now
enabled for this archive identity. Two additional domain checks follow
from injectivity of `some`, the length of each array and every byte
value in the literal record. The remaining 88 statements use prior
methods. The language 0.2 model profiles are separate.

The renderer supports a single additional level of quantification for
an option containing a record of fixed unsigned arrays. The element
variable is distinct from the payload variable. The profile permits
up to 127 declared types. The specialized proof checks a record of
two literal byte arrays and requires an exact structure declaration.
Other shapes need to be established separately.

The claim concerns component order, byte preservation and length
handling under the existing contracts. This package serializes data.
Signature verification and cryptographic security are outside scope.
The control script uses freshly pinned false packages and changed
payloads, declarations, lengths and binder scopes.
