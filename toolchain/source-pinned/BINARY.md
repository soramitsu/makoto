# Source-pinned language 0.2 binaries

The command `makoto-derive source-binary-v1 PACKAGE PIN` needs a package
directory and a trusted inventory pin. It reads the original package once,
checks the manifest and source log, checks the exact module stream, renders
all statements in order, then checks the archive hash and proves the claims.
It requires no statement dump, evidence files, package manager or compiler
at runtime. The command accepts dependency-free language 0.2 binaries.
Libraries use a different renderer. Any unresolved obligation rejects the
entire package.

For a direct build, use `makoto-derive source-binary-build-v1 PACKAGE PIN`
or `makoto-derive source-binary-build-checked-v1 PACKAGE PIN`. Both
verify every statement before translating the same in-memory input.
A rejected proof emits no C. Check for exit code zero before using the
translation, since the compiler itself can fail after starting its output.
The snapshot bootstrap compares both regular C translations with
independent builds by the self-hosted package manager.

To inspect the input, use `makoto-derive source-binary-input-v1 PACKAGE PIN`.
This runs the same check and writes the original module stream instead
of a count. It emits nothing on verification failure. The bootstrap
compares that stream with the actual input used to build each tool.
Keep the original inputs private, and require an exit code of zero
before passing them to the compiler.

To prepare a pin for review, run
`makoto-derive source-binary-candidate-v1 PACKAGE > candidate`.
The generator must prove every statement before emitting any bytes.
A generated candidate has no independent authority. Check the complete
ordered IDs and goal digests with the separate release observer before
using a new pin. The verification command always requires a pin.

The pin consists of one LF-terminated line. A single ASCII space separates
these six fields, in order.

1. `makoto-source-binary/1`
2. `makoto-qualified-statements/2`
3. The SHA-256 of the resolver's complete `makoto.seed.sources.v1` log.
4. The SHA-256 of the exact module and companion stream.
5. The SHA-256 of the definitions and all ordered NUL-delimited ID and statement pairs.
6. The nonzero decimal number of pairs.

Each digest is lower-case hexadecimal prefixed by `sha256:`. No leading
zero is permitted in the count. Exit 0 means every statement was established.
Exit 1 means rejection of the input, identity or translation, 2 means usage
error and 3 means proof failure.

The supplied pins refer to the exact toolchain source trees.

| Package | Claims | Statement archive bytes |
| --- | ---: | ---: |
| [Compiler](compiler.binary) | 10,302 | 143,192,678 |
| [Package driver](package.binary) | 11,918 | 158,547,823 |
| [Rule selector](share.binary) | 1,075 | 4,478,528 |

For each archive, `makoto-claims verify` checks the definitions and
every ordered ID and rules-2 goal digest against the independently
verified native release. A source change requires a new qualification
and pin. The selector check also compares the verified C against the
ordinary build before using it to assemble the proof producer.

Three more pins authenticate the claims, examples and audit
tools assembled by `tools.sh`. Their source directories are
`tool-build/claims`, `tool-build/regenerate` and `tool-build/audit`.
The release observer uses separate package names. Its source files,
ordered statements and goal digests must agree before accepting a
new pin. Changing even the tool manifest requires reviewing its new
source log.

Use the source directories for that exact revision.

```sh
makoto-derive source-binary-v1 "$compiler_package" source-pinned/compiler.binary
makoto-derive source-binary-v1 "$driver_package" source-pinned/package.binary
```

This checks statement derivation and proof under the existing Makoto verifier
rules. It assumes an authentic pin, a trusted verifier and host, and the
correctness of the renderer's source interpretation. Verifying a compiled
executable or reproducing the original production receipts is separate work.

## Streamed builds

`verify-stream-v1 INPUT INVENTORY` checks a framed compiler input against
an independently authenticated statement inventory. A source lock or
the binary package check above is still needed to bind that input to a
package directory. With `--build` or `--build-checked`, the verifier
passes its input buffer directly to the compiler after proving all
groups and matching the inventory. Discard output on any failure.

`verify-locked-v1 PACKAGE LOCK INVENTORY` resolves the package under
the same `makoto-seed/1` lock as `makoto-package locked`. The package
resolver hashes the source log including the manifest. The verifier
then checks the resolved frame with the same stream rules and optional
build flags described above. A fresh lock cannot replace the inventory
and a matching inventory cannot replace the source lock.

The canonical inventory is one LF-terminated line beginning with
`makoto-inventory-stream/1`, then a space, the positive decimal count,
a space and the prefixed SHA-256 digest. Hash the concatenation of
the following lower-case hex digests without prefixes or separators.

1. The exact framed input.
2. The rendered definitions followed by NUL.
3. Each nonempty group of statements in source order. A function
   contributes its declaration and body statements together. All
   examples share one final group. Hash each group's ordered sequence
   of identifier, NUL, statement and NUL as a single byte string.

The [inventory reader](../maintainer/stream-inventory.mkt) computes this
value from an unselected independent export. The normal verification
path regenerates the groups from source. A trusted pin is necessary to
detect omitted or changed statements. Keep the original pin separate
from any new candidate generated during a rebuild.
