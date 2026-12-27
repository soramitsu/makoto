# Signed Core statements

The Makoto renderer reads one compact, key-sorted Core file. Its modes
are `strings`, `lengths`, `spans`, `tagged`, `start` and `seal`. For an
encoder entry, an optional third argument pins the Core function index to
the one used for the linked machine projection. A successful invocation
emits the Lean source. Unknown terms and unsupported binding shapes fail
before any source is written.

The release host in [composition_source.py](../composition_source.py)
passes the same typed Core as the machine check. The encoder's two
definitions use different binders. Payload matches preserve the order of
the Some and None branches. Public readers compare the actual three-way
layout discriminant. The tagged and string wrappers use their decoded
Boolean parameter. The consuming release drivers compile the resulting
statements and their machine proofs.

To replay the fixed regression, pass the archived optimized Norito Core
to `formal/native/release/signed/test.sh library.core.json` from the
repository root. The test compares the six original Lean outputs, rejects
six malformed variants and checks a changed minimum frame length. Set
`KAMOTSU` to a compiler with the embedded JSON and bytes modules. For
this test jq must preserve integer literals when sorting keys.

The renderer reads up to 64 MiB, limits recursion to 128 expression
nodes on a path and accepts up to 256 arguments or clauses per list.

The reference Core file has SHA-256 `0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59`.
