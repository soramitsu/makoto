# Host contracts for language 0.2 libraries

The bundled zeroize sources match revision
b6d35250ff01aba31362bef6009bb1b5818397c1 of the linked zeroize library
in the current catalog. They retain their license.

From the repository root, run the following command with a trusted pin.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-model-v2 "$d/zeroize" "$d/zeroize.pin"
~~~

Version 2 uses the same three SHA-256 fields and decimal count as
version 1. Its exact header is
`makoto-source-model/2 archive-coverage-v154`. The source digest
authenticates the package log. The remaining digests bind the ordinary
and published statement inventories. This fixture uses no model expansions
so both 7,458-byte inventories agree. The verifier re-creates all nine
obligations directly from the package.

The supported `os_wipe` call takes a direct mutable byte-slice parameter.
The host contract supplies a zero status, preserved length, and zero at
every valid index in the new slice. The additional proof step transports
a constant element equation along explicit, unconditional list equalities.
It checks both binders, ranges and indices and stops after 32 lists.
Model reconstruction and weakening retain the limitations in MODEL.md.

This is a functional result under the host contract. Physical memory
erasure, timing, and conformance of a particular host implementation
remain outside its scope. The source checker neither consumes production
witnesses nor authorizes a release. The second pin is deliberately invalid
as a proof. It binds a changed contract requiring every resulting byte to
be one. Run `toolchain/source-model-v2-test.sh` with the same verifier to
exercise this case and the call, identity and statement mutations.
