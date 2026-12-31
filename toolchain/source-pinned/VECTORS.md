# Byte-vector storage and checksum library checks

This profile uses two original 0.1 catalog packages. Keep the
specification, implementation, manifest and license together. Keep
the pins with a trusted verifier.

~~~sh
d=toolchain/source-pinned
target/toolchain/makoto-derive source-archive-v11 "$d/arrayvec" "$d/arrayvec.pin"
target/toolchain/makoto-derive source-archive-v11 "$d/adler2" "$d/adler2-v11.pin"
~~~

| Package | Revision | Ordered statements | Inventory bytes |
| --- | --- | ---: | ---: |
| arrayvec | c0cf41c47af8ca7cb0ef4dfa0fc2c51891f77532 | 96 | 342,265 |
| adler2 | 3a697593591bbd1c834a3e57b9caa6826f561971 | 69 | 91,919 |

The identity 'makoto-source-archive/11 archive-coverage-v162' uses the
same 0.1 renderer as version 10. It adds two groups of proof rules
for a record containing count and capacity plus a separate list of
storage bytes. Earlier source, archive and 0.2 modes are unchanged.

The storage_ranges check accounts for eight arrayvec obligations. It
establishes the slice copied so far and the two untouched regions by
checking the index of each update. The loop guard and its bound imply
the exit count. It also follows the single-byte write, the guarded
last-element read and the choice between old and truncated counts.

The storage_traces check accounts for three more. It follows aliases,
call conditions, failure preservation, contents and lengths through
short sequences of operations. It checks the first three initialized
bytes and the preserved suffix of a five-byte list, or a sequence of
refusals leaving a repeated list intact. It validates optional reads
against the actual count, capacity, length and data. Range checks
compare start and count before subtracting, even for the maximum
unsigned endpoint. These rules admit only the checked shapes and at
most 32,768 statement bytes and 131,072 declaration bytes.

The preceding profile already establishes all 69 adler2 statements
and leaves 11 arrayvec statements open. It uses the same statement
inventories. A pin mismatch or unsupported source returns 1. An
authenticated inventory with unproved obligations returns 3. The
renderer, Prelude interpretation and inference rules remain trusted.
A raw archive check alone does not identify a source package. The
authenticated source command checks functional statements without
production witness files. It does not certify compiled execution.

Run toolchain/source-library-v11-test.sh with the verifier path for
the original packages, repinned controls, previous profile and a
separate renamed truncation example.
