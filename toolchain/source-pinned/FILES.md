# Filesystem contracts for language 0.2

The standalone tempfile package comes from revision
`eaeb9e0a9c17e6a1c6665cf5bbbfcb99f8609106` in `libraries/sources.toml`.
Its Apache license accompanies the source. The older 0.1 revision in
`libraries/export-sources.toml` uses a different API and different goals.

`makoto-source-model/3 archive-coverage-v166` retains the source,
ordinary and published SHA-256 fields and the exact count of the other
model profiles. The manifest must grant filesystem access. An explicit
`uses fs` effect in the source makes the Core program a 0.2 program and
therefore changes the upper bound on byte-slice lengths to the maximum
unsigned 64-bit value. This profile handles a single library without
dependencies, byte-slice views written with `@`, and printable ASCII
strings in byte-slice examples. The host calls are restricted to direct,
unshadowed operations. Open takes a literal mode in the byte range.
Write takes an immutable byte slice and returns a count bounded by its
requested length on success. Open returns a positive descriptor on
success. Sync, close, link and unlink return zero on success. Failure
uses the signed host error range.

The checker retains the v154 proof methods and adds method 193.
It checks equality through assignment chains, the guard on every
reached path and the nonzero prefix facts for the two paths. For short
literal comparisons it checks the list entries, the bounds on the
reported prefix and the exact clause relating a shorter prefix to a
mismatch. With a length of two the only earlier positions are zero and
one. The auxiliary three-byte case uses a universal hypothesis at
index two to exclude any longer prefix. The method supports fixed
binder layouts and at most 128 hypotheses. Unsupported arrangements
remain open. The checker reads each complete proposition from the
ordinary inventory. The optional published model facts cannot
discharge a missing proof.

The filesystem contracts establish the specified refusal conditions
under these host assumptions. They leave filesystem durability, file
permissions, scheduling and exclusive control of the directory to the
host and caller. The negative pin corresponds to the deliberately false
assertion in the regression script.

~~~sh
PATH=/usr/bin:/bin sh toolchain/source-model-v3-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full
~~~
