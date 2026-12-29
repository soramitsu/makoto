# Two calls after a refused insertion

From `formal/lean` with a Kamotsu built from this checkout and an
[exported history](../payload_trace/README.md), run both allocator checks.

```sh
a=audit/NativeProof
bash "$a/local_c_rows.sh" --history history
bash "$a/local_c_rows.sh" --history history --reuse --controls
```

Both commands stage the plain and observed C programs in a temporary
directory. To use an archived source pair instead, add `--sources DIR`
where `DIR/plain/process.c` must match the history. The driver builds each
program with and without address and undefined behavior sanitizers.

For the System allocator, the Makoto program checks 25 command pairs per
build and measures address reuse. Reuse depends on the allocator. For
the first-fit slab it checks 40 pairs per build, both with and without
a registration probe. Each slab run must make 93 allocations, with 24
pairs reusing at least one address. The program checks 15 equal, 7 larger
and 8 smaller extents at reused addresses. These counts concern only
the slab allocator.

The registration probe records the incoming descriptors, live owner IDs,
allocation extents, saved payload bytes and current slot contents. Makoto
reconstructs the expected registrations from command bytes and the slab
origin. The observed build also checks clock values, each hash step and
the bucket and growth decision. The 73 controls change the second row in
a case with the same addresses and sizes but different owners and contents.
Each altered capture must differ from every other control and fail for
the expected reason.
