# mimalloc 3.0.1

This directory contains the unmodified subset used for a static Unix build from
[Debian's upstream source archive](https://deb.debian.org/debian/pool/main/m/mimalloc/mimalloc_3.0.1+ds.orig.tar.xz).
The archive SHA-256 is `d00894960015ab2eecd0a8c738462796d6ef9ec2ec9c3f734eb85d1e57eb1ae3`.
See [LICENSE](LICENSE) for the MIT license.

The Linux services recipe stages `include/mimalloc.h`, `include/mimalloc/*.h`,
`src/*.[ch]`, `src/prim/prim.c` and `src/prim/unix/prim.c` relative to their
include or source root. Only `static.c` is compiled directly. The Rust unit
table in `src/host_libraries/mimalloc.rs` binds each input and the recipe records
the compiler flags. The scheduler uses the explicit mi_ allocation functions.
There is no process-wide malloc override.
