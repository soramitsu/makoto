//! Linux services allocator. Keep the file set in sync with vendor/mimalloc/README.md.
use super::{unit, Unit};

pub(super) const ID: &str = "mimalloc/3.0.1";
pub(super) const HEADER: &str = include_str!("../../vendor/mimalloc/include/mimalloc.h");
pub(super) const ALLOCATOR: Unit = Unit {
    headers: &[
        (
            "alloc-aligned.c",
            include_str!("../../vendor/mimalloc/src/alloc-aligned.c"),
        ),
        (
            "alloc-override.c",
            include_str!("../../vendor/mimalloc/src/alloc-override.c"),
        ),
        (
            "alloc-posix.c",
            include_str!("../../vendor/mimalloc/src/alloc-posix.c"),
        ),
        ("alloc.c", include_str!("../../vendor/mimalloc/src/alloc.c")),
        (
            "arena-meta.c",
            include_str!("../../vendor/mimalloc/src/arena-meta.c"),
        ),
        ("arena.c", include_str!("../../vendor/mimalloc/src/arena.c")),
        (
            "bitmap.c",
            include_str!("../../vendor/mimalloc/src/bitmap.c"),
        ),
        (
            "bitmap.h",
            include_str!("../../vendor/mimalloc/src/bitmap.h"),
        ),
        ("free.c", include_str!("../../vendor/mimalloc/src/free.c")),
        ("heap.c", include_str!("../../vendor/mimalloc/src/heap.c")),
        ("init.c", include_str!("../../vendor/mimalloc/src/init.c")),
        ("libc.c", include_str!("../../vendor/mimalloc/src/libc.c")),
        ("mimalloc.h", HEADER),
        (
            "mimalloc/atomic.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/atomic.h"),
        ),
        (
            "mimalloc/bits.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/bits.h"),
        ),
        (
            "mimalloc/internal.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/internal.h"),
        ),
        (
            "mimalloc/prim.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/prim.h"),
        ),
        (
            "mimalloc/track.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/track.h"),
        ),
        (
            "mimalloc/types.h",
            include_str!("../../vendor/mimalloc/include/mimalloc/types.h"),
        ),
        (
            "options.c",
            include_str!("../../vendor/mimalloc/src/options.c"),
        ),
        ("os.c", include_str!("../../vendor/mimalloc/src/os.c")),
        (
            "page-map.c",
            include_str!("../../vendor/mimalloc/src/page-map.c"),
        ),
        (
            "page-queue.c",
            include_str!("../../vendor/mimalloc/src/page-queue.c"),
        ),
        ("page.c", include_str!("../../vendor/mimalloc/src/page.c")),
        (
            "prim/prim.c",
            include_str!("../../vendor/mimalloc/src/prim/prim.c"),
        ),
        (
            "prim/unix/prim.c",
            include_str!("../../vendor/mimalloc/src/prim/unix/prim.c"),
        ),
        (
            "random.c",
            include_str!("../../vendor/mimalloc/src/random.c"),
        ),
        ("stats.c", include_str!("../../vendor/mimalloc/src/stats.c")),
    ],
    ..unit(
        "static.c",
        "static.c",
        "allocator.o",
        include_str!("../../vendor/mimalloc/src/static.c"),
    )
};
