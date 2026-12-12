//! [0.2] Runtime conventions of the emitted unit: the C ABI of plan §1.7 as implemented by
//! L10b's `rt_abi.h`, the heap entry points, atomics and the process entry.
//!
//! The emitted unit declares each runtime entry point with exactly the types of `rt_abi.h`.
//! Only [`ATOMIC_PRELUDE`] uses identifiers outside the restricted C subset; like the
//! 128-bit prelude it is a fixed compiler-owned text that the recipe's screen must strip.

/// Values of the manifest's `[runtime]` table (`kotowari/05-toolchain.md` §11.1). They are part
/// of the build: they are compiled into the generated `main`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Runtime {
    /// Worker threads, `0` meaning the online CPUs at start-up (`thread` only).
    pub workers: u32,
    /// Stack reservation per task in KiB, `64..=8192` (`thread` only).
    pub task_stack_kib: u32,
    /// Open host handles, `128..=16777216`, passed to `mk_rt_set_max_handles`.
    pub max_handles: u32,
}

impl Default for Runtime {
    fn default() -> Self {
        Self { workers: 0, task_stack_kib: 256, max_handles: 65536 }
    }
}

/// Sequentially consistent operations on `_Atomic` integer objects: the `Atomic` intrinsics
/// and the `Shared` reference count (§11.6).
pub(crate) const ATOMIC_PRELUDE: &str = r#"#if defined(__clang__)
#define MK_ATOMIC_LOAD(p) __c11_atomic_load((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __c11_atomic_store((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __c11_atomic_exchange((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __c11_atomic_compare_exchange_strong((p), (e), (v), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __c11_atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __c11_atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#else
#define MK_ATOMIC_LOAD(p) __atomic_load_n((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __atomic_store_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __atomic_exchange_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __atomic_compare_exchange_n((p), (e), (v), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#endif
"#;

/// The task, lock and process entry points of `rt_abi.h` (L10b `lang/L10b-runtime` at
/// `c7df145`): `mk_rt_main` has the six parameters of plan §1.7, and the handle bound is set
/// by `mk_rt_set_max_handles` before it.
pub(crate) const RUNTIME_DECLARATIONS: &str = "extern void mk_rt_main(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_main_single(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_set_max_handles(uint32_t);
extern uint64_t mk_rt_spawn(void (*)(void *, void *), void *, uint64_t);
extern void mk_rt_join(uint64_t, void *);
extern void mk_rt_detach(uint64_t, void (*)(void *));
extern void mk_rt_cancel(uint64_t);
extern void mk_rt_yield(void);
extern int64_t mk_rt_park(uint64_t);
extern void mk_rt_unpark(uint64_t);
extern uint64_t mk_rt_current(void);
extern uint64_t mk_rt_task_id(uint64_t);
extern uint32_t mk_rt_workers(void);
";

/// Lock entry points; the `mk_lock` type is defined with the first `Mutex` layout.
pub(crate) const LOCK_DECLARATIONS: &str = "extern void mk_rt_lock(mk_lock *);
extern void mk_rt_unlock(mk_lock *);
";

/// Where the heap intrinsics get their storage.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum HeapSource {
    /// The host runtime's allocator (programs with `thread` or a host effect).
    Runtime,
    /// The process C allocator through `calloc` and `free`, which every recipe's import
    /// allowlist already contains (programs without a host runtime).
    Process,
    /// The embedding process's `malloc`, `realloc` and `free` (`emit-c --library`, §11.9).
    Library,
}

const RUNTIME_HEAP: &str = "extern void *mk_heap_alloc(uint64_t, uint64_t);
extern void *mk_heap_realloc(void *, uint64_t, uint64_t, uint64_t);
extern void mk_heap_free(void *, uint64_t, uint64_t);
";

// The C allocators return storage aligned for every object type of fundamental alignment,
// which covers every emitted layout (no layout requests an extended alignment). Each
// function is emitted only when called: an unused `static` function is a warning.
const PROCESS_ALLOC: &str = r#"static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {
    (void)align;
    return calloc(1, size ? (size_t)size : 1);
}
"#;
const PROCESS_REALLOC: &str = r#"static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    void *q = mk_heap_alloc(new_size, align);
    if (q && p) {
        memcpy(q, p, (size_t)(old_size < new_size ? old_size : new_size));
        free(p);
    }
    return q;
}
"#;
const LIBRARY_ALLOC: &str = r#"static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {
    (void)align;
    return malloc(size ? (size_t)size : 1);
}
"#;
const LIBRARY_REALLOC: &str = r#"static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {
    (void)old_size;
    (void)align;
    return realloc(p, new_size ? (size_t)new_size : 1);
}
"#;
const C_FREE: &str = r#"static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {
    (void)size;
    (void)align;
    free(p);
}
"#;

/// Growth of a vector's capacity (`vec_try_reserve`, ch. 01 §8.9): either nothing changes and
/// `*ok` is 0, or the capacity becomes at least `len + n` and `*ok` is 1. Byte sizes stay
/// at most 2^62, so every element offset is a valid `ptrdiff_t`. The empty vector's pointer
/// is never passed to the allocator.
const VEC_GROW: &str = r#"static inline void *mk_vec_grow(void *ptr, uint64_t len, uint64_t *cap, uint64_t n, uint64_t size, uint64_t align, uint8_t *ok) {
    const uint64_t limit = UINT64_C(4611686018427387904) / size;
    *ok = 1;
    if (n <= *cap - len) return ptr;
    *ok = 0;
    if (len > limit || n > limit - len) return ptr;
    uint64_t want = len + n;
    uint64_t next = *cap <= limit / 2 && *cap * 2 > want ? *cap * 2 : want;
    void *grown = mk_heap_realloc(*cap ? ptr : 0, *cap * size, next * size, align);
    if (!grown) return ptr;
    *cap = next;
    *ok = 1;
    return grown;
}
"#;

/// A violated intrinsic precondition. Every call site proves the precondition, so this is
/// reachable only through a fault in the trusted base; it keeps the unit memory safe.
pub(crate) const INTRINSIC_FAULT: &str = r#"static _Noreturn void mk_intrinsic_fault(void) {
    (void)fputs("intrinsic precondition violated\012", stderr);
    exit(EXIT_FAILURE);
}
"#;

/// The allocator entry points that `body` (the generated functions, glue and thunks) calls,
/// and the vector growth helper when `grow`.
pub(crate) fn heap_declarations(source: HeapSource, grow: bool, body: &str) -> String {
    let realloc = grow || body.contains("mk_heap_realloc(");
    let alloc = body.contains("mk_heap_alloc(") || (realloc && source == HeapSource::Process);
    // PROCESS_REALLOC uses C free directly. A returned vector can need
    // growth without any drop in this translation unit.
    let free = body.contains("mk_heap_free(");
    let mut out = String::new();
    match source {
        HeapSource::Runtime => out.push_str(RUNTIME_HEAP),
        HeapSource::Process | HeapSource::Library => {
            let (alloc_text, realloc_text) = if source == HeapSource::Process {
                (PROCESS_ALLOC, PROCESS_REALLOC)
            } else {
                (LIBRARY_ALLOC, LIBRARY_REALLOC)
            };
            if alloc {
                out.push_str(alloc_text);
            }
            if realloc {
                out.push_str(realloc_text);
            }
            if free {
                out.push_str(C_FREE);
            }
        }
    }
    if grow {
        out.push_str(VEC_GROW);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vector_growth_only_emits_the_allocator_helpers_it_calls() {
        for source in [HeapSource::Process, HeapSource::Library] {
            let grow = heap_declarations(source, true, "");
            assert!(grow.contains(VEC_GROW));
            assert_eq!(grow.contains("mk_heap_alloc("), source == HeapSource::Process);
            assert!(grow.contains("mk_heap_realloc("));
            assert!(!grow.contains(C_FREE));
            let drop = heap_declarations(source, true, "mk_heap_free(p, size, align);");
            assert_eq!(drop.matches(C_FREE).count(), 1);
        }
    }
}
