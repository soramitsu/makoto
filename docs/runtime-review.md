# Review of the C runtime and the 0.2 emitter

This is a read-through by the same agent that maintains the assurance branch, on 2026-12-23. It is not an independent review and it proves nothing. It lists what was read, which property was checked in each part, and what remains.

## What was read

| Source | Property checked |
| --- | --- |
| `rt_sched.c` | allocation failure at every allocation, spawn failure, joining, detaching and cancelling, timers, the reactor, the blocking pool, locks, results of finished tasks |
| `host_io.c` | the handle table (generations, slots, a close during a pending operation), and that each write stays in the lent window after all arguments are checked |
| `host_net.c` | the same, and that a failed TLS upgrade closes the socket, that an interrupted TLS send breaks the stream, and that OpenSSL's per-thread error queue is cleared before each call |
| `host_crypto.c` | every length is checked before a write, the result window is fixed and it is cleared on failure |
| `copy_crc.c`, `parallel.c`, `checked_*.h`, `env_lookup.h` | overlap guards, joins, and arithmetic of the bounds |
| `layout.rs`, `drop_glue.rs`, `tasks.rs`, `emit_02.rs` | layouts and their static assertions, drops of partly moved values, growth and overflow of vector capacity, reference counts, evaluation order |

`test_world.c` belongs to test builds only. The SIMD bodies of `crc16.c`, `crc64.c`, `sha256.c` and `utf8.c` were not verified by reading. Their tests compare them with the portable code.

## Findings

**A very large frame can pass the guard page.** The charter assumes that the stack is sufficient and that exhaustion is fail-stop (`E-STACK`). Only programs that use the task runtime are compiled with stack probes (`-fstack-check`, or `-fstack-clash-protection` on Linux). In any other program a function with one huge local that is never touched in order could move the stack pointer past the guard. The front end accepts `Option<[[u8; 65535]; N]>` with a large `N`, for example. On macOS the unmapped region below the main stack is 56 MB. On Linux the first mapping starts at least 128 MB below the top of the stack, so a frame of about 120 MB is needed. Every such program needs more than the 8 MB stack, so it already violates the first half of `E-STACK`. The fail-stop half is not guaranteed for it. Adding the probes to every recipe would close this. That changes the recipe and with it every locked artifact, so it needs its own qualification and was not done here.

**A finished worker is marked dead before the result of its last task is dropped.** In `finish`, `w->dead = true` precedes the drop of the result. This is harmless today. Drop glue only frees memory and decrements counters, so it cannot suspend. It would matter if a destructor could ever block.

**Evaluation order in `vec_insert` is not observable.** The emitted code evaluates the inserted value after it has moved the tail. In Core a value argument is a whole local or a constant, and the validator refuses one that shares a root with an exclusive loan in the same call (`E0905`). The front end refuses `vec_insert(&mut v, 1, v[2])` with `E0652`. A value read from the vector is therefore copied before the call.

**An exported method had no valid C name.** `emit-c --library` wrote a method such as `AmountError::code` as `makoto_…_AmountError::code`, which no C compiler accepts. The [comparison with the interpreter](../formal/search/README.md) found it. A method name now carries the length of each part, as in `makoto_6amount_6amount_6amount11AmountError_code`. The names of plain functions did not change.

No other defect was found.

## What is still needed

The host contracts and the runtime have no proof. The existing evidence is the contract tables, model checks of finite schedules, sanitizer runs and the differential runs in [`formal/search`](../formal/search/README.md). `MEM-01` stays open in the [assurance ledger](assurance-ledger.md).
