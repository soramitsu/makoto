# Windows file transfers and publication

## Reproduce

On a native Windows host with a local NTFS temporary directory and the
[pinned tools](../../../docs/windows-services.md#reproduce-on-each-native-host),
use `x86_64` or `aarch64` as appropriate.

```powershell
$arch = "x86_64"
python -B formal/native/windows/sdk_abi.py --architecture $arch
python -B formal/native/windows/scheduler.py --architecture $arch
cargo test --release --locked -p makoto-cgen --lib windows_services -- --include-ignored
```

On the audit host, put the [pinned Lean](../../lean/lean-toolchain)
and `leanchecker` on the tool path and run the [full suite](README.md#reproduce-locally)
or the two focused checks.

```sh
python3 -B -m unittest discover -s formal/native/windows -p scheduler_tests.py
python3 -B -m unittest discover -s formal/native/windows -p file_io_tests.py
```

## Transfers

Each [regular file transfer](../../../crates/makoto-cgen/src/recipe/windows/fs.h)
uses an explicit 64-bit offset and a fresh manual-reset completion event.
The slot remains busy while the task has returned its worker permit.
Sequential reads and writes advance the slot cursor by the completed byte
count. `os_read_at` leaves the cursor unchanged. An asynchronous
[read at EOF](https://learn.microsoft.com/en-us/windows/win32/api/fileapi/nf-fileapi-readfile)
returns zero to the program.

Cancellation sets the task event. During a synchronous call, including
the submission itself, the scheduler also attempts
[CancelSynchronousIo](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-cancelsynchronousio).
A submission can start after that attempt. If it returns pending, the task
waits on both its completion event and its own still-signalled cancellation
event, if set. When cancellation wins or the wait fails, the task requests
[CancelIoEx](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-cancelioex)
for that exact request. It waits for completion and retrieves the
[result](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-getoverlappedresult)
before freeing the event or releasing the slot and borrowed buffer.
Windows can complete a transfer successfully during cancellation. Check
the result before retrying a write. Drivers can delay completion, and
even overlapped calls can block during submission.

The [native probe](scheduler.c) installs a private pipe directly in a test
slot to force pending I/O. It observes the wait, targeted cancellation,
drain and result calls in the probe object. The six cases exercise a blocked
read, a concurrent close, cancellation between the final check and actual
submission, a successful read winning after cancellation won the wait, and
a blocked write with concurrent close. The last case simulates a refused
cancellation and completes the real read only after the drain begins.
The [ordinary C client](../../../crates/makoto-cgen/tests/runtime/windows-services.c)
checks regular files, including a high offset, short reads, failed writes
and preservation of the cursor. The [scheduler proof](Scheduler.lean)
covers the sticky event and forbids re-entering a worker before pending
I/O completes. The [cursor proofs](FileIO.lean) cover offset reconstruction
and movement for all bounded transfer counts.

## Publication and recovery

A writer creating a persistent file in mode 1 or 5 requests
[write-through](https://learn.microsoft.com/en-us/windows/win32/api/fileapi/nf-fileapi-createfilew).
It can still write unaligned byte windows. To publish a fresh name in a
trusted directory, the probe writes a private staged file, checks both
write counts, [flushes](https://learn.microsoft.com/en-us/windows/win32/api/fileapi/nf-fileapi-flushfilebuffers)
and closes it, then creates the final [hard link](https://learn.microsoft.com/en-us/windows/win32/api/winbase/nf-winbase-createhardlinkw).
It flushes the directory before acknowledging publication, removes the
staged name and flushes the directory again. A failed directory flush
after linking can leave the new name visible. A caller should inspect
the names and contents before attempting recovery.

The probe [terminates its own process](https://learn.microsoft.com/en-us/windows/win32/api/processthreadsapi/nf-processthreadsapi-terminateprocess)
after each of these eight steps. The [parent](scheduler.py) reopens
the files and checks the names, exact bytes and file identity. Two
further cases force a file flush and a directory flush to fail with
read-only handles. The [audit](file_io_tests.py) checks all ten expected
observations against the Lean model. Controls reject premature publication,
modified bytes, a separate copy under the final name and a normal exit.

[FileIO.publication](FileIO.lean) quantifies over payloads and finite
operation histories. A visible or recovered final name must hold the full
payload. Recovery after a successful directory barrier retains that name
even if a later cleanup operation fails. The model assumes a single writer,
private paths with no concurrent changes, successful writes of the reported
prefix, a successful file flush that persists data, and a directory flush
that persists prior name changes. It permits loss of an unflushed link.
The process tests keep Windows running. Hardware power-loss behavior,
filesystem and driver guarantees, and correspondence between all compiled
operations and the abstract traces remain assumptions.
