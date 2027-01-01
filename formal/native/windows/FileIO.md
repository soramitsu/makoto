# Windows file transfers and publication

## Reproduce

On a native Windows host with a local NTFS temporary directory and the
[pinned tools](../../../docs/windows-services.md#reproduce-on-each-native-host)
and [Kamotsu built on the host](README.md#build-the-tools-on-windows),
use `x86_64` or `aarch64` as appropriate.

```powershell
$arch = "x86_64"
$env:KAMOTSU = (Resolve-Path target\makoto\bin\kamotsu.exe).Path
& ./formal/native/windows/sdk_cases/run.ps1 -Architecture $arch
python -B formal/native/windows/scheduler.py --architecture $arch
```

Check the services of generated programs in the shell of Git, with
`WINDOWS_CC` and `CC` set as for the
[build](README.md#build-the-tools-on-windows).

```sh
sh toolchain/recipe/check.sh target/toolchain/makoto-seed.exe windows_services
```

On the audit host, put the [pinned Lean](../../lean/lean-toolchain) and
`leanchecker` on the tool path. Build Kamotsu from the checkout and run
the [full suite](README.md#reproduce-locally) or the focused checks below.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
KAMOTSU="$PWD/target/makoto/bin/kamotsu" SCHEDULER_LEAN=required sh formal/native/windows/scheduler_cases/test.sh
```

## Opening without links

The [runtime](../../../crates/makoto-cgen/src/recipe/windows/fs.h) checks
the complete mode 6 or 7 path before the first lookup. It accepts an
absolute local drive path or a path rooted on the current drive. The root
alone is a directory. Mixed separators, empty components, trailing dots
or spaces, wildcards and non-root trailing separators fail with `-EINVAL`.
The drive namespace and its mapping to the volume are trusted.

After opening the root, the runtime passes one counted UTF-16 component
to [NtOpenFile](https://learn.microsoft.com/en-us/windows/win32/api/winternl/nf-winternl-ntopenfile)
with the preceding directory handle as
[RootDirectory](https://learn.microsoft.com/en-us/windows/win32/api/ntdef/ns-ntdef-_object_attributes).
It requests `OBJ_DONT_REPARSE` and `FILE_OPEN_REPARSE_POINT` and checks
the returned handle's type and attributes. It never reopens a checked
prefix by name. Mode 7 requests write access for a directory flush and
can retry for enumeration using the same parent and flags. A read-only
handle still reports a failed flush. Mode 6 uses overlapped reads.

The [probe](scheduler.py) runs both modes on 22 paths in a temporary
NTFS tree, including a junction in final and intermediate positions, a
missing child under the junction, a Unicode filename, both separators,
invalid paths and the drive root. It checks actual reads, write refusal,
directory enumeration and a flush in the writable test directory. These
are native checks. They assume the host implements handle-relative lookup.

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
slot to force pending I/O. Eight cases cover blocked reads with and
without concurrent close, a blocked write with concurrent close, a
cancellation before submission, a successful read that wins after the
cancellation event, a refused cancellation, a failed wait and a normal
completion. For the submission race the root must finish both setting
the cancellation event and attempting the synchronous interruption
before the reader may call `ReadFile`. For the refused cancellation the
peer completes the real read only after the drain begins.

The probe also supplies four controlled DNS histories. They cover
cancellation, an answer racing cancellation, a failed wait and a lookup
that completes on the initial wait. A racing answer must be freed once.
The failed waits and refused cancellation are injected by the probe.

## Connecting the worker traces to Lean

The probe logs both tasks' worker acquisitions and releases, registration
and submission, cancellation and interruption, waits for completion,
result retrieval and closure of the request event. It checks the identities
of the task, handle and request at the relevant calls. The root can release
its worker for the join while the child finishes the request. The
[Makoto checker](io_expectations/src/main.mkt) checks the exact bytes in case order and allows
that release at each valid position.

The [Makoto generator](io_cases/src/main.mkt) constructs a Lean witness for
each of the 38 distinct accepted records, including the final cancellation
state. The [scheduler proof](Scheduler.lean) reconstructs the observable
characters from transitions. Each record starts and ends with the root
holding the only worker. `Record.history` embeds both tasks in the general
history model. In that model an asynchronous cancellation request requires
a drain before result retrieval, and the completion event must be closed
before worker reentry. The tests reject deleted events, reordered steps
and incorrect interruption markers. The correspondence relies on the
instrumentation and on the assumed atomic worker and registration operations.
It covers these probe histories and gives no bound on time to completion.

The [ordinary C client](../../../crates/makoto-cgen/tests/runtime/windows-services.c)
checks regular files, including a high offset, short reads, failed writes
and preservation of the cursor. The [cursor proofs](FileIO.lean) cover offset reconstruction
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
read-only handles. The [audit](scheduler_cases/README.md) checks all ten expected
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
