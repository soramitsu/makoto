# Scheduler and publication controls

From the repository root, with a compiler from this checkout, run

```sh
SCHEDULER_LEAN=required sh formal/native/windows/scheduler_cases/test.sh
```

The production COFF checks and this test use the same two modes.
`sections ClockMachine.lean SchedulerMachine.lean` unpacks both models
without consulting the compiled object. `recipe windows.rs ARCH` prints
the Clang argument vector for `aarch64` or `x86_64`. The
[`literal_string_slice` reader](../../../../std/rust_tokens.spec.mkt)
accepts the two named lists of simple literals and rejects duplicate
signatures, escaped values and computed flags.

The test unpacks the code sections in the two Lean models and writes
the independent COFF fixtures and single edits to a fresh directory.
It sends each case to the same object checker that reads the compiled
services. It also runs the history checker on 59 valid traces and 924
changed ones, and checks 22 path spellings including Unicode names.

For publication, the driver creates actual files and hard links in a
separate directory per observation. The host measures file identity and a
new process reads the contents. The ten expected cuts must pass. Changed
data, early visibility, copied files and an ordinary exit must fail at
five, one, three and ten cuts respectively. The live NTFS probe remains
part of the Windows run.

The proof checks compile the independent FileIO, Scheduler, ClockMachine
and SchedulerMachine models, check their exact axiom logs and run
leanchecker. Without the environment setting, a host missing Lean or
leanchecker runs just the portable file and object checks.
