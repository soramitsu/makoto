# C runtime and linking of native programs

The interface is in [CONTRACT.md](../CONTRACT.md), sections "Machine code"
and "Runtime and linking". The scripts here are for macOS on ARM64 with
Xcode. [linux/](../linux/README.md) builds the same `runtime.c` for Linux.

```sh
sh build.sh OUTPUT.o [SOURCE.c]              # compile the runtime
sh link.sh PROGRAM.o RUNTIME.o OUTPUT        # make an executable
sh verify.sh EXECUTABLE PROGRAM.o RUNTIME.o  # check one
sh check.sh SEED [WORK]                      # test all of this
```

The first three exit with status 0, with 1 and a message for a refusal, and
with 2 for wrong arguments. `link.sh` and `verify.sh` need less than half a
second of processor time each, also for an object of 1.8 MB.

| File | Content |
| --- | --- |
| `runtime.c`, `runtime.h` | The runtime and its prototypes |
| `imports.txt` | The undefined symbols of `runtime.o`, all of them and no other |
| `programs.txt` | The symbols that a program object may leave undefined |
| `sections.txt` | The sections that a program object may have, with their flags |
| `common.sh` | The checks of symbols and sections |
| `tests/faults.c` | A runtime for tests. A fault prints `fault <class> <position>`, both as numbers |
| `tests/entry.mkt`, `tests/entry.c` | One program for the seed and for the runtime alone |
| `tests/program.flow`, `tests/program.s` | One program object from the backend and from the assembler |
| `tests/tamper.c` | Changes one part of an object or executable |

## What stays in C

- **Input and output.** Buffers, locks and errors are those of the C library,
  so the output is the seed's byte for byte, also when a write fails.
  `printf` stays for numbers for the same reason.
- **The entry.** It makes a thread with a stack of 256 MiB. The waiting
  thread blocks every signal. Otherwise it would receive the signal of a
  write to a closed pipe, and the program could still print a fault.
- **The fault exit**, which writes the buffered output.

Reading differs from the seed in one point. `mk_read_byte` uses
`getchar_unlocked`, because only one thread reads. 100 MB take 0.2 seconds of
processor time instead of 2.2. Both functions use the same buffer and refill
it with the same function of the C library.

## What a check establishes

`build.sh` uses fixed options and no builtins, so the imports are the
functions that the source names. The object holds no path and no time.

`link.sh` refuses a program object that

- imports a symbol outside `programs.txt`,
- defines an external symbol other than `_mk_entry`. A program that defined
  `_fwrite` would receive the runtime's calls,
- has a section outside `sections.txt`. The flags count as well, because the
  linker recognizes a constructor by its type and not by its name.

It then links twice under different names and compares the results. It puts
the SHA-256 of both objects into the section `__TEXT,__objects`.

`verify.sh` links the objects again and compares every byte. Status 0 means
that the executable is exactly what this linker makes from these two objects.
Any other byte in the executable or in either object is refused. Most changed
relocations do not link or change the code. For some only the digests differ.

It does not establish that

- **the objects are right.** The digests bind the executable to the objects
  given to `verify.sh`. If an object and the executable were changed
  together, it accepts them. To check `runtime.o`, build it again and compare.
  To check a program object, compile the program again,
- **the code is safe.** The lists name what the linker must resolve. Machine
  code can still call the system directly,
- **another Xcode agrees.** The version of the SDK is in the load commands.
  After an update `verify.sh` refuses older executables.

Trusted are the C compiler, the linker, the SDK, the shell and the system
tools that the scripts call.

## The caller's environment

`build.sh`, `link.sh` and `verify.sh` start again without the caller's
variables and functions, so an exported function, `PATH`, `PERL5OPT` or
`SDKROOT` changes nothing. `TMPDIR` is kept, and it decides only where
temporary files are. The first argument `--clean` marks the second start.
Whoever passes it by hand skips the restart. That gives them nothing new,
because the one who writes the command line can also run another script. A
file with this name needs `./` in front.

The restart is the first command of a script, so it cannot help if the shell
does not get that far. With `SHELLOPTS=noexec` or `SHELLOPTS=onecmd`, `sh`
runs no command of any script and returns 0. If somebody else controls the
environment, start the scripts with `/bin/sh -p`, which ignores `SHELLOPTS`
and exported functions. Do not start them with `bash`, which runs the file
in `BASH_ENV` first.

## Tests

`check.sh` runs three suites. `BACKEND` names a built `arm64` tool and saves
its build.

- `behaviour.sh` compares output, errors and status with the seed's C for
  closed, read-only and full outputs, closed pipes, missing input, reading
  after the end, NUL bytes and faults.
- `linking.sh` tests names and directories, refused objects, the influence of
  the caller, and copies of the scripts without a protection.
- `refusals.sh` changes one part of the executable, the program or the
  runtime at a time.

A full disk is imitated by a limit on the size of files. A linker that gives
two different results is imitated by leaving out an option.
