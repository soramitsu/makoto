# ARM64 backend

Flow 2 text in, an object file for ARM64 out, Mach-O for macOS or ELF for
Linux. The formats and the
limits of a program are in [CONTRACT.md](../CONTRACT.md), sections "Flow 2"
and "Machine code".

```sh
sh build.sh tool SEED OUTPUT                  # build the backend through C
sh build.sh object BACKEND PROGRAM.flow OUTPUT.o
sh build.sh program BACKEND PROGRAM.flow OUTPUT
JOBS=2 sh check.sh SEED [WORK]                # test all of this
TARGET=linux sh build.sh tool SEED OUTPUT     # the backend that writes ELF
```

The tool reads standard input and writes standard output. A refusal is
`arm64: line N: reason` on standard error, status 1 and no output. Another
tool calls `backend::translate(text, target, out)` instead.

| Module | Content |
| --- | --- |
| `flow.mkt` | Reads and checks one line at a time |
| `check.mkt` | Rules for a whole function or program: jump targets, initialization, frame size, calls, entry |
| `generate.mkt` | Machine code for one function |
| `encode.mkt` | The words of the instructions |
| `object.mkt` | The Mach-O object, and what both formats share |
| `elf.mkt` | The ELF object |
| `backend.mkt`, `main.mkt` | The steps in order, and the tool |

Functions are read, checked and generated one after the other, so only one
is in memory as Flow. Time and memory grow in proportion to the text. The
initialization check is the exception. It takes one step for each block and
64 registers that a block other than the first one needs from elsewhere,
and refuses a function with more than 2^31 steps.

## Generated code

There is no register allocation across blocks. Within a block, values stay
in `x8` to `x15`, and in `x0` to `x7` for parameters until the first call. A
value goes to the frame only if it is needed after that. The parts that keep
frames small:

- A register that is written once in the function, by `const` or `addr`, has
  no place in the frame if at most three instructions compute it again.
- Registers whose values end within a block share places. A register that
  carries a value between blocks has one of its own.

Conditional branches reach 1 MiB. A function where that is not enough is
generated a second time, with branches that reach 128 MiB.

## Tests

| Script in `tests/` | What it compares |
| --- | --- |
| `sweep.sh` | Every operator at every type, also with constants and in branches, with 128-bit arithmetic after chapter 01, section 6.1, and with the seed's operators |
| `programs.sh` | Whole programs with the seed's C, faults with the seed's message and with their class and position, and endless recursion with the guard page |
| `cases.sh` | Memory, blocks of bytes, calls, faults and random programs with `interpret.c`, an interpreter that shares nothing with the backend |
| `encodings.sh` | Every form of instruction and a whole object with the system disassembler |
| `refusals.sh` | Invalid programs, truncated files and files with one change with the expected message |
| `mutations.sh` | Copies of the backend with one deliberate error, each of which one of the others has to notice |

`refusals.sh` also translates every valid program for Linux. The object and
the code for Linux are tested in [linux/](../linux/README.md).

The scripts need Xcode and an ARM64 Mac. `mutations.sh` builds the backend
once for every error and takes most of the time.

## Not covered

- The machine code is not optimized beyond one block. There are no loops
  with values in registers.
- `copy` of blocks that overlap in part is an error of the producer. It is
  not detected.
- No test reaches the limits of 2 GiB of machine code and 4 GiB for the
  object.
