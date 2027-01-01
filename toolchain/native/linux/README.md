# Native programs for Linux on ARM64

The same compiler and code generator as for macOS, with an ELF object and a
static executable. The interface is in [CONTRACT.md](../CONTRACT.md),
sections "Machine code" and "Runtime and linking". Experimental, and no
release uses it.

```sh
sh sysroot.sh zig LLVM LLD WORK SYSROOT                # collect the tools and musl, on a Mac
sh sysroot.sh debian SYSROOT                           # or from packages, on Debian
sh ../build.sh native-linux SEED TOOLS                 # the compiler that writes ELF, through C
TOOLS/native-linux < SOURCE > PROGRAM.o
sh build.sh SYSROOT RUNTIME.o                          # compile the runtime
sh link.sh SYSROOT PROGRAM.o RUNTIME.o EXECUTABLE      # make an executable
sh verify.sh SYSROOT EXECUTABLE PROGRAM.o RUNTIME.o    # check one
sh check.sh SEED SYSROOT WORK [PART...]                # test all of this
```

Everything can be built on another system. Only the tests of `check.sh` have
to run programs on Linux, and `RUN` says how. For a Lima guest that sees
`WORK` under the same name:

```sh
RUN="sh $PWD/tests/guest.sh INSTANCE" sh check.sh SEED SYSROOT WORK
```

The guest needs a shell and the usual small tools, no compiler. On ARM64
Linux itself `RUN` stays empty.

| File | Content |
| --- | --- |
| `sysroot.sh` | Copies Clang, LLD, `llvm-readelf`, musl and the compiler's own library into one directory. Downloads nothing |
| `common.sh` | The options of Clang and LLD, and the checks of symbols, sections and the finished image |
| `imports.txt` | The undefined symbols of `runtime.o`, all of them and no other |
| `programs.txt`, `sections.txt` | What a program object may import, and the sections it may have |

The options of the linker are those of the recipe `cc-linux-arm64-musl/1`,
and debug information of the libraries is left out. The runtime is
[runtime.c](../runtime/runtime.c), the one for macOS.

## What differs from macOS

- **Names** have no underscore in front.
- **Stack probes** are 4 KiB apart, because Linux has pages of 4, 16 or 64
  KiB. The guard page of the program's thread has 64 KiB. The functions of
  musl do not probe, and a guard of one page would be easy to step over.
- **The digests** in the section `.makoto.objects` name both objects and also
  every file of the sysroot that the linker gets. A static executable
  contains the C library, so another library is another program.
- **There is no signature.** `link.sh` checks the image instead: a fixed
  address, no interpreter and no dynamic section, no segment that can be
  written and executed, and a stack that cannot be executed.
- **A stack that runs out** ends the program with SIGSEGV, status 139 in a
  shell, and without output.

`verify.sh` establishes what [the one for macOS](../runtime/README.md)
establishes, and no more. It does not show that an object is right.

## Tests

The parts of `check.sh` run at the same time. `KEEP=1` uses the tools and
cases that `WORK` already has.

| Part | What it compares |
| --- | --- |
| `objects` | Every field of a small object as `llvm-readelf` shows it. Larger objects with their Mach-O objects, where only the start of a function with a large frame may differ, and has to be as computed by `tests/same.c` |
| `linking` | Names and directories, refused objects, the influence of the caller, and copies of the scripts without a protection |
| `refusals` | One change to the executable, the program or the runtime at a time |
| `runtime` | Output, errors and status of the runtime with the seed's C, for the cases that `runtime/tests/behaviour.sh` has for macOS |
| `programs` | The programs of `../check.sh` with the seed's C, both on Linux, again with failing allocations. The objects of all of them with their Mach-O objects |
| `faults` | Class and position of every kind of fault, deep and endless recursion, and frames of 13 sizes at a guard page of 4 KiB |
| `compiler` | `toolchain/src` built natively writes the pinned C on Linux and answers every program and refusal as the C build does. The native tools compile themselves on Linux |
| `mutations` | Copies of the backend with one error each, which `objects` or `faults` has to notice |

The heap of `tests/heap.c` gives every block pages of its own and takes them
back at once, so a use after a release stops the program.

## Not covered

- Kernels with pages of 16 or 64 KiB. The code is the same, but the tests ran
  with 4 KiB.
- The suites of `toolchain/bootstrap.sh` on Linux. They need a C compiler
  there. `compiler` compares the answers to the programs of `../check.sh`.
- A sysroot from Debian packages. `sysroot.sh debian` is written for the
  recipe's packages and has not been run.
- Other C libraries. The executable is static, so none of the system is used.
