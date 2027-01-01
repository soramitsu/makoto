# Native backend

An experimental second route from Makoto source to an executable for macOS
or Linux on ARM64. No C is generated for the program. It is outside the
qualified toolchain, and no release uses it. The
[design note](../../docs/design/2026-12-31-native-backend.md) has the plan
and its state, and the [contract](CONTRACT.md) the interfaces.

```
source -> typed Core -> Flow -> object file -> executable
          core/         lower.mkt  arm64/      system linker + runtime/
```

| Part | Contents |
| --- | --- |
| [core/](core/README.md) | Source to typed Core, its checker, and a C emitter whose output is the seed's |
| [extent.mkt](extent.mkt), [lower.mkt](lower.mkt) | Sizes and offsets of types, and Core to Flow |
| [arm64/](arm64/README.md) | The Flow checker, ARM64 code and the object writers |
| [runtime/](runtime/README.md) | The C that stays: entry, input and output, faults. Also linking and verification on macOS |
| [linux/](linux/README.md) | Linking, verification and tests for Linux |
| [main.mkt](main.mkt) | All of it in one program, from source to object |
| [json/](json/README.md) | Core as canonical JSON |

```sh
sh build.sh tools SEED TOOLS                   # the tools, through C
sh build.sh program TOOLS SOURCE OUTPUT        # a program, without C
sh check.sh SEED                               # native programs against C builds
sh self.sh snapshot NATIVE                     # the compiler, built natively
sh twice.sh TOOLS                              # the native tools compile themselves
sh linux/check.sh SEED SYSROOT WORK            # all of this on Linux
```

`SEED` is the bootstrap compiler that `toolchain/bootstrap.sh` builds, and
`SOURCE` a program framed by `toolchain/input.sh`. A source of one file needs
no frame. The checks need an ARM64 Mac, and `linux/check.sh` also a Linux
guest. `JOBS` limits how many cases run at
the same time.

A program outside the supported subset is refused with a position, a reason
and status 1. The tools never fall back to C.
