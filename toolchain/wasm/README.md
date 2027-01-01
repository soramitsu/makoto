# Package generators

This runs the WebAssembly modules that [`[generator]`](../../kotowari/05-toolchain.md)
tables name, in place of the Rust crate wasmi. It ports
`crates/kamotsu/src/generator`. After [bootstrapping](../README.md#start-without-rust):

```sh
sh toolchain/wasm/check.sh                 # build with makoto-seed and check
sh toolchain/wasm/check.sh target/toolchain/makoto-checked
sh toolchain/wasm/build.sh target/toolchain/makoto-seed target/wasm-tools
target/wasm-tools/makoto-wasm generate PACKAGE [--check | --inputs-digest]
target/wasm-tools/makoto-wasm run TOOL.wasm ROOT OUTPUT_ROOT OUTPUT,... [INPUT,...]
```

## Modules

| Module | Purpose |
| --- | --- |
| `wasm_module`, `wasm_body` | Decode and validate a module, and translate its functions |
| `wasm_fuel` | The fuel and the registers that wasmi 0.40.0 would use |
| `wasm_exec`, `wasm_num` | Run a function, with `kamotsu.read` and `kamotsu.write` |
| `wasm_run` | One run of a tool over named buffers, with the limits of the host |
| `wasm_generator` | Pins, digests and the exact lists of files. It touches no files |
| `wasm_files` | Read, compare and publish the files of a package |

A package driver fills a `wasm_generator::Recipe` from the checked manifest.
To replay a package whose bytes it already holds, it calls
`wasm_generator::execute`. For a package on disk it calls
`wasm_files::lock`, passes the open directory to `generate_in` and then to
`check_in` or `publish_in`, and closes it. The functions without `_in` take
a path, which is only safe for a single step. A function that returns text
returns nothing on success and the reason otherwise.

## What is accepted

Integers, references, multiple values, sign extension, mutable globals,
bulk memory, tail calls and constant expressions with integer arithmetic.
Floating point, vectors, atomic instructions, exceptions, 64-bit memories
and a second memory are refused. These are the defaults of wasmi 0.40.0
with the settings of the former host. Its strict limits apply too: 1,000
globals, 10,000 functions, 1,000 segments of each kind, 32 parameters and
results, and 40 bytes for a function on average.

A run has 50,000,000 units of fuel, 32 MiB of memory, 16,384 table
elements, 1,024 nested calls, 32 MiB of input, 16 MiB of output and 64 MiB
of file operations.

wasmi charges for the instructions of its own register machine, after it
has removed copies and folded constants. `wasm_fuel` repeats that
translation, so a module runs out of fuel at the same place. It only
decides amounts. The interpreter runs the validated module itself.

These are refused although wasmi 0.40.0 accepts the module. In the first
two cases it crashes or never ends:

- A tail call to a host function.
- A conditional branch over more than 32,767 of wasmi's instructions, back
  to a loop or after `and`, `or` or `xor` with a small constant.
- `memory.grow` by more than 65,536 pages, and `table.grow` without enough
  fuel. In wasmi they return -1, here they stop the generator like every
  other failed growth.
- A run of more than 2,500,000,000 instructions, or one that holds 8,388,608
  values at once. wasmi takes no fuel for instructions that it removes.

## Files

A file and every directory above it, up to the package, must not be a link.
Outputs are staged in `src/.kamotsu-generate-PID-N` and renamed into place,
and a failure puts the old files back. `generate` holds the same lock on the
package directory as the former host.

`wasm_files::lock` opens the package directory once and returns the handle.
Every later name is looked up in an open directory, so nothing is read from
or written to a directory that takes the place of one in use. New files are
flushed to disk before they are renamed.

## Tests

[cases.txt](cases.txt) has modules written by hand, with the outcomes that
the specification and the limits demand. [wasm_case.mkt](wasm_case.mkt)
describes the notation. [check.sh](check.sh) runs them and then whole
packages, with the same expectations as
[the tests of kamotsu](../../crates/kamotsu/tests/generator.rs).

## Measuring startup

The optional [benchmark](bench.mkt) reads the real copy module once. Each
iteration calls `wasm_run::run` with a fresh machine and checks the output
name, bytes and five units of fuel. The separate `run` command includes
process startup, file reads and publishing a new file.

```sh
work=$(mktemp -d)
fixture=crates/kamotsu/tests/fixtures/generator/copy.wasm
OPTIMIZE=-O2 sh toolchain/wasm/build.sh target/toolchain/makoto-seed \
    "$work/bin" makoto-wasm makoto-wasm-bench
printf '%s\n' 'pub fn answer() -> u8 { 42 }' > "$work/input.txt"
for i in 1 2 3 4 5; do
    /usr/bin/time -lp "$work/bin/makoto-wasm-bench" "$fixture" 2500
    mkdir "$work/out$i"
    /usr/bin/time -lp "$work/bin/makoto-wasm" run "$fixture" "$work" \
        "$work/out$i" src/out.mkt input.txt
    cmp "$work/input.txt" "$work/out$i/src/out.mkt"
done
```

On macOS, `-l` reports retired instructions. On hosts without this option
use `-p` alone. For short batches, increase the count to resolve CPU time.
