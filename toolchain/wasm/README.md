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
`wasm_files::generate` and then `check` or `publish`. A function that
returns text returns nothing on success and the reason otherwise.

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

These modules are refused although wasmi 0.40.0 accepts them:

- `return_call` and `return_call_indirect` to a host function. wasmi reads
  the wrong frame there.
- Functions so long that a conditional branch spans more than 32,767
  instructions of wasmi, where wasmi stops the process or loops for ever.
- `memory.grow` by more than 65,536 pages, and `table.grow` without enough
  fuel, stop the generator. In wasmi they return -1.
- A run that repeats 2,500,000,000 instructions that cost no fuel, or holds
  8,388,608 values at once.

## Tests

[cases.txt](cases.txt) has modules written by hand, with the outcomes that
the specification and the limits demand. [wasm_case.mkt](wasm_case.mkt)
describes the notation. [check.sh](check.sh) runs them and then whole
packages, with the same expectations as
[the tests of kamotsu](../../crates/kamotsu/tests/generator.rs).
