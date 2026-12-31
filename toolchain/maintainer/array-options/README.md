# Optional arrays in Copy records

Learn's response-memory example reads a record with a history field
of type `Option<[u32; 2]>`. The pinned compiler can pass this type as
a parameter but rejects it as a record field. [build.sh](build.sh)
applies a [Makoto compiler patch](compiler.patch) in a new directory.
It checks the original source against [the pinned input](../../seed.qualification)
and verifies the hashes of both modified inputs before compiling.
The installed compiler, package resolver and bootstrap snapshot stay
unchanged. This experiment provides runtime checks only. It carries
no source proof or release qualification.

Run from the repository root with a bootstrapped seed, a C11 compiler,
`patch` and either `sha256sum` or `shasum` available.

```sh
work=$(mktemp -d)
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
sh toolchain/maintainer/array-options/build.sh "$seed" "$work/dev" check
```

The default `compile` mode produces both `$work/dev/compiler` and
`$work/dev/checked`. The latter checks contracts at runtime. The `check`
mode also runs [the focused tests](test.sh). To rerun the tests with
AddressSanitizer and UndefinedBehaviorSanitizer on supported hosts, use

```sh
SANITIZE=1 sh toolchain/maintainer/array-options/test.sh "$work/dev/compiler" "$work/dev/checked"
```

## Scope

The field must belong to a `#[derive(Copy)]` record. The compiler uses the
existing optional array layouts for `u8`, `u16`, `u32`, `u64` and `usize`.
Lengths are bounded by 65,535. The parser still rejects `[u64; 0]` in
an option. Empty arrays of the other supported types use one placeholder
slot. Layout checks count the presence flag and payload at each occurrence
within the eight-level and 65,536-slot expansion limits. Payloads of
16,384 elements or more use the existing wide-record stack.

For a local binding, give the result of a field match an explicit type.

```makoto
let peak: u32 = match r.history { Some(p) => p[1], None => 0u32, };
```

For a postcondition that matches the option, pass the field to a function
whose argument is the option and match that argument in `ensures`.
The checked compiler requires a simple selector in that position.
