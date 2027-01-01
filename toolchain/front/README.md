# Front end

`makotoc emit-core [--message-format human|json] [--std DIRECTORY] [PACKAGE]`
checks a package and prints its Core program as canonical JSON. It proves
nothing. `kamotsu check` proves the same Core. Build and check the front end
after [bootstrapping](../README.md#start-without-rust).

```sh
sh toolchain/front/check.sh target/toolchain/makoto-seed
```

The head of [check.sh](check.sh) names its parts and says where the stored
answers come from. [fr_state.mkt](fr_state.mkt) describes the order of the
modules, [fr_program.mkt](fr_program.mkt) the order of the passes, and
[fr_codes.mkt](fr_codes.mkt) has every diagnostic code. The rules are in
chapters [01](../../kotowari/01-language.md),
[02](../../kotowari/02-specification.md) and
[03](../../kotowari/03-core.md) of the specification.

## Payload enums without `derive(Copy)`

Source code needs `#[derive(Copy)]` to use a payload enum again after it was
passed by value. Core has no such mark: an enum whose payloads are all Copy is
Copy there. [fr_exec_drops.mkt](fr_exec_drops.mkt) therefore turns each move of
such an enum into a copy when it writes the releases of owned values, also
inside an array or an `Option`. The moves of the source are checked before
that, so a second use in the source is still refused. Enums without payloads,
enums with `derive(Copy)` and values that own memory keep their moves.

The obligations come from this Core. The change adds no assumption and no proof
rule. Removing `derive(Copy)` from a public enum is a breaking change for
`kamotsu compat`, although Core does not show it.
