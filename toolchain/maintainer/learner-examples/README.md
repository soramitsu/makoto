# Checking examples in learned packages

The [launcher](../../learn/plane/learn.sh) checks the locked package with
the pinned checked compiler. Some valid examples take a Boolean first
argument or return an unsigned array from scalar arguments. When the
compiler marks an example unsupported, the launcher builds a private
copy with [two extra cases](compiler.patch) in the example selector.
The argument reader, result checks and contract evaluation stay the same.
The launcher requires all examples to be supported and runs the package
tests on the same source before publication.

An `admits` example asks whether the contract permits the proposed
result. A `forbids` example asks whether it rules the result out.
The learner checks predictions separately by calling the generated
function with contract checks enabled.

To prebuild the private checker for repeated tests, run from the root
after [bootstrapping](../../README.md#start-without-rust).

```sh
work=$(mktemp -d)
export LEARN_EXAMPLE_TOOLS="$work/examples"
sh toolchain/maintainer/learner-examples/build.sh target/toolchain/makoto-seed "$LEARN_EXAMPLE_TOOLS" check
sh toolchain/learn/general/package-check.sh target/toolchain
unset LEARN_EXAMPLE_TOOLS
```

The build checks the compiler input against the seed qualification and
checks the patched input and checked entry point against separate pins.
The [controls](test.sh) exercise four proposals, a package test and nine
refusals. The private executable is only for the package tests. It does
not replace the checked compiler, establish a proof or qualify a release.

## Named wide integer constants

The [saved function evaluator](../../learn/evaluate/README.md) also
needs the named constants in [the BigInt example](../../../examples/learn-bigint/src/cost.spec.mkt).
When the pinned reader cannot check a package declaring such constants,
the evaluator builds a separate, pinned [extension](constants.patch).
It accepts decimal literals, permits a minus sign only on `BigInt` and
checks declarations even if no function uses them. It resolves named
values in expressions and contract examples. The two extensions are
built independently. Neither modifies the qualified sources.

```sh
work=$(mktemp -d)
export LEARN_CONSTANT_TOOLS="$work/constants"
sh toolchain/maintainer/learner-examples/build.sh target/toolchain/makoto-seed "$LEARN_CONSTANT_TOOLS" check constants
sh toolchain/learn/evaluate/saved-check.sh target/toolchain
unset LEARN_CONSTANT_TOOLS
```

The [controls](constants-test.sh) check four example proposals and ten
failures covering invalid declarations, values and contract examples.
