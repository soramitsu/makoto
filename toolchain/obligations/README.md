# Obligation generator

`core-obligations` reads a checked Core program and writes what has to be
proved about it. The same goals go to the built-in checker and, as Lean
modules, to the Lean profile. Its forms and options are at the head of
[main.mkt](main.mkt). Build and check it after
[bootstrapping](../README.md#start-without-rust).

```sh
sh toolchain/obligations/check.sh target/toolchain/makoto-seed
```

The head of [check.sh](check.sh) names its parts. `programs` has to come first
when other parts are selected by name. The rules are in
[chapter 04](../../kotowari/04-verification.md), and the form of the Lean text
in [appendix A1](../../kotowari/A1-logic-encoding.md).

## When the Lean prelude changes

The digest of a goal covers [Prelude.lean](../../formal/lean/Makoto/Prelude.lean),
so a change of one byte there gives every goal another digest. The pinned
digest is `prelude_digest` in [ob_goals.mkt](ob_goals.mkt). The part `pins`
refuses a stale one. After such a change, review the new goals, then renew the
pin and the stored answers in [golden](golden) and [stored.txt](stored.txt).
Evidence and locks for the old goals do not apply to the new ones.

## Problems in a validated program

The generator expects a program that the Core validator has accepted. Where
the two disagree, it reports `U0002` and gives no list. That is a defect of the
compiler and not of the package.
