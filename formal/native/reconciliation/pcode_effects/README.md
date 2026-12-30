# SLEIGH p-code

This library compares the [instruction effects](../instruction_effects) with the p-code that Ghidra's SLEIGH engine gives for the same word. It replaces `Model`, `State`, `arithmetic`, `user_op` and `compare` of `isa_sleigh.py`.

[`translate.cc`](translate.cc) is the only foreign part. It loads the compiled AARCH64 language, looks up registers and prints the untouched p-code of one word as a JSON row. The engine's translation is the evidence here, so a model of it in Makoto would not be independent. [`engine.sh`](engine.sh) compiles the engine from the C++ sources in an installed pypcode 4.1.0 package and checks the digests of the language files. It leaves `engine.json` with the package version and the digests of the `.pspec` and of `translate`. The function `sleigh` of [`observe.sh`](../isa_checks/observe.sh) checks this record, the program and the `.sla` before every translation.

```sh
sh formal/native/reconciliation/pcode_effects/engine.sh SITE_PACKAGES/pypcode "$work/engine"
```

`compare` runs the p-code symbolically, follows both sides of a branch inside an instruction, and asks Z3 for a state in which a register, a flag, the next address or a memory access differs from the effects. An unmodeled operation, an undefined local value, a write to the upper half of a Z register or an undecided query is a refusal.

The test program [`pcode_checks`](../pcode_checks) has a fixture of 97 words and their p-code. The verdicts are those of the Python comparison. Give the output directory of `engine.sh` as the third argument to translate the words again.

```sh
sh formal/native/reconciliation/pcode_checks/test.sh "$Z3" [EXECUTABLE [ENGINE]]
```
