# A64 operands

`decode(address, word)` gives the operands of the A64 instructions that occur in the checked code. It is written from the encoding tables and shares no code with SLEIGH, Unicorn or Capstone. The instruction effects and the comparison with SLEIGH therefore keep separate decoders.

An `Instruction` has the mnemonic, the condition, the flag and writeback marks and up to four operands. The names follow Capstone, including its aliases such as `mov`, `cmp` and `lsl`. A word outside the supported classes, or one with an unpredictable register overlap, gives `None`.

`row` prints one instruction as JSON. The test program [`operand_rows`](../operand_rows) does this for a file of little-endian words. Its fixture has 1,052 words of 122 mnemonics with the operands from Capstone 5.0.7, and 40 words that the decoder refuses.

```sh
sh formal/native/reconciliation/operand_rows/test.sh
```

Capstone also marks the source of `mov w, v.s[0]` with a lane size. The decoder does not.
