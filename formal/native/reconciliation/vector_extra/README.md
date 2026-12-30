# AdvSIMD extension observations

Run the fixture with Kamotsu built from this checkout, jq, awk, xxd
and shasum. A frozen executable can be supplied as the first argument.

```sh
sh formal/native/reconciliation/vector_extra/test.sh
```

The test uses all 66 extension selectors and the four register inputs
from the [trial generator](../simd_trials/README.md). Two synthetic
conversion controls exercise successful and faulting rows. Further
mutations change a register, a fault code, the conversion decision,
the frame count, the extension name and the instruction table.

## Inputs

Run `vector_extra WORDS SEEDS HARDWARE CONVERSIONS`.

* `WORDS` contains up to 3,420 JSON arrays of five fields. The fields
  are the instruction word, SEE tag, operation, indexed-element flag
  and conversion class. The classes are 0 for other instructions,
  1 for admitted conversions and 2 for reserved conversions.
* `SEEDS` contains four little-endian frames of 15 64-bit words.
  Each holds X0–X3, both halves of V0–V3, NZCV, FPCR and FPSR.
* `HARDWARE` supplies one 64-bit fault indicator and the observed
  frame for each instruction, in order, for each seed.
* `CONVERSIONS` supplies the independently computed frame for each
  admitted conversion, in the same order.

The output begins with an array of selector decisions in JSON. Ten
binary groups follow, each containing one input frame and a sequence
of requests for `simd_trials groups`. Each request has a word, a tag
and an expected result frame. The JSON and each binary group have a
little-endian 64-bit byte length prefix.

The four ordinary groups combine direct hardware observations with
independent single-instruction models for I8MM, SM3 and SM4. BF16
uses six separate frames to keep the input values and results exact.
Each BF16 selector appears three times across the conversion and
arithmetic groups. A fault must preserve every input register. The
reader checks that admission is consistent across all four seeds.

## Comparison boundary

To reproduce the archived hardware digest from a local capture, the
comparison fixture substituted the recorded CPU's SIGILL behavior for
96 BF16 and 84 I8MM observations that succeeded on the local CPU. The
[driver](../integrated_float_trials.sh) retains the original digest check
and rejected the unaltered local capture. Both implementations agreed
on 2,341 admitted selectors, 1,079 rejections, all 1,363,440 bytes of
decisions and requests, and another 2,000 varied extension cases. They
rejected 70 negative controls. All 7,825 instruction streams and trace
hashes matched the previous generator.

With local decoder bodies from the `d65d3d27` C model, both readers
produced the same report digest starting with `0ead840a`. Lean checked
11 declarations and rejected all ten false controls. The local reports
failed the archived `db3ff2e7` pin. The [full trial](../concrete-vector.md)
still requires the matching authenticated model and both Arm links.
