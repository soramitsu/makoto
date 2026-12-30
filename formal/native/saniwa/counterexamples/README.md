# Saniwa counterexamples

Run `formal/native/saniwa/counterexamples/test.sh` with a current
Kamotsu and jq. Pass a matching absolute image path and Core path as
two arguments to also regenerate and replay all six families. Use the
pinned Lean toolchain on PATH and a fresh output directory for each run.

To replay one family from the repository root, run this command.

```sh
sh formal/native/saniwa/verify.sh --controls widths "$IMAGE" "$CORE" "$OUT"
```

| Family | Theorems | Observation |
| --- | ---: | --- |
| `guards` | 3 | Conditional return and fatal call |
| `entry` | 4 | Encoder initializer and Boolean reader |
| `widths` | 10 | Counter loop, payload alignment and length calculations |
| `tails` | 7 | Wrapper destination, argument registers and source layout |
| `padding` | 8 | Byte stores, suffix clearing, import and return register |
| `crc-step` | 4 | Streaming checksum byte transition |

Each recipe in the adjacent JSON files starts with a theorem label,
qualified function, word index, operation, expected word and operand.
Relative operations read their input from the observed instruction.
Remaining columns are the concrete arguments or observed bytes and
registers for that family. The loop indices start at the first verified
loop instruction. The tail checks also require rejection of a ninth
argument on each side and of the extended layout enum.

The [Makoto tool](src/main.mkt) selects the retained Core fields and
instruction ranges, checks each edit and emits the Lean refutations.
The [driver](check.sh) sends the altered inputs to the ordinary goal
readers, including the independent symbolic interpreters for the entry,
width and CRC cases. Lean and leanchecker must accept the generated
module before the driver publishes any receipt. The optional
`--receipt FILE` writes the sorted report used by the effect collector.
Never run the changed images.
Use the archive matching the release under qualification.
