# CRC16 prefix and checksum

Use a Kamotsu built from this checkout. For the two linked modes, pass a
Darwin ARM64 library and the Core used to build that image.

```sh
sh formal/native/ccitt_machine/test.sh
sh formal/native/crc16.sh "$checked_library" "$core"
sh formal/native/crc16.sh "$release_library" "$core" --release
sh formal/native/release/controls.sh crc16 "$checked_library" "$core"
sh formal/native/release/controls.sh crc16 "$release_library" "$core" --release
```

The [driver](../crc16.sh) snapshots both files. The native image reader
maps the linked Core entries and requires all 2,048 bytes of the CCITT
table in the file-backed immutable constant section. The Core reader
checks the two functions and their two specification definitions against
the reviewed binding. The [observer](src/main.mkt) follows the instructions
at each cutpoint, checks the stack and wrapper, and compares each affine
transition with an independent bit recurrence. It checks all 1,024 table
entries and treats the previous vector accumulator and input as independent.

The portable test uses the saved linked words, constant table and selected
Core binding. It checks 166 reachable prefix instructions and 11 wrapper
instructions on the checked image, and 162 and two on the optimized image.
It rejects 21 and 20 mutations respectively, including a changed table
that still defines a linear map. Run the two linked control commands to
regenerate the selections from an actual image for every mutation.

The result applies to valid prefix lengths and stable mapped input under
the Darwin ABI. It relies on the instruction model and the supplied Core.
The [separate source audit](../../lean/audit/check_norito_crc16.sh) checks
the source recurrence.
