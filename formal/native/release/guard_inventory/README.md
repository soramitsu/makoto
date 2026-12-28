# Release guard inventory

Run `sh formal/native/release/guard_inventory/test.sh` with a matching
Kamotsu, jq, xxd and shasum. The fixture checks the exact Lean source
against hashes produced by the previous generators. It exercises a linked
routine, all eight body families, and four kinds of saved-register loan.
Changed function bounds, a missing failure site, incorrect stack offsets,
incomplete or repeated claims and a missing compressor call must fail.

[The guard host](../guard_package.py) binds the image to its Core and
supplies the independent instruction decoder's observations. The Makoto
scanner partitions functions into blocks of up to 80 instructions and
checks each failure site against the complete code stream. The generated
package theorem combines the observed save and reload words with the
frame and write-window claims in entry order. The original hypotheses
remain part of every constituent statement.

[The saved return slot host](../link_slot_memory_package.py) checks the
module and report hashes and extracts the footprint theorem signatures.
Makoto constructs the specializations and rejects duplicate theorem names.
Both hosts submit the generated modules to Lean and leanchecker before
writing reports. Use the root of the existing guard proof directory as
`guards` for these commands.

```sh
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/bodies" --mode bodies --proofs "$guards"
python3 -B formal/native/release/link_slot_memory_package.py --loans-only "$image" "$guards" "$work/loans"
```

The loan command expects `bodies` inside the guard archive. The complete
`guard_package.py IMAGE CORE OUT` run produces that layout automatically.
