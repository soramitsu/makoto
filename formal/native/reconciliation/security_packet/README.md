# Security packets

The [security replay](../security_replay.sh) stores its evidence in a packet:
the observations, the security and native records, twelve Lean modules, their
axiom reports and `manifest.json`. This package names the files, describes
the packet and compares it with its manifest.

* `digests PATH...` prints the SHA-256 digest of each file under its name. In
  `security_replay.sh` it leaves out the two pins that depend on this list.
* `expected PINS PLAN MODULE` prints the axiom report that Lean has to give.
* `summary PINS PLAN READERS DIGESTS SECURITY NATIVE` prints the manifest.
* `names RECORD MEMBER` lists the names and digests in a member of a record.
* `check PINS MANIFEST DIGESTS SUMMARY SECURITY MALFORMED` compares a packet
  with its manifest and gives the first difference.
* `run STATUS OUTPUT ERRORS` prints one run of the generated C as JSON.

[pins.json](pins.json) holds the pinned inputs, the Lean options, the order
of the modules and the conclusions of the four new ones. `PLAN` is
[extensions.json](../operand_checks/extensions.json), which has the others.

[readers.json](readers.json) has the digests of both reader sets. `issued`
belongs to the archived packet and stays as it is. `current` has every file
of this repository that takes part in the replay. After a change to one of
them, review it, then renew the table and its pin in the driver.

```sh
d=formal/native/reconciliation
sh "$d/security_replay.sh" --readers >current.json
jq -cS --slurpfile c current.json '.current=$c[0]' "$d/security_packet/readers.json" >readers.json
mv readers.json "$d/security_packet/readers.json"
shasum -a 256 "$d/security_packet/readers.json"  # the value of table= in security_replay.sh
```

Run `sh formal/native/reconciliation/security_packet/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The test needs jq. Its expected values come from the Python replay driver.

With `--controls` the driver changes one file at a time. Only the comparison
of the manifest or of the packet may refuse such a change, and only with its
own reason. A failed copy, a reader that does not run or a reader file that
changed meanwhile ends the run. [driver_test.sh](driver_test.sh) checks this
with stand-ins for the readers, and that both drivers pin their inputs in
each command. It also replaces each program by one that ends with 0 and
prints nothing, which has to end the run. It needs jq and no built reader. It
runs the drivers with `sh` and `bash`, or with the shells that you name.
