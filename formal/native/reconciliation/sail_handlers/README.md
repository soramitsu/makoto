# Sail handler checks

Run both portable fixtures with Kamotsu from this checkout and jq.

```sh
d=formal/native/reconciliation
sh "$d/sail_arguments/test.sh"
sh "$d/sail_handlers/test.sh"
```

The first fixture builds six C decoders and checks all 1,036 dispatch
clauses under both exit conventions. The second reads the reserved
projection, 971 sites and seven groups of generated Lean sources. It
checks two reports with different temporary names and compares both
against the same body bindings and independent probe results.

For the authenticated inputs use the [reproduction commands](../regenerated-sail.md).
The [handler driver](../regenerated_handlers.sh) uses the same symbolic
observers as the body and memory checks. It selects the old or new
pinned model before reading C. The steps are in
[handler_host.sh](../handler_host.sh). The Makoto reader
requires each generated module to equal the replayed source, checks the
observation fields independently of the C body hashes and writes the
canonical report. The archive reader binds those hashes to the two
emissions and requires the same tag order, requests and export hashes.

The original and native readers agreed on 62 archive refusals and 14
missing or altered Lean inputs. With modeled symbolic results and the
actual C decoder regions, each command produced the same 58,279 bytes
as its predecessor. Both refused an unknown flag, missing argument,
existing output and altered model. These checks do not establish a new
historical capture or a new proof of the observers' semantics.
