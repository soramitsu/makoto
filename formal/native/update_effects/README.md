# Streaming updates

```sh
d=formal/native/update_effects
sh "$d/test.sh"
sh "$d/check.sh" "$image" "$core" "$out"
```

Use a Kamotsu built with this checkout's standard library. The launcher
copies the image and Core into a private directory. It asks the checker
to select the complete update bodies in declaration order and runs
[core_tables](../core_tables/src/main.mkt) to resolve calls by qualified
name and compute the location-independent digest. The two reviewed pins
cover the source with and without a prefix operation. The launcher
obtains ranges, bindings and imports from the same bytes, then replays
[ShaUpdate.lean](../ShaUpdate.lean) with Lean and leanchecker. The raw
`compare` mode consumes these intermediate files and assumes the supplied
digest and image projections. Use the launcher to check a real release.

The interpreter checks each saved register, counts all paths through the
outer control flow and requires the final word to call the Darwin failure
import. It validates every byte-loop word, branch and compressor target
before applying the loop summary. It relates the original context words,
abstract output, low sum and possible carry to the final context on empty
and nonempty inputs. When a prefix is rejected the routine cannot access
the context. Three internal controls change the extent comparison, input
register and success result. The callee proofs, valid loans, absence of
address wrap and a stable canary are separate requirements.

The reduced test keeps the names, declaration order, three signed update
bodies and linked ranges from release `2b1150f4`. Only the update bytes and
the guard name remain in the sparse image. The compressor addresses and
failure import are retained as call targets. The fixture compares the
original selected fragment and report, then changes sixteen instructions,
the ranges, loader projections, source selection and digest. To include
call resolution in this reduced test, set `MAKOTO_CORE_TABLES` to the
absolute path of a native `core_tables` executable.
