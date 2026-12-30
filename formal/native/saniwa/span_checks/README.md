# Portable span controls and replay

Build Kamotsu from this checkout. Set `KAMOTSU` for the local generators
when `--kamotsu` selects an older source verifier. Run these commands at
the repository root.

```sh
sh formal/native/saniwa/span_checks/test.sh
sh formal/native/saniwa/verify.sh --span-replay \
  "$public" "$writer" "$evidence" "$out/callers"
sh formal/native/saniwa/verify.sh --span-transfer-replay \
  "$public" "$ofuda" "$artifact" "$out/transfers" \
  --package "$package" --kamotsu "$kamotsu" --evidence "$transfers"
```

The first replay needs the public and EncoderSpan receipts with their
retained proof directories, along with the pair of Saniwa decision objects.
The transfer replay needs the same public archive and its exact signed
artifact and source closure. Omit `--evidence` to produce a fresh transfer
bundle. Supply `--policy` and `--reviews` together when needed by the
matching source verifier. The two evidence families are distinct.

The Makoto package checks the linked machine and source changes, generates
the Lean counterexamples, exchanges the encoded proof objects and checks
the identities used in both reports. The [driver](replay.sh) opens the
archives and runs the native image, Core and writer readers, Kamotsu,
Lean, leanchecker and Saniwa. The transfer check rebuilds the callee
and compares the module closure before and after compiling the bridge.
Use the pinned Lean library that generated the archived objects.

* `callers` and `transfer` consume the original image, its checked file
  ranges and a control ordinal. Each packet contains a JSON line followed
  by a complete private image. The file offset and virtual address can
  differ. A change must fit in its own function.
* `source` changes the signed `encoder::advance` failure update. `proof`
  renders both changed caller propositions in field then bytes order.
  `exchange` requires two distinct proof objects and preserves all
  other data. The independent check must fail with W0103 and report
  that the evidence goal differs.
* `bind`, `replay` and `receipt` compare the decision replay to the
  instruction theorem. `callee`, `objects` and `summary` bind the transfer
  replay to the checked callee, source and proof bytes. The `packet` command
  assembles key-sorted observations from the reader outputs.

The shell fixture exercises the controls and archive comparisons with
synthetic inputs. Only a matching full replay establishes the result for
a signed archive.
