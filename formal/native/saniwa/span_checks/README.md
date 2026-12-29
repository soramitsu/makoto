# Portable span controls and replay

Build Kamotsu from this checkout. Set `KAMOTSU` for the local generators
when `--kamotsu` selects an older source verifier. Run these commands at
the repository root.

```sh
sh formal/native/saniwa/span_checks/test.sh
python3 -B formal/native/saniwa/verify.py --span-replay \
  "$public" "$writer" "$evidence" "$out/callers"
python3 -B formal/native/saniwa/verify.py --span-transfer-replay \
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
the identities used in both reports. The host in `saniwa/verify.py`
opens the archives, invokes the independent image reader and symbolic
executors, runs Kamotsu, Lean, leanchecker and the Saniwa verifier, and
publishes the accepted receipts. Keep the module closure checks on both
sides of the bridge replay.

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
  replay to the checked callee, source and proof bytes. The host supplies
  compact key-sorted JSON observations from the ordinary readers.

The shell fixture exercises the controls and archive comparisons with
synthetic inputs. Only a matching full replay establishes the result for
a signed archive.
