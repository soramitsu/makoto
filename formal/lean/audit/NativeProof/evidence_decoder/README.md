# Native certificate dispatcher and typed readers

Run the following from the repository root with `kamotsu` and the seed
compiler built from this checkout. For the last two commands, prepare the independent Lean modules as described in
[the task list](../../../../../docs/native-proof-tasks.md). Pass
`--lean-path DIR` to select an existing build.

```sh
audit=formal/lean/audit/NativeProof
bash "$audit/evidence_decoder.sh" --schema-only
bash "$audit/evidence_decoder.sh"
bash "$audit/evidence_decoder.sh" --wire
bash "$audit/evidence_read.sh" --ofuda "$archive"
```

The first command compares the generated declarations with
[EvidenceSource.lean](../EvidenceSource.lean). Use `--write` to update
that file deliberately. The [schema observer](../evidence_schema)
checks the canonical writer, declarations and preparation methods.
The [reviewed functions](../evidence_schema/reviewed.mkt.in) include the
dispatch, the return and the profile selection. Only plain diagnostic
string literals can occupy a `FAIL` position. The step and selector
order, payload types, composite dispatch, byte limit and profile
constants determine the Lean source.

The second command compiles `np_check` with its own decoder, profiles and
goal selection against
[synthetic goals and arithmetic](../production/decoder/boundaries.mkt.in),
which record each call. Each [change](changes.json) must alter the
inspected flow and make its specified rejected input pass.
[The routes](routes.json) name each preparation, its profile, its
synthetic prepared goal and its ordinary goal. The generator combines
these routes to check direct, tree, pruned and component dispatch,
identity substitutions, flag changes and weights for competing goals.
It also checks precedence between contract profiles, symbolic erasure,
repeated identities and the permitted uses of lifted products.

The wire run checks the independent Lean encoder on typed controls and
reduces one accepted non-ASCII certificate to its exact bytes in the
Lean kernel. The reader command compares the independent Lean parser
with the decoder and the writer of `toolchain/nativeproof` on accepted
and refused bytes. Repeat `--ofuda FILE` for
additional archives. Every archive needs its adjacent `.evidence` tree.
After checking each address and identity, the observer snapshots the
bytes for both readers. A duplicate name anywhere in the manifest now
causes rejection. The previous Python loader retained the last value.
The regression in [the binding controls](src/bindings.mkt) checks this
with conflicting `status` fields.

[certificate_writer.sh](../certificate_writer.sh) covers the writer and the
decoder for every certificate. Its [lift](../certificate_writer) reads the
Makoto functions of `np_cert` and of its helpers, refuses every form that it
does not know, and prints them as functions of the
[model machine](../WriterMachine.lean). The script compares the result with
[the writer](../CertificateWriterSource.lean) and
[the decoder](../CertificateReaderSource.lean).

* [CertificateWriter.lean](../CertificateWriter.lean) proves that the lifted
  writer prints the canonical bytes of the independent encoder for every
  typed certificate. A vector of the record has fewer than 2^64 entries, every
  reservation succeeds, and a number has at most 20 digits. A refused
  reservation ends the program at the assertion behind it.
* [CertificateReader.lean](../CertificateReader.lean) proves that every record
  that the lifted decoder accepts is the record of one typed certificate.
  `np_check` also compares the bytes with the writer's output. So bytes that
  pass both are the canonical form of that certificate, and the independent
  reader reads the same certificate from them.

The decoder theorem takes two properties of `cert_json::parse` as hypotheses,
`Parsed.texts` and `Parsed.keys`: the strings of a document in valid UTF-8
are valid UTF-8, and an object has no repeated key. They come from reading
the source and are not proved. The script tests them on `np_cert::decode`
alone. It accepts five of the [15 texts](../certificate_writer/texts.tsv) and
refuses five with a repeated key and five with a string that is not UTF-8.
[Three changed copies](../certificate_writer/parsing.tsv), each without one of
the checks, must answer differently for exactly the named texts.

The theorem does not say which bytes the decoder accepts. The wire controls
above test that. With `--mutations` the script changes one
place of the Makoto source at a time. The lift must refuse the change, or the
proof must fail.

Builds run in temporary packages by default. `KAMOTSU` selects the
compiler. `EVIDENCE_SCHEMA`, `EVIDENCE_DECODER` and `EVIDENCE_WIRE` select
prebuilt matching executables. These checks cover the supplied bytes,
observed routes and typed reader agreement. Verifying the source proof
requires the matching release verifier.

## Record of revision 48cecfbf

The first version of these checks observed the Rust decoder with serde.
Nothing runs that comparison any more. Its results were:

* Rust accepted the expected outcomes and call traces for 1,393 inputs,
  including 1,294 preparation controls, across 51 selectors. All 123
  altered checkers accepted the intended negative controls. The source
  lift agreed on 8 positive and 136 negative changes. The generated
  1,527,269-byte Rust harness and 6,406-byte Lean source agreed before
  updating the attribution comments.
* All 198 Lean encodings matched byte for byte, including the separately
  reduced theorem. The readers agreed on 1,405 controls and accepted
  1,647 retail_trace and 1,705 boot_monitor certificates. Both readers
  received the same 4,757 files in the same order as the earlier run.
  The verdict comparison agreed on 5 accepted and 27 rejected runs.
  The archive preflight agreed on 91 accepted and 37 rejected inputs.
  Its one additional refusal was the duplicate `status` case above.
* The frozen native release replayed 3,885 obligations. All 783 examples
  agreed between the interpreter and native code. The locked rebuild
  reproduced the executable and Ofuda byte for byte.

The certificate serializer had its own record of the same revision. It
expanded the derived serde implementations of the locked dependencies and
compared them with the source schema:

* 51 selector, 18 step and 10 field serializers matched. The 29 compiled
  cases covered all 65,536 signed 16-bit values and the byte cap, with
  3,245,640 input bytes and 2,196,113 expected bytes.
* Seven altered expansions were rejected. Of six source changes, the
  changed signedness produced different Lean definitions, and the cap and
  four canonical writer changes were rejected.
* [The definitions](../SerdeCertificateSource.lean) generated from that
  expansion and [their proof](../SerdeCertificate.lean) remain as they
  were. They describe that serializer and not the writer of
  `toolchain/nativeproof`, which the reader and wire commands above and
  [the string table](../canonical_strings.sh) observe.
