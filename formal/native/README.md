# Checking the linked Norito ARM64 code

The verifier takes a Darwin arm64 Mach-O library and the Norito source certificate. It regenerates canonical Core, reproduces the linked image byte for byte, replays the source proofs, and checks properties of the instructions in that image. Its coverage report lists every Core entry, its normal-return proofs and the properties still open. A separate input accepts the executable used in the Rust comparison.

For signed Norito revision `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, the combined run accepted the 2,747 source obligations, normal-return evidence for 147 of 147 concrete Core entries, and the three compiler-generated routines. The 150 linked routines contained 11,400 instructions. Their call graph permits at most four nested internal calls and 131,504 bytes of combined internal stack. The library SHA-256 was `8b7d60b4db8da6fb86848be448c5a9b19cabe80372f3c04439911d63d0360f44`. With the measured executable supplied, the run also checked the complete compact String encoder and its prefix and CRC64 callees. All 182 benchmark case/process medians favored Makoto on both clocks. [Benchmark method and timings](../../examples/norito/benchmark/typed.md)

## Reproduce the checks

On Darwin arm64, use the compiler and Kamotsu build that produced the Ofuda, the signed library checkout, Apple Clang, Python 3.11 or newer, and the Lean toolchain pinned by the repository. Build the Lean libraries with `(cd formal/lean && lake build)`. The [Norito source verification guide](../../libraries/norito/README.md) gives the commands for producing the certificate and Core artifact.

Run the following at the Makoto repository root. Set `compiler` and `kamotsu` to archived executables when replaying an older, toolchain-bound certificate.

```sh
work=target/norito-native
compiler=target/release/makotoc
kamotsu=target/release/kamotsu
python3 formal/native/norito.py build --compiler "$compiler" --out "$work/rebuild"
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance \
  --makotoc "$compiler" --processes 7 --samples 31 --mib 4 --prevalidated-sweep \
  --save-binary "$work/string-benchmark" 2>&1 | tee "$work/string.log"
python3 formal/native/norito.py verify --compiler "$compiler" --kamotsu "$kamotsu" \
  --image "$work/rebuild/library.dylib" --benchmark-image "$work/string-benchmark" \
  --benchmark-log "$work/string.log" --require-entries --out "$work/verified"
```

`coverage.json` binds the report to the presented image, Core and Ofuda. A successful ordinary run means every recorded check passed. `--require-entries` checks coverage of all concrete Core entries. An optional `--benchmark-log` checks every case on both clocks against the saved executable digest. `--replay-core` accepts a prior `core-proofs/core-results.json`, and `--replay-frame` accepts a prior `prepared-frame` directory. Both modes regenerate the obligations and check retained refutations against the new CNFs.

`--require-complete` additionally requires package-wide functional refinement and returns a failure while it is open. The report identifies a separate proof directory for each successful run. It contains the concrete library, source certificate, source evidence directory, canonical Core, individual proof modules, portable native evidence and verification-source digests. The artifact check runs offline and adds no instructions to the timed code.

## Replay native evidence in Saniwa

The qualification generates thirteen portable A2 objects. Five cover the exported entry adapter and four closed Unit functions. The other eight compare canonical Core to the linked routines for byte equality, iterator bounds, boolean writes, fit and width predicates, Unicode scalar validity, array stride and Text length. Their goals include termination and equality of observable results on the modeled ABI domains. The boolean writer also compares the final value at an arbitrary caller-memory address. The two symbolic interpreters and the Mach-O reader generate the statements. Saniwa independently elaborates them and checks every supplied proof term against its own base. Each object's identity binds its goal, final image, canonical Core and source Ofuda. These objects establish part of the package's native witness.

To independently replay an archive from the combined command above, run the following from the repository root. Kamotsu first regenerates and rechecks the source obligations using the adjacent `norito.evidence` directory. Saniwa then checks the thirteen native proof terms with a freshly constructed base.

```sh
proof=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["proof_directory"])' "$work/verified/coverage.json")
archive="$work/verified/$proof"
python3 formal/native/saniwa/verify.py replay --kamotsu "$kamotsu" \
  --image "$archive/library.dylib" --core "$archive/norito.core" --ofuda "$archive/norito.ofuda" \
  --evidence "$archive/saniwa-native/native.a2.json"
```

The same command with `produce` writes a new bundle after every proof passes. A full qualification can consume a saved bundle with `--replay-native-a2 PATH`. To run the negative controls against the native proofs, invoke `formal/native/saniwa/mutations.py` with the same image, canonical Core, Ofuda and evidence arguments.

## What the verifier checks

* The library exports a retained address table for every concrete Core function. The reader checks the export trie, table bytes, rebases, symbol addresses and function boundaries. The immutable instruction and constant sections have no loader fixups. The separately linked benchmark has its own image digest and specialized instruction paths.
* For every library routine, the Lean flow checker decodes the instruction words, follows all normal branches, checks call destinations, and establishes a 16-byte aligned stack invariant. It verifies restoration at each normal return and tail call. A second kernel-checked invariant bounds total stack consumption along any chain of internal direct calls and tail calls. It combines each instruction’s live stack depth with its actual callee’s bound. This property covers arbitrary-length paths. It depends on returning callees obeying the ABI.
* The generic translation validator interprets Core and lifts ARM64 instructions into symbolic equations for values and memory. It reports the input domain of each result. Decoder checks include malformed encodings and result discriminants where their source contract admits those inputs. Several routines have independent proofs from two methods. [Core translation and proof replay](core_proofs.md)
* The dedicated checks cover CRC folding, literal CRC-16, NEON UTF-8, owned text, binary framing, collections, backpatches, and SHA-2 initialization, compression, streaming and finalization. They check the corresponding linked instructions, data tables, calls and ABI layouts. CRC64 is bound to the Ukehi definition of Norito’s wire checksum. The output records which routines and specialized paths each check covers.
* The timed encoder has a separate proof from entry to return. Its preflight covers all 64-bit stored lengths, alignments and capacities. On valid disjoint buffer loans, the successful instruction paths write the compact length prefix, text, schema, layout flags, zero padding and CRC64-XZ and return the exact frame size. Both rejection paths return zero and preserve caller memory. The verifier checks the two specialized callees in the measured executable.
* Every transfer to the checked diagnostic writer and process exit belongs to one of 103 matched blocks. The instruction proof checks the stderr binding, exact message address and length, write and exit targets, and exit status. The linked messages cover 83 distinct certified Core obligations with their original source spans. A branch into the middle of a diagnostic is rejected. Under the Darwin `fwrite` and `exit` contracts, the proof establishes which bytes the program submits to stderr and which status it passes to `exit`. Lean also proves that every finite execution issues at most one diagnostic write, and every normally returning execution issues zero. For both SHA rotate functions an additional theorem checks, for every 32-bit count, that the machine selects the exact failing source shift or continues normally. Other diagnostic blocks have rendering and source call-graph checks. Their guard-to-source correspondence remains open.
* The exported library entry adapter returns the signed synthetic Unit entry’s status of zero and preserves caller memory, SP and X1–X30.

Each check uses the instruction and ABI semantics in this directory. Some specialized checkers match reviewed instruction sequences or signed Core shapes. Others translate each reached operation or symbolically execute it. The trusted base includes these lifters, the Mach-O reader, Lean’s kernel and the specified Darwin ABI, library-call and memory semantics. Source contracts and valid loans supply bounds and disjointness. Hardware must implement the modeled instructions. The qualification applies to the reproduced Darwin arm64 image. Package-wide S3 also requires composition of all call domains, a single argument for normal progress or matching source-fault observations, and Saniwa replay of the complete native witness for the shipped artifact. The source certificate remains at S0.

## Release-mode library

The release checker runs `makotoc emit-c --release` for the same canonical Core, compiles a separate Darwin arm64 library and replays the source Ofuda. It verifies control flow, stack usage, the CRC64 helper and its slice wrapper, eighteen Core equivalence proofs and thirteen Saniwa native objects. On this revision all 11,141 instructions in 150 release-mode routines passed the control-flow and stack checks. The combined return proofs cover 23 distinct Core entries and the report names the 124 remaining entries. The release image SHA-256 was `7995f3124b32156b99df2491570ee8afc434de10da7570d2467cb9b6b93213a3`. The timing table above belongs to the independently identified checked-mode executable.

```sh
python3 formal/native/release/verify.py --compiler "$compiler" --kamotsu "$kamotsu" \
  --out "$work/release-verified"
```

Supply `--image PATH` to require byte-for-byte reproduction of a presented release image. `--replay-scalar PATH` and `--replay-native-a2 PATH` check existing proofs against freshly regenerated obligations for that specific image. The `proof_directory` in `release.json` contains the source proof objects, linked library, generated C and native evidence.

## Negative controls

The controls change linked code or metadata and require the appropriate checker to reject the change. They operate on temporary copies. The following exercise the library image and the timed encoder.

```sh
python3 formal/native/image_tests.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/core_mutations.py --core "$work/rebuild/library.core.json" --object "$work/rebuild/library.dylib"
python3 formal/native/prepared_mutations.py "$work/string-benchmark" "$work/rebuild/library.core.json"
python3 formal/native/frame_mutations.py "$work/string-benchmark"
python3 formal/native/sha_mutations.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/package_closed_mutations.py "$work/rebuild/library.dylib" "$work/rebuild/library.core.json"
python3 formal/native/faults/mutations.py --image "$archive/library.dylib" \
  --core "$archive/norito.core" --ofuda "$archive/norito.ofuda"
python3 formal/native/rup_tests.py
```
