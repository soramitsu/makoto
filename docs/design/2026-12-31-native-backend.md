# Compiling Makoto to machine code without C

**Design · 31 December 2026 · draft, awaiting the owner**

Makoto programs reach machine code through generated C and the host's C compiler. This document proposes a second route that goes from Core straight to an ARM64 object file, says what stays in C, and gives the order of work. The C route stays. Nothing here changes a release until the owner accepts the decision in section 1.

Line numbers refer to commit `0c804ab3`. `docs/rust-retirement.md` and `toolchain/README.md` had uncommitted edits when read, so their lines refer to the working tree. The plan itself rests on reading and on small probe programs run through a seed built earlier. The states of the stages were added after their checks had run.

## Where things stand

**Exists today**

- The production compiler is written in Rust. It lowers source to Core and emits C from it, through one recipe per target (`05-toolchain.md:2078-2084`, `2421-2464`). All releases are stage S0, and the back end is trusted (`00-charter.md:124`, `132-133`).
- The self-hosted compiler, called the seed here, has no Core. It scans the source text twice and prints C as it goes (`toolchain/src/compiler.mkt:5181`). It keeps its checks at run time, accepts a subset of the language and is experimental (`toolchain/README.md:12-14`).
- The seed starts from generated C and needs only a C compiler. Two generations must then agree byte for byte in C and in the executable (`toolchain/bootstrap.sh:28-47`, `79-92`).
- [Chapter 05 §7.2](../../kotowari/05-toolchain.md#72-path-to-verified-code-generation-future) already names this route as the future path to verified code: Core, then a small control-flow IR, then a limited AArch64 subset, checked against each other (`05-toolchain.md:2413-2419`).

**Built on the same day, experimental**, under the [contract](../../toolchain/native/CONTRACT.md) between the parts ([overview](../../toolchain/native/README.md))

- Typed Core in Makoto, with a C emitter whose output equals the seed's ([core](../../toolchain/native/core/README.md)). This holds for the whole of `toolchain/src`: its C, written from Core, is the pinned snapshot.
- A back end that turns a textual control-flow graph, Flow, into an ARM64 object, Mach-O for macOS or ELF for Linux ([arm64](../../toolchain/native/arm64/README.md)).
- The lowering between them. A Makoto program in the subset becomes an executable without generated C for the program. `sh toolchain/native/check.sh SEED` compares such programs with the seed's C build.
- One runtime object in C and scripts that link and verify an executable for macOS ([runtime](../../toolchain/native/runtime/README.md)) and for Linux ([linux](../../toolchain/native/linux/README.md)).

None of it is part of the qualified toolchain.

**Proposed**: everything else below.

## 1. Proposed decision

D-31 rejected a native emitter because it "would put instruction selection and the ABI ahead of the proof language" (`05-toolchain.md:2083-2084`). That was a matter of order. The proof language now exists, and S3 needs this route.

The highest number in `DECISIONS.md` is D-217, and D-216 does not appear there. The draft uses D-218. The first entry replaces D-31 (`DECISIONS.md:245-246`). The second is new.

> **DRAFT. Not adopted. Awaiting the owner.**

```markdown
- **D-31. Restricted C11 through the system compiler, one recipe per target.** Rejected:
  LLVM as a library (not needed for a bootstrap), a Cranelift-style generator. Amended by
  D-218: a native emitter written in Makoto is added beside the C path.
- **D-218. Core also compiles to machine code without C.** D-31 rejected a native emitter so
  that instruction selection and the ABI would not come before the proof language. The proof
  language exists, and ch. 05 §7.2 names this route as the way to S3. The toolchain gains a
  second back end, written in Makoto: Core, then a small typed control-flow IR, then the
  target's instructions, then an object file. The recipe's system linker makes the executable.
  The first target is `arm64-apple-macos`.
  The C path stays. It is the bootstrap from a C compiler alone, the optimized release path,
  the emitted C interface (D-192, D-201) and the reference for differential tests. Both back
  ends read the same Core (D-30). A construct the native back end cannot compile is refused.
  It never falls back to C without saying so.
  Native output is a development build until the compiler reproduces itself through it and an
  Ofuda can record it. After that a package may select it for a release. Such a release is
  S0, and its Ofuda names the native generator as trusted. `verified_codegen` stays
  unsatisfiable until S3.
  Rejected: LLVM or Cranelift (a large trusted dependency that leaves semantic preservation
  unproved); a linker of our own (the final image must be validated for S3 in any case);
  removing the C path.
```

If it is adopted, the text of `05-toolchain.md` §7.1 to §7.3 needs matching edits, and so does the open part of S3-01 in the [assurance ledger](../assurance-ledger.md), which describes only the route "through the emitted C" (`assurance-ledger.md:629`).

## 2. Stages

The stages are numbered N1 to N8 to keep them apart from the assurance stages S0 to S4. The contract's "stage 1" covers N1 and N2. The recommended order is N1, N2, the first half of N3, the first test of N5, then the rest. The compiler needs only a small part of the runtime, and compiling it is the strongest early test.

The first Makoto program compiled without C comes at N2. The compiler itself comes at N5.

### N1. Typed Core and identical C (built for the compiler and the native tools)

The builder and the C emitter cover `toolchain/src` and the sources of the native tools, with their structs, enums with payloads, options, vectors, `for`, `match` and `?`. The C that they write for the compiler is the pinned snapshot, byte for byte. For the native tools it is what the seed writes.

The writer of canonical JSON is in `toolchain/native/json` ([what it covers](../../toolchain/native/json/README.md)). It covers language 0.1 without companion files.

A program that the seed refuses is refused here too. That needs its own tests, because a builder on typed data accepts more by nature than a translator of text. A sweep over 19 operations and 10 element types found 17 combinations that the builder took and the seed does not.

- **Entry.** The contract settles what byte identity means for facts that Core does not hold. The seed names temporaries after source offsets, copies parenthesised values and chooses its runtime text by scanning tokens (`emit.mkt:427-432`, `compiler.mkt:5083-5099`).
- **Deliver.** The Core data model, a builder from source, a C emitter, and a writer for the canonical JSON of chapter 03 §5.
- **Test.** On a named corpus, the C equals the seed's complete output, and every program the seed refuses is refused. For programs the production compiler can prove, the canonical JSON equals `makotoc emit-core`. Changing one operator, one operand or one branch target in Core must break at least one comparison.
- **Can remove.** Nothing yet. When Core covers everything the seed accepts, the direct source-to-C code in `compiler.mkt`, `expr.mkt` and `statements.mkt` goes.

`makotoc emit-core` proves the package before it prints (`05-toolchain.md:41-46`). A program that faults at run time can therefore be compared only with the seed.

### N2. Scalar ARM64 (built)

Every fault carries a class and a source position. The runtime ignores both, because the seed prints one message for all faults. A test runtime prints them, and `tests/classes.sh` checks 20 kinds of fault.

Loops and recursive functions with `decreases` run with the same check as the seed's C. It needed no new Flow instruction. A measure that could need more than 1024 bits is refused. So are measures with division, conditionals, `as int` or a cast of a sum. Of about 6,900 `decreases` clauses in this repository that use only variables and literals, 21 have one of these forms or list two measures.

Within a block, values stay in machine registers. Between blocks and across calls they are in the frame. There is no other optimization. On this Mac a loop of Collatz steps took about twice the processor time of the seed's C at `-O2`, and the whole compiler 2.7 times as much (N5). A first version kept every value on the stack and was 3 to 10 times slower than that C.

- **Entry.** A fixed Flow 1 text format, including the site and class of each fault, and a fixed C prototype for every shim function.
- **Deliver.** A Flow reader and validator, an ARM64 encoder, a Mach-O object writer, the shim, and the lowering from Core.
- **Test.** Each corpus program gives the same standard output, standard error and status as the seed's build. Operations the seed refuses are checked against `01-language.md` §6.1 at the edges of every type. An independent disassembler must read back every instruction form as intended. Malformed Flow is refused. Dropping an overflow check, swapping the targets of a branch, or zero-extending a signed value must each fail a case.
- **Can remove.** Nothing. For scalar programs the C compiler no longer sees user code. It still builds the shim.

### N3. Memory and data (built for what the compiler and the native tools use)

Flow 2 has slots, addresses, loads, stores and bounds checks, arguments on the stack, and a class and position for each fault. The [contract](../../toolchain/native/CONTRACT.md) holds the one layout for slices, arrays, vectors and options that both back ends use. Large frames touch every page in order. The largest frame in the compiler has 590,160 bytes, of which 589,824 are arrays in its source.

One detail of the layout comes from the seed. A vector of any scalar other than `u8` keeps each element in eight bytes, also a `Vec<u32>` or `Vec<bool>`. The native code does the same, because the requested sizes are compared with those of the C build.

Of the second half, records, enums with payloads, options, vectors, scalars and records passed by reference, and releases on every path are built. Shared values, wide integers, vectors of structs and `#[clear_registers]` are not, and are refused.

Native code releases what a `match` takes out of an option at the end of the arm. The seed's C releases it at the end of the enclosing scope. The set of releases is the same, and the tests compare it for every program, also when an allocation fails.

- **Entry.** N1 and N2 pass. Layouts are written down once, in Makoto, for both back ends. Chapter 05 §11.6 gives the production layouts (`05-toolchain.md:2768-2781`).
- **Deliver, first half: what the compiler uses.** Slices, fixed arrays, `Vec<u8>`, the `Option<u8>` returned by `read_byte`, bounds checks, `eprint_*`, stack-passed arguments and stack probes. The compiler has 84 functions with more than eight parameters, the longest with 16 (`statements.mkt:5366`), and a 128 KiB local array (`compiler.mkt:5138`). Its source in `toolchain/src` defines no `struct` or `enum` and spawns no task.
- **Deliver, second half.** Records, enums with payloads, general options and vectors, drops, shared values, wide integers, and `#[clear_registers]` (D-212). Until a function carrying that attribute can be compiled correctly, it is refused.
- **Test.** The feature suites that `bootstrap.sh:93-110` already runs against a compiler given as an argument. For every type that crosses into C, sizes and field offsets are asserted by the C compiler. An index at the length, an empty slice, a failed allocation and an early return that must release storage are each covered. Unbounded recursion and an oversized frame must stop on the guard page and corrupt nothing (`E-STACK`, `00-charter.md:177`). Allocations are counted, and none may be left over.
- **Can remove.** Per program, the generated C for supported code. The C path stays available.

### N4. The runtime (built for what the compiler and the native tools use)

The native build links one object, made from `runtime/runtime.c`. It holds the entry with its 256 MiB stack, the streams, reallocation and the fault message. Arithmetic, conversions, vectors and slices are instructions or Flow. Its imports have to equal a list of names, and an object that imports anything else does not link.

The seed prints its runtime as C text. The parts differ in how far they can move.

| Part | Today | Proposal |
| --- | --- | --- |
| Checked arithmetic and conversions (`emit.mkt:456-467`) | C text, no library calls | Instructions, from N2 |
| Environment lookup and magnitude arithmetic (`compiler.mkt:5160`, `5164`) | Already Makoto, compiled to C with the program | Compile it like any other module |
| Vectors and slots (`emit.mkt:612-658`) | C text over `realloc`, `memcpy`, `memmove` | Makoto or Flow, calling libc directly |
| Input and output (`emit.mkt:523-530`) | Thin calls to `getchar`, `fwrite`, `printf`, `fputs`, `putchar` | Shim first, then direct calls. Format integers in Makoto and avoid `printf`, whose variadic convention differs on Apple ARM64 |
| Model integers, sequences and maps for run-time specification checks (`emit.mkt:1680`, `1701`) | C text | Port to Makoto. A build behind the proof gate does not need them |
| Files, directories, environment, clocks, random bytes (`emit.mkt:758-801`, `1333-1617`) | C text over POSIX | Stays C. It depends on header layouts such as `struct stat`, on macros and on `errno` |
| Locks and shared counts (`emit.mkt:541-549`) | C11 atomics | Stays C until Flow has atomics with a stated memory model |
| Tasks, parking and the 256 MiB entry stack (`statements.mkt:6247-6367`, `compiler.mkt:5105-5117`) | C text over pthreads and thread-local storage | Stays C |
| TLS and BLS signing (`emit.mkt:810`, `compiler.mkt:5056-5068`) | OpenSSL 3 and blst | Foreign libraries. They stay |
| Production services runtime: `host_io.c`, `host_net.c`, `rt_sched.c`, `rt_switch_*.S`, mimalloc (`05-toolchain.md:2833-2840`) | Hand-written C and assembly. The seed does not use it | Untouched here. Its validation belongs to S3 (`08-roadmap.md:25`) |
| Kernels in `crates/makoto-cgen/src`: SHA-256, CRC-16, CRC-64, UTF-8, big integers | Hand-written C, selected by the production release emitter (`05-toolchain.md:2354-2382`) | Not needed. I found no use of them in the seed's emitter. A native release could link them later as measured components |

- **Entry.** N3's second half for a part that owns memory.
- **Deliver.** One hand-written C runtime file, built as its own object, for the parts that stay. Its content is a build input with a digest.
- **Test.** The host, file, task and network suites pass with the runtime object linked to native code. The object's undefined symbols must match an allowlist, as release imports already do (`05-toolchain.md:2291-2298`). An unlisted import must fail the build.
- **Can remove.** The `print_str` copy of each part that has moved.

The compiler build I inspected on this Mac imports 20 symbols, all from `libSystem`, and no pthread or OpenSSL function. The first test of N5 therefore needs only the first five rows of the table, and of those only what the compiler calls.

### N5. The compiler compiles itself (built)

The natively built compiler, given `toolchain/src`, writes the pinned snapshot: 9,400,195 bytes with the digest `9d6f0b95`. `sh toolchain/native/self.sh snapshot NATIVE` repeats the comparison. It stops at the first byte that differs.

The snapshot took 40 seconds of processor time natively and 15 seconds with the C build at `-O2`, both on a loaded machine. That is fast enough for the tests, so nothing was optimized.

The pin has to belong to the source. If it does not, the script fails, and with the C build as a third argument it says so, and whether the two builds agree. `TOOLCHAIN` selects another copy of the source and its pin.

The native tools compile themselves as well. Built through C, they turn their 1,130,592 bytes of source into an object of 1,179,969 bytes. The executable made from that object writes the same object, and the two executables are identical. `sh toolchain/native/twice.sh TOOLS` repeats this.

Two programs matter here. The existing compiler in `toolchain/src` needs only the first half of N3. The native tools need more: the ARM64 back end uses `struct`, `Option`, `Vec<usize>` and `for`.

- **Entry.** N1 covers every construct in the program being compiled. For the first test below, the first half of N3 is done. For the second, records, options and vectors are done too.
- **Deliver.** A native build of both programs and a script that repeats the tests.
- **Test.** All must hold.
  1. The existing compiler, built natively, emits the pinned snapshot (`toolchain/seed.sha256`) byte for byte, passes the suites in `bootstrap.sh:93-110`, and gives the same diagnostics and status on refused programs as the C build.
  2. The native tools, built through C, compile their own source to object O1. The executable made from O1 compiles the same source to O2. O1 and O2 are identical, and so are the executables.

  A deliberate lowering fault in an operation the compiler uses must break at least one of them.
- **Can remove.** The host C compiler from the daily build of the compiler, apart from the runtime object. It stays in the bootstrap and in these tests.

The first test changes neither the compiler nor its snapshot, so it can run as soon as the first half of N3 works. Keep it permanently. It makes a C build and a native build of one large program agree on its complete output. When the native files join the compiler package, the snapshot changes once, through the documented process.

### N6. Linking and signing on macOS (built)

`runtime/link.sh` writes the digests of both objects into the executable, and `runtime/verify.sh` links again and compares every byte. `runtime/check.sh` tries 90 changes to an executable or its objects, and all are refused.

Recommendation: keep the system linker. An existing compiler build links `/usr/lib/libSystem.B.dylib` and carries an ad-hoc signature written by the linker, and the recipe already counts that signature as part of the artifact (`05-toolchain.md:2439-2440`). A linker of our own would have to write the load commands, the imports from `libSystem` and that signature.

S3 does not need one either. Chapter 05 §7.2 validates "the actual link image", which works on whatever the linker produced (`05-toolchain.md:2417-2419`).

- **Test.** The same object and tools give the same executable twice. Changing one byte of code, one relocation or one import in the executable is refused.
- **Reopen if** building on a Mac without Apple's tools becomes a goal, or validating the system linker's image proves harder than writing one. The smaller answer is then a writer for a single object against `libSystem`. A general linker is not needed.

### N7. Linux and Windows (Linux on ARM64 built)

Linux on ARM64 needed an ELF writer, stack probes every 4 KiB, a list of imports for musl, and scripts that link with LLD ([linux](../../toolchain/native/linux/README.md)). The lowering, the code generator and `runtime.c` are the ones for macOS. The runtime got one line, a larger guard page for its thread, because the functions of musl do not probe the stack.

Every object for Linux is compared with the Mach-O object of the same program. Code, constants, globals, symbols and relocations have to agree. Only the start of a function whose frame has a page or more may differ, and `linux/tests/same.c` computes what it has to be. So a test on one system also says something about the other.

`linux/check.sh` builds everything on a Mac and runs it in a Linux guest. It repeats the comparisons of N2 to N5 there, and the linking tests of N6 with changes to ELF files. On Ubuntu 24.04 with pages of 4 KiB:

- 373 programs agree with the seed's C, also when allocations fail, and 47 runs of the runtime do.
- The compiler writes the pinned snapshot of that day, with the digest `eb42cef4`. It gives the same output, messages and status as the C build for 1,013 programs and 395 refusals.
- The native tools compile their own source to the object that they came from.
- Stacks stop at the guard page, for frames of 13 sizes from 0 to 1,000,000 bytes.
- 96 changes to an executable or its objects are refused, and 19 errors put into the backend are noticed.

A seed program has no arguments, so each tool is built for one target. A later version could read the target from its input.

The suites of `toolchain/bootstrap.sh` have not run on Linux. They compile C, so they need a compiler in the guest. Kernels with pages of 16 or 64 KiB are untested. Linux on x86-64 and Windows are not started.

- **Entry.** N5 on macOS. Nothing in Flow may name a target.
- **What names a target.** Neither Core, `extent.mkt`, `lower.mkt` nor Flow does. A port replaces these parts:

| Part | macOS | Linux ARM64, built | Linux x86-64 | Windows |
| --- | --- | --- | --- | --- |
| Instructions, `arm64/generate.mkt` and `encode.mkt` | ARM64 | The same | A second selector and encoder. Overflow comes from the flags there, and 128-bit products from one instruction | Either |
| Stack probes, `PAGE` and `SMALL_PAGE` in `generate.mkt` | 16 KiB pages, touched in order | Pages of 4, 16 or 64 KiB, so probe every 4 KiB | 4 KiB | 4 KiB, and in order, because Windows commits the stack one guard page at a time |
| Calls | AAPCS64. The backend already gives each stack argument eight bytes, which is the standard rule and not Apple's | The same | Six argument registers | Four registers and 32 bytes of shadow space on x86-64. `x18` belongs to the system on ARM64, and the backend never touches it |
| Object | Mach-O, symbols with an underscore, `arm64/object.mkt` | ELF, with a note that the stack is not executable, `arm64/elf.mkt` | ELF | COFF, with unwind data for every function that has a frame |
| Runtime object | `imports.txt` holds names of Apple's C library such as `___srget` and `___stdinp` | A list for musl | A list for musl | Binary mode for the standard streams, and a thread that reserves 256 MiB. There is no SIGPIPE |
| `link.sh` and `verify.sh` | Apple's linker, ad-hoc signature, section flags of Mach-O | `linux/`: LLD, static musl, no signature | The same | LLD |

- **Order.** Linux ARM64 first: the same instructions with an ELF writer and the standard ABI in place of Apple's. Linux x86-64 next, which needs a second instruction selector. Windows last, on both processors, because it adds PE objects, its own calling conventions and its own stack probes.
- **Deliver.** One object writer and ABI per target. Keep LLD and static musl on Linux and LLD on Windows, as the recipes do now (`05-toolchain.md:2445-2464`).
- **Test.** N2 to N5 on the target itself, plus the image checks the recipe already performs.
- **Can remove.** Nothing. C remains the only path on a target until it passes.

### N8. Validation, and the assurance stages

The native route does not move S1 or S2, and it cannot reach S3 without them. The ledger makes S3 depend on S1-06, S2-01, ARM-04 and MEM-01 (`assurance-ledger.md:627`).

| Stage | What it needs | What the native route contributes |
| --- | --- | --- |
| S1 | Core and its semantics formalised, and the obligation generator proved (`08-roadmap.md:20`) | Nothing directly. Its formal Core becomes the left side of every code-generation proof, so Flow should not redefine an operator |
| S2 | The translation from source to Core validated (`08-roadmap.md:23`) | A second Core builder to compare with the first. Agreement is a test and does not meet S2 |
| S3 | Translation validated per artifact from Core to machine code, with the scheduler and context switch verified or validated (`08-roadmap.md:25`) | The generator can emit its own account of each function: which block and which value went where |

- **Entry.** S1 and S2, plus a formal meaning for Flow and for the instructions the encoder can emit. The existing audits already interpret Core and decoded ARM64 for one library image (`arm64-qualification-inventory.md:3-12`). They are the place to start.
- **Deliver.** For each function, a witness that its Flow refines its Core and that its final bytes refine its Flow, covering layout, calls, progress and faults. For each image, checks of relocations, the entry adapter and the runtime. Saniwa checks the witnesses, and the generator's account is only a hint.
- **Test.** `verified_codegen = true` is accepted for an image whose every reachable function is validated. It is refused after one instruction is changed, when one function has no witness, and when a generator fault is introduced on purpose.
- **Can remove.** The generator, and the linker for validated images, from the trusted base.

## 3. One Core

Chapter 03 allows one Core, read by the interpreter, the obligation generator and the back end (`03-core.md:4-8`). The Core being written in Makoto must be that Core. If it becomes a private IR, the work is done twice.

- **Same bytes.** The canonical form is defined as the serialization of the Rust crate's data model (`03-core.md:477-479`), and builds of one version must produce identical bytes (`03-core.md:504-506`). The Makoto writer meets the same rule and gives the same Core digest.
- **Seed details stay outside.** Token offsets, parentheses and the runtime selection flags go in a separate table that only the C emitter reads. It is not part of Core or its digest. It disappears when the seed's output is next allowed to change and names can follow Core.
- **Capture before deletion.** Before the crates go, store the production Core of the seven acceptance packages and `libraries/norito`, whose Core digests chapter 03 requires to stay fixed (`03-core.md:573-576`), as golden files. After that, chapter 03 has to define the encoding itself instead of pointing at a crate.
- **Checker next.** The self-hosted source checker is "a separate source interpretation" that does not regenerate production Core or statements (`toolchain/README.md:641-643`). Moving its goal generation onto the Makoto Core lets proofs and code speak about the same object. This has more value than any optimization in the native back end and should follow N1.

| Rust crate | Replaced by |
| --- | --- |
| `makoto-core` | The data model and canonical writer from N1, extended to the whole language |
| `makoto-front`, lowering | The builder from N1 |
| `makoto-validate` | A validator over the Makoto Core, also run on every Core the builder makes |
| `makoto-cgen`, C emission | The N1 emitter, extended with checked and release modes. Its optimizations are later passes over Core |
| `makoto-interp` | A Makoto interpreter over Core. It is also the independent reference for both back ends |

This is step 3 of the retirement plan, which asks for diagnostics, artifacts, platforms and locked rebuilds to be compared before a crate is removed (`rust-retirement.md:963-965`). The production C optimizations should not be ported onto the seed's text translator, because that port would have to be repeated on Core.

## 4. Trust

Every stage before N8 is S0. A native back end makes the trusted base different. It does not make it verified.

| Point | Enters the trusted base | Leaves it |
| --- | --- | --- |
| N1, once it replaces the direct translator | The Core builder and C emitter | The direct source-to-C translation |
| N2 to N5, development builds | Nothing in a release | Nothing in a release |
| First native release | Lowering, encoder, object writer and shim | The C compiler, for user code only. It stays trusted for the runtime object. Linker, SDK, `libSystem` and the processor stay |
| N7, per target | That target's encoder, ABI rules and object writer | The C compiler for user code on that target |
| N8 | The formal meaning of Flow and of the instructions, and the reader of the final image | The generator, the linker for validated images, and each runtime part that is validated |

N5 does not remove trust in the C compiler that starts the bootstrap. The first native compiler is produced by a compiler that C built, so a dishonest C compiler could still reach it. Starting from two unrelated C compilers and comparing the results tests that, with or without the native route.

**What a native release must record.** For an executable, the Ofuda decoder reads a fixed set of code-generation fields that includes `generated_c` (`crates/ofuda/src/decode.rs:470`), and readers must refuse unknown ones (`05-toolchain.md:1862-1863`). A native release therefore needs a new schema version with:

- The Core digest, as now, and the digests of the Flow text and of the generated object. `generated_c` is absent.
- A recipe of its own, for example `native-macos-arm64/1`, chosen by the verifier as D-40 requires. It fixes the generator version, linker, SDK, deployment target and signing. The generator itself is covered by the toolchain build digest.
- The digest of each runtime object in `runtime.components` (`05-toolchain.md:2740-2742`), and the C compiler's identity whenever one of them is compiled from C.
- `evidence_kind` unchanged as `trusted-native-rebuild`, since the verifier still only rebuilds and compares. Only N8 introduces a new kind.
- A new assumption, `E-GEN`: Makoto's native code generator preserves the semantics of Core. `E-CC` (`00-charter.md:179`) stays as well, because the linker and C runtime are still used.

Verification step 7 (`05-toolchain.md:2053-2063`) becomes: regenerate Core, regenerate Flow and the object, compare both digests, check the imports, link, and compare every byte. The generator is a pure function written in Makoto, so any host that runs the toolchain can regenerate the object. Only the link needs the recorded tools.

## 5. Why the C path stays

- **Bootstrap.** A new host needs only a C compiler to start (`toolchain/README.md:6-10`). A native-only compiler would need a trusted binary for each platform, and nobody can inspect one as they can inspect C.
- **Optimized releases.** The recipe compiles at `-O3` (`05-toolchain.md:2440`) and the production emitter adds loop, slice and kernel transformations (`05-toolchain.md:2122-2290`, `2354-2382`). The native back end has none of this and plans none before N5.
- **Reach.** Host targets include five operating system and processor pairs (`DECISIONS.md:1392`), and C and Rust programs call Makoto kernels through the emitted C (`DECISIONS.md:1452-1461`).
- **A reference.** Without it, a native code-generation fault has nothing to disagree with.

| Part of the C path | Evidence that would justify dropping it |
| --- | --- |
| C snapshot for bootstrap | Another starting point that a reader can inspect and a new host can build with tools it already has. None is proposed |
| C as the default release path on a target | N5 on that target, a native release that passes the same qualification, and measurements on the project's own benchmarks that meet a limit the owner sets in advance |
| C as the differential reference | S3 for the programs concerned, and a second executable meaning of Core such as an interpreter in Makoto |
| Emitted C interface | The certified library ABI planned for 0.3 (`08-roadmap.md:19`) |
| A C runtime part | A Makoto replacement that passes the same host tests, failures included |

## 6. Risks and questions for the owner

**Risks**

- *Byte identity preserves accidents.* It is a good test of a rewrite and a poor long-term rule. Use it until Core covers the seed's language, then change the seed's names once and drop the side table.
- *More trusted code before S3.* A fault in our encoder is as silent as one in a C compiler and has had far less use. This is why native output stays out of releases until N5, and optional after it.
- *Deeper stacks.* A simple generator keeps more values in memory, so frames may be larger than the C compiler's. The depth at which recursion stops can change. Probes make that a clean stop.
- *"No C" can be overstated.* The runtime, the linker and `libSystem` remain. Tool output must keep describing native code as generated and name its trusted back end (`00-charter.md:108-110`).
- *Divergence between back ends.* Each language feature now has two lowerings. A feature the native side lacks must be refused and listed.

**Questions**

| # | Question | Recommendation |
| --- | --- | --- |
| 1 | Adopt D-218 and the new text of D-31? | Yes. It matches chapter 05 §7.2 and removes nothing |
| 2 | May a native build be released before S3? | Yes, after N5 and the new Ofuda schema, only when the package selects it, and labelled S0. C stays the default |
| 3 | Chapter 06 requires a "bootstrap compiler in Rust" (`06-bootstrap.md:54-55`), while the repository's goal is no Rust. Which holds? | Change the chapter to name the Makoto compiler and its C snapshot. Keep the crates until the comparisons in section 3 have been captured |
| 4 | Chapter 01 says `println` flushes the stream (`01-language.md:637`). The seed does not flush (`emit.mkt:525-530`). Which is right? | The chapter. The production compiler already flushes (`crates/makoto-cgen/src/emit.rs:2536`). Change the seed separately, with a new snapshot. Until then the native build matches the seed, and the difference is listed as known |
| 5 | A checked production build reports the fault's class, obligation and span with statuses 101 to 106 (`05-toolchain.md:2315-2323`, `2810-2811`). The seed always prints one message and exits with 101. Which should native code follow? | Carry class and site in Flow from the start. Print the seed's message while the seed is the reference. Switch to the chapter's form when Kamotsu can build natively |
| 6 | The seed checks `decreases` and invariants while the program runs (`statements.mkt:3873-3907`). The production build proves them and keeps no such guard. Which should native code do? | Keep the seed's checks for unproved source. Omit them only behind the proof gate. Never omit them silently |
| 7 | Write our own linker? | No. Q-1 then needs no name for one. Reopen it under the conditions in N6 |
| 8 | Which target follows macOS ARM64? | Linux ARM64, then Linux x86-64, then Windows |
| 9 | Are `E-GEN` and `native-<os>-<arch>/<n>` acceptable names? | Yes, unless the owner prefers a Japanese name for the back end |
