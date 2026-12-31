# 05 — Toolchain

## 1. Pipeline

```
 *.mkt, *.spec.mkt, *.proof.mkt
        │  parse                                       Makotoc front end
        ▼
       AST ──▶ Misogi (format)      ──▶ Harae (lint)
        │  resolve, type- and mode-check
        ▼
   typed program
        │  ownership, loans, effects, capabilities      Shimenawa, Komainu
        │  lower
        ▼
  Makoto Core (one linked program, one digest)
        │
        ▼
      Ukehi ──▶ definitions and canonical goals ──▶ proof search (untrusted)
        │                                                 │
        │                                              evidence
        │                                                 │
        └──────────────────────────────▶ proof kernel ◀───┘
                                              │
                                   every obligation proved
                                   and assumption ledger empty
                                              │
                  ┌───────────┬───────────────┴──────────┬─────────────────┐
                  ▼           ▼                          ▼                 ▼
           check succeeds  Core emission       reference interpreter     C back end
                                                    (run, test)            │
                                                                    C emission or link
                                                                           │
                                                                     release artifact
                                                                           │
                                                          Ofuda, evidence and policy
                                                                           │
                                                            independent release verification
```

The compiler MUST finish source checking and replay accepted evidence for every obligation
on the linked Core before reporting a successful check, emitting Core or C, linking, or
running the program. It MUST reject non-empty assumption ledgers. It MUST also refuse an
unsupported proof rule or a resource limit unless an available proof profile accepts the
complete program. The release process applies additional artifact policy, records evidence
and produces an Ofuda.

## 2. Commands

`kamotsu` is the developer's single entry point.

| Command | Meaning | 0.1 |
| --- | --- | --- |
| `kamotsu new <name>` | scaffold a binary package with the native proof profile | yes |
| `kamotsu plan [--release] [--resolve-tools]` | inspect the root's selected source packages, dependency declarations, policies and build steps; print the source plan digest and the approval digest of each command class (§2.2) | yes |
| `kamotsu plan [--release] --emit FILE [--for CLASS]` | also write the plan record of one command class (`check`, `build`, `test-native`, `release`) for `--plan-file` | yes |
| `kamotsu why <package> [--all-paths]` | show how the root reaches the selected package and where each dependency is declared | yes |
| `… --replace NAME=DIR` | with `plan`, `why <package>`, `check`, `build`, `test` and `run`: select a local source library for every declaration of `NAME` in this root (§2.1) | yes |
| `… --expect-plan DIGEST [--plan-file FILE]` | with `plan`, `check`, `build`, `build --release`, `test` and `run`: refuse before any build step unless the command's approval digest is `DIGEST` (§2.2) | yes |
| `kamotsu why --rebuild <step>` | explain the last build attempt for this root, including changed inputs and native proof work | yes |
| `kamotsu fetch [--root NAME] [--catalog FILE] [--online]` | import exact Git sources into a separate control directory, or verify and refill an existing source lock | yes |
| `kamotsu update NAME... --catalog FILE (--preview \| --apply DIGEST) [--online]` | review an update of the named packages, holding every other pin, or apply the reviewed proposal | yes |
| `kamotsu registry digest FILE` | print the order-independent digest of a local registry snapshot | yes |
| `kamotsu registry diff OLD NEW` | compare two local snapshots and report additions, changed notices and rewritten records | yes |
| `kamotsu fetch --index FILE [--root NAME] [--version RANGE] [--expect-index DIGEST] [--previous-index OLD] [--pin NAME=VERSION]... [--online]` | select registry versions for the editable package in the directory, or use `--root` in a separate pinned control directory. A first selection requires `--expect-index`. Replay preserves the lock | yes |
| `kamotsu update NAME... --index FILE [--expect-index DIGEST] [--previous-index OLD] [--pin NAME=VERSION]... (--preview \| --apply DIGEST) [--online]` | review or apply a registry update of the named packages, holding every other pin | yes |
| `kamotsu update [NAME...] --index FILE [--expect-index DIGEST] [--previous-index OLD] [--pin NAME=VERSION]... (--preview \| --apply DIGEST) [--online]` | in an editable root: reconcile the lock with changed manifest requests and move the named packages, holding every other pin that the requests still admit | yes |
| `kamotsu update … (--preview \| --apply DIGEST) --cert-dir DIR` | label each changed package from the compatibility certificates under `DIR` instead of the control directory's `target/kamotsu/compat/v1` (§3.1, "Compatibility labels and update policy") | yes |
| `kamotsu bundle export DIR` | export the full pinned source graph to a new directory | yes |
| `kamotsu bundle verify DIR [--expect-source-lock DIGEST]` | rehash a portable bundle, check manifest edges and report the linked source tree and Core digest | yes |
| `kamotsu plan\|build --workspace [--member <path>]...` | plan or build the selected workspace members with their individual package settings | yes |
| `kamotsu generate` | reproduce the editable root’s declared source files and replace changed outputs | yes |
| `kamotsu generate --check` | rerun the pinned generator and compare every output with the package sources | yes |
| `kamotsu generate --inputs-digest` | print the raw SHA-256 pin for the declared input tree | yes |
| `kamotsu check` | verify the linked program through the compiler, including static checks and proof replay | yes |
| `kamotsu learn --examples FILE [--as M::G] [--max-error N] [--architecture FAMILY] [--optimize OBJECTIVE] [--out DIR]` | fit labeled JSON rows with exact integers, generate a checked 0.2 library or use a named target in a 0.2 package, and compare the emitted function against every row ([exact learning](../docs/learn.md#learn-with-integers-of-any-size)). For integers of at most 32 bits in a 0.1 package, use the [learner written in Makoto](../docs/learn.md#learn-from-input-and-output-examples) | yes |
| `kamotsu learn --item M::F [--as M::G] (--max-error N \| --keys FILE) [--architecture FAMILY] [--hops N] [--hidden-width auto\|N] [--samples N \| --inputs FILE] [--probes N] [--optimize OBJECTIVE] [--selection native\|static] [--out DIR]` | select a model, generate a function or replace a named body, check its sealed specification and write a separate source package with a fit report ([examples and limits](../docs/learn.md)) | yes |
| `kamotsu learn --item M::F [--as M::G] [--max-error N] [--samples N \| --inputs FILE] [--bounds JSON] [--probes N] [--out DIR]` | in a 0.2 package, learn a function over `BigInt`, `BigUint` or integers beyond 32 bits. Without `--max-error`, only a model with zero error on every checked row is accepted ([exact learning](../docs/learn.md#learn-with-integers-of-any-size)) | yes |
| `kamotsu learn --evaluate --item M::F [--as M::G [--model DIR] [--max-error N]] (--input ROW \| --inputs FILE)` | print the exact outputs of a function on new inputs, or compare it with a learned function. An error above `--max-error` returns status 1 | yes |
| `kamotsu learn --item M::F --minimize [--probes N] [--at-most VALUE] [--bounds JSON \| --inputs FILE] [--guide M::G] [--save FILE] [--resume FILE]` | search for a low measured integer result and report the best observed input. A missed threshold returns status 1 with the incumbent. `--guide` names an approximation that may propose inputs. See [input domains and limits](../examples/learn-minimize/README.md) | yes |
| `kamotsu learn --inspect FILE` | print the measurements and the best result of a saved search | yes |
| `kamotsu prove [--item <path>]` | produce and replay evidence with the selected proof profile, update the lock and report open obligations. With `--item`, only that item's lock entries are updated | yes |
| `kamotsu prove --export <dir>` | write open obligations as AI-protocol requests (ch. 04 §8) | yes |
| `kamotsu prove --report <file>` | also write a proof report in the provisional format of ch. 07 §4.1 | yes |
| `kamotsu proof-coverage [--report <file>]` | measure which obligations replay under the native profile and report open obligations without changing the lock | yes |
| `kamotsu build` | verify the linked program and build with defensive runtime safety checks | yes |
| `kamotsu review [--write FILE]` | report the sealed specification and optionally export the exact signing payload to a new file | yes |
| `… --expect-review DIGEST` | require this reviewed subject on single-package `review`, `check`, `learn`, `build` or `verify` | yes |
| `kamotsu build --release [--locked] [--policy FILE] [--reviews DIR]` | verify the linked program, enforce release policy, build a reproducible artifact and write its Ofuda and evidence bundle. `--locked` preserves the lock and refuses an out-of-date lock | yes |
| `kamotsu run` | verify the linked program and execute it in the reference interpreter | yes |
| `kamotsu test` | verify the linked program, then run `#[test]` functions and spec `example`s in the interpreter. `--coverage` exports executable line coverage. `--native` also compares back-end execution | yes |
| `kamotsu fmt [--check]` | Misogi | yes |
| `kamotsu lint` | Harae | yes |
| `kamotsu verify <ofuda> <artifact> [--policy <file>] [--reviews DIR] [--expect-source-lock DIGEST]` | independent re-verification (§6.3) | yes |
| `kamotsu explain <obligation-id>` | claim in source terms and in the logic, facts, status, provenance | yes |
| `kamotsu audit` | Komainu: capability use and assumption ledger | yes |
| `kamotsu audit --index FILE [--expect-index DIGEST]` | also check every locked source for registry yanks and advisories | yes |
| `kamotsu repair`, `kamotsu prove --search` | run an Omoikane/Naobi provider | future |
| `kamotsu add`, `publish`, `doc`, `new --lib` | registry, Fumi, library scaffolding | future |

**Arbitrary-precision minimization (0.2).** `learn --minimize` accepts
`BigInt` and `BigUint` coordinates and a single integer result, including
either big type. Fixed arrays and Copy records can combine big and machine
integers. When any coordinate or the result uses a big type, each `null`
endpoint in `--bounds` takes the corresponding type limit. Missing limits
leave the range open. Quote large decimal coordinates in JSON bounds and
`--inputs` rows. The plain decimal `--at-most` threshold is compared exactly
against measured outputs. A finite budget can miss the global minimum. The
report claims a global minimum only if every input was measured or no value
of the return type is lower.

The interpreter measures the original objective at every probe. Native
executables use the runtime of §11.6. `--save` writes the measured inputs and
costs as decimal strings under `makoto.learn.observations.v1`. `--resume`
rejects a file whose function, types or rows do not match, measures the best
saved input again and stops if the cost differs. A guide only proposes
inputs. Its outputs never enter the result.

**Exact learning (0.2).** `learn --item` and `learn --examples` also accept
`BigInt`, `BigUint` and quoted integers. Samples, coefficients, errors and
the serialized model stay exact integers or rationals. The generated function
passes the ordinary checks of its package. `learn.json` keeps the largest
error on the checked rows apart from a bound for all inputs, which it reports
as proved only after the checker has replayed that proof. Measured and
evaluated functions must be total and pure. They can be private and need no
contract. The neural, tree and superoptimizing modes keep the integer widths
of their own sections.

Component binaries usable on their own: `makotoc` (`check`, `emit-core`, `emit-c`,
`obligations`, `run` on a package) and `saniwa` (`check <base> <goal-id> <evidence>`, where
`<base>` is a base the caller regenerated or authenticated and `<goal-id>` is the caller's
choice of goal). `makotoc obligations` exposes goals for diagnosis while a program is
incomplete. `makotoc check`, `emit-core`, `emit-c` and `run` all require compiler acceptance.

**Exit status.** 0 success; 1 refused or failed (a diagnostic, an open obligation, a policy
refusal, a lint — `lint` exits 1 when any lint fires, `audit` for a non-empty ledger or registry findings);
2 usage; 3 infrastructure unavailable or `inconclusive`, which is never a verdict on the
program; 4, for `verify` only, *source-proof replay passed*. `kamotsu run` exits with the
program's status, or with the fault status of §7.1 on a fault.

**Output.** One line per step on standard error, naming the component that acts, and never
claiming more than happened: a bootstrap release reports `Makotoc  native code generated
(trusted back end, stage S0)`, not "validated". With `--message-format json` every message is
one Makoto canonical JSON object per line (§10).

**Layout under `target/`.**

```text
debug/<name>                       checked build
release -> releases/<Ofuda hex>    the published release: a symbolic link
releases/<Ofuda hex>/<name>, <name>.ofuda, <name>.evidence/
releases/<Ofuda hex>/<name>.sources/   source lock and tracked objects for a pinned root
kamotsu/…                          build state: replay bases, staging, scratch, the advisory evidence cache
```

Windows publishes the executable as `<name>.exe`. Its `target/release` is a regular
file containing the current generation's 64 lowercase hexadecimal digits followed by LF.
The release reports the full generation path. The publisher serializes writers, checks
the staged tree and any existing generation, and replaces the pointer by rename.
NTFS stores a tracked Git executable mode in the file's `makoto.git-mode` alternate
data stream. The tracked-file digest authenticates that mode when pinned sources are loaded.

On Unix, Kamotsu assembles the release in a staging directory. Under the writer lock it gives
every staged entry its published mode: 0755 for a directory and for a file with an
execute bit, 0644 for every other file. A generation therefore has the same modes
whatever the umask of the publishing process. A staged file that has a second hard link
is refused first, since changing its mode would change the other name's too. A release
creates its stage root itself with mode 0700 and holds a descriptor of it from then on.
The modes are changed through descriptors opened below that one without following links,
each directory after its entries. A link that takes an entry's place therefore cannot
carry the change to a file outside the stage, a stage path that leads to another
directory when publication starts is refused, and the mode bits keep other users out of
the root until every entry below it has its published mode. The inventory read
afterwards must be of the same directory, pass the rules of the first and show the
published mode on every entry. A staged entry that its owner cannot open for reading is
refused. Kamotsu then checks the source sidecar of a pinned root against the digest in
its certificate. These steps guard the mode change. They do not protect a release from a
user who can write its scratch directory under `target/kamotsu`: staging, the
inventories and the installation name the stage by path, and such a user can change what
is published. If `releases/<Ofuda hex>` already exists, Kamotsu compares every relative
path, file type, execute bit and file byte with the staged generation, without following
symbolic links. An identical generation stays in place. A difference refuses
publication. The diagnostic names the generation and its first differing relative path.
The installed tree and public link remain available for inspection. Remove the named
directory and release again to publish the reproduced bytes. An entry that cannot be
read, on either side, is reported as that error with its path and is not a difference.

A generation published by an earlier Kamotsu under another umask is never rewritten. It
is reused when its execute and search bits equal the published ones, as under umask 002
(files 0664, directories 0775). A umask that removes a search bit from directories, 077
or 027, left directories 0700 or 0750, including the generation directory itself. Such a
generation is refused, and the diagnostic says that a permission bit differs and not
that the bytes do (JSON `release-divergent`, `difference`: `permissions` or `content`).
The recovery is the one above.

Kamotsu publishes the generation by renaming a fresh symbolic link over `target/release`.
The success report gives both this link and the immutable generation path, and the
digest of the source lock that a version 2 or 3 certificate binds (§6.2). A switch
keeps the generation previously named by the link and removes older generations.
Republishing the current generation leaves its predecessor in place. A reader that
needs the bytes beyond the next switch can copy the generation.

**Order of refusals in `build --release`.** Static refusals come before any proving: a policy
value the toolchain cannot back (§5.2), a non-empty assumption ledger, and under `--locked` a
lock that differs from the regenerated one. Each release builds the release C twice, in two
directories, under the recipe; `codegen.reproducible` records whether the bytes are equal.

The evidence cache location and the number of parallel producers are settable through the
environment (`KAMOTSU_EVIDENCE_CACHE=<dir>|off`, `KAMOTSU_JOBS=<n>`); neither can change a
verdict (ch. 04 §5, §7). Large bundles also use up to four of the configured jobs to print
and hash independent goals. A single job processes every goal in source order.
Parallel builds assemble the same ordered bundle and report the first source-order printing error.

### 2.1 Local replacements

**A local replacement is total or refused.** `--replace NAME=DIR` names a source library in
`DIR`, resolved against the invocation directory, whose `[package].name` is `NAME`. Every
replacement of one command applies at once and each name appears once. The root cannot be
replaced. Kamotsu traverses the graph from the root again: a replaced package's
declarations come only from the replacement manifest, every declaration of `NAME` selects
the replacement, and packages no longer reachable are dropped. Only the final graph is
checked:

- a replacement that is not reachable in it is *unused* and refused, also when the
  unreplaced graph contains the name;
- cycles, a package that is not a library, a different `toolchain.makoto` and module
  ownership conflicts are refused as in any graph;
- every version requirement must admit the version it selects. Each refusal names the
  declaring manifest, line, field and requirement.

A root pinned by `Kamotsu.sources.lock` acquires and resolves nothing under `--replace`.
Each surviving declaration must select another replacement or a package the source lock
pins, and the pinned version must satisfy the declaration's requirement: a replacement
that declares `C = "^2"` is refused against a lock that selects C 1.0.0, and so is a
declaration of a package the lock does not pin.

A replaced plan never shares a digest with the unreplaced one, even when the bytes are
equal. The graph identity binds, for each replacement, the package name, the source
identity it displaced (or `absent` when the unreplaced graph selects no such package) and
the replacement's source identity. `plan` and `why` show the old and new source digests,
the replacement directory and every declaration that now selects the replacement, in human
output and in the JSON `replacements` field (`package`, `directory`, `old_directory`,
`old_version`, `new_version`, `old_source_digest`, `new_source_digest`, `replaced_pin`,
`declarations`).

A replaced plan is never locked or published. `--replace` is refused with `build
--release`, `prove`, `fetch`, `update`, `bundle` and `--workspace`; no command writes
`Kamotsu.lock` or `Kamotsu.sources.lock` from a replaced graph. A replaced build is
recorded in the build history as the latest attempt, with its replacements, and is
explained like any other. It never becomes a baseline: the next ordinary build compares
with the last ordinary success of its kind.

### 2.2 Plan approval

**The approved plan is the plan that runs.** A root has two plan digests:

- the *source plan digest* identifies the selected sources and declarations, the
  operation (build or release), the proof profile, the locked mode and lock bytes, the
  toolchain build and the target recipe name. It is portable: no path, timestamp, host
  tool or cache outcome enters it.
- the *approval digest* binds the source plan digest to the identity of every external
  tool the command may run, with an explicit null for each tool it never runs: `native`,
  the measured identity of the native recipe (compiler, linker, SDK, import inspector)
  and, for a checked build, of its host inputs (below): the headers its host runtime
  reads and the host libraries it links. `kernel` is the measured identity of the Lean
  kernel (`toolchain.kernel` of an Ofuda).

| Command | `native` | `kernel` |
| --- | --- | --- |
| `check`, `run`, `test` | null | measured when the profile in effect is `saniwa/0.1` |
| `build` | measured for a binary root, with its host inputs; null for a library | as above |
| `test --native` | measured, with its host inputs | as above |
| `build --release` | measured for a binary root, null for a library; host inputs only for a 0.2 services recipe (§11.6) | measured when the release profile is `saniwa/0.1` |

**Host inputs of checked builds.** A checked native build (`build`, `test --native`) of
a program that uses an operation of the external host runtime (every `os_` operation but
`os_wipe`, which is compiled into the program) compiles that runtime from the
toolchain's own sources, `host_io.c` and, for a cryptographic operation,
`host_crypto.c`. A TLS or cryptographic operation also links installed libraries:
OpenSSL (`libcrypto`, and `libssl` for TLS) and, for `os_bls_sign`, blst. Both kinds of
input are part of `native` for those classes.

*Host libraries* (`host_libraries`): per library, a digest over the sorted list of
header paths and content digests (every file under `include/openssl`; `blst.h` and
`blst_aux.h`), and the content digest of each static archive the build links
(`lib/libcrypto.a`, `lib/libssl.a`, `lib/libblst.a`). The identity is content alone. The
directory that supplied the files is printed by `plan` (`host_libraries`, with each
`location`) and enters no digest, so the same bytes under two prefixes give one approval
digest and different bytes under one prefix give two. `MAKOTO_BLST_PREFIX` therefore
chooses where blst is read and cannot choose what is linked without changing the digest.

*Host runtime headers* (`host_runtime`): the runtime's sources include SDK headers that
the generated prelude does not (`sys/socket.h`, `netdb.h`, `dirent.h` and others; 23 of
the 168 files `host_io.c` reads on the measured host), so the recipe's SDK identity
does not cover them. Which headers a source reads depends on its definitions and on the
library headers it includes (on the measured host 168 files for `host.c`, 187 with
OpenSSL, 196 with TLS, and 197 over the five units), so the inventory is not a list in
the toolchain: it is the recipe compiler's own dependency report (`-M`) for each
translation unit. A unit is inventoried with the recipe's arguments in a scratch
directory of its own, which holds its source and verified copies of the measured
headers of the libraries that unit includes, and of no other library, so the report of
a unit does not depend on what else the root links. The compiler searches its own
`include` directory and the SDK's `usr/include`, and reports the SDK's
`SDKSettings.json` with the headers. Every reported file must lie below the SDK root or
the compiler's resource directory, and is recorded by its name there and its content
digest. The name is the reported spelling; a symbolic link is followed, and the bytes
of its target are what the digest binds. One name has one content digest in a plan: a header that changes while the
units are inventoried stops the measurement. The report also names the staged library
headers the unit read, as the including text spells them. Their contents are in
`host_libraries`; which of them a unit reads is part of this identity, because a stage
on a volume that ignores case finds a header that a stage on another volume misses.
`host_runtime` is the digest of one list per unit a build of the root may compile, in
the order of the units' names: the unit's name, the sorted names of the library headers
it reads, and the sorted `(name, content digest)` list of the SDK and compiler files it
reads. The identity therefore says which unit reads which file. The units are:

| Unit | Compiled when the program uses |
| --- | --- |
| `host.c` | host operations and neither TLS nor cryptography |
| `host.c -DMK_OPENSSL` | a cryptographic operation and no TLS |
| `host.c -DMK_OPENSSL -DMK_TLS` | a TLS operation |
| `host_crypto.c` | a cryptographic operation other than `os_bls_sign` |
| `host_crypto.c -DMK_BLS` | `os_bls_sign` |

Approval precedes the front end, so the need is decided from source text: a host
operation is an intrinsic called by its fixed name, and the plan needs a host input when
that name is an identifier token in any module of the graph. This can name an input the
compiled program does not use (an unused function, a local with an operation's name)
and never misses one it does. The compiled program then needs less than its plan, and
compiles other units: a root whose sources name a TLS operation it never calls compiles
`host.c` alone. A plan therefore binds the headers of every unit that some smaller need
compiles. A root whose sources name no operation of the external host runtime has
neither entry, and its approval digests are the ones it had before the entries existed.
A root that names only operations without a library (`os_open`, `os_unix_seconds`) has
`host_runtime` and no `host_libraries`. A release is built under the closed recipe: it
compiles no host runtime and links no host library. A 0.2 services release (§11.6)
compiles the runtime and can link a static provider, so its approval binds both. Its plan
names the recipe by the same words of the sources, and the build selects it from the
compiled program. A required input that cannot be
measured is never replaced by an empty entry: the plan of the checked classes is
incomplete, as for an unmeasurable recipe.

The build uses what the plan measured. Each library file is measured, and each unit of
the runtime inventoried, at most once per process.
The checked host build passes no installed prefix to the compiler or linker: it copies
the measured headers and archives into its private stage and refuses a copy whose
digest differs from the measurement. Every copy is a new file: two measured files whose
names differ only in case are one file in a stage on a volume that ignores case, and
that build is refused rather than left with the second copy in place of the first. The generated unit is compiled as in a closed
build and may read the recipe's prelude headers only. Each unit of the host runtime is
compiled as it was inventoried, in a directory of its own with the headers of the
libraries it includes, and its dependency report must be its inventory: its own source,
exactly the inventoried library headers under their inventoried names, and exactly the
inventoried SDK and compiler files with their inventoried bytes. A header outside the
inventory, one with other bytes, and an inventoried header the compile did not read (one the unit only tested for with
`__has_include`, and which is gone) each stop the build. Inline assembly is disabled in
these units (`-fno-gnu-inline-asm`): an assembler `.incbin` directive reads a file that
no dependency report names. One window stays open, as in a closed build: a header that
is changed and restored between the compile and the comparison is not detected.

The link is the recipe's linker, not the compiler driver. It runs with the closed
link's arguments (no library search directory, no automatic linking), `-dead_strip` and
`-S`, and as inputs the generated object, the runtime's objects, the staged archives
and the SDK's `libSystem` stub. `-S` leaves out the debug map: an archive member built
with debug information would otherwise put the absolute path of its staged archive
into the executable, and the stage has another path in every build. The driver would add the compiler runtime archive
(`libclang_rt.osx.a`), which no digest covers; this link is not given it, so a symbol
that only that archive defines is an undefined symbol and the link fails. The linker's
dependency report must name every object and archive of the stage, and every other
file it opened must be an input of the recipe with unchanged bytes. The linker may
report one thing: that a member of a staged archive was built for a newer macOS than
the deployment target, because an installed archive is built for the macOS it was
installed on. Any other report stops the build, and so does a linked dynamic library
other than `libSystem`. The name `lib/libblst.a` does not make a file a static archive:
a dynamic library stored under it is measured like any file, and a program linked
against it is refused here before it is published.

The archives are static, so the executable holds the measured code. When it runs, the
host runtime initializes OpenSSL without a configuration file before any other OpenSSL
call, so no configuration file, provider module or engine is loaded, whatever the
environment names (D-159). The trust store of `os_tls_verified` is a run-time input of
the program and is not bound (§2.3, D-160). After `--expect-plan` passes nothing more is
measured, and what the process measured for another root is dropped: a build that needs
a library or a runtime unit the approved record did not bind is refused. One process
may plan several roots, and each root binds the inputs of its
own needs alone, so its digests do not depend on the roots planned before it. `plan`
shows the operations the sources name (`operating system`, `TLS`, `cryptography`, `BLS
signing`), the `runtime_headers` digest and each library; a mismatch names the changed
input (`host runtime headers`, `host library blst lib/libblst.a`).

The profile in effect for ordinary compilation is the profile of its Lean fallback (§2),
selected by the lock and then `toolchain.proof_profile`. `--expect-plan` compares only
approval digests. A required identity that cannot be measured is never replaced by null:
the plan is incomplete and approves nothing, and so is a plan whose sources cannot be
discovered.

`kamotsu plan` prints the source plan digest and the approval digest of each command
class, collapsing classes whose digests coincide: for a binary root `check, run, test`
and `build, test --native`; for a library root `check, run, test, build` and `test
--native`; with `--release`, `build --release`. Measuring takes time, so `plan` measures
tool identities only with `--resolve-tools` (or for `--emit` and `--expect-plan`) and
otherwise names the identities a class still needs. Measured on arm64 macOS with a
debug toolchain build: plan without measurement about 0.01 s; the native recipe about
2 s; the header inventory of a host runtime about 0.15 s for each translation unit a
build of the root may compile (at most five; a header that several units read is
digested once for each); the Lean kernel about 8 s (its first use
after a toolchain build also prepares the Saniwa tool programs, about 30 s). A release
toolchain is faster.

`plan --emit FILE [--for check|build|test-native|release]` writes the canonical record
of one class (schema `makoto.package-plan.record.v1`): every file digest, policy,
declaration, selection, replacement and tool identity the digests are computed from. The
default class is `build`, or `release` with `--release`. Nothing written in the record is
trusted: both digests are recomputed from its values.

An executing command computes its plan from the same immutable source snapshots it then
compiles, measures the identities its class requires, and compares the approval digest
with `--expect-plan` before any generator, proof search, replay or native compile. A
command with `--plan-file FILE` first requires that the record recomputes to the approved
digest; otherwise it refuses: the file is not the approved plan. On a mismatch Kamotsu
names each changed input with its old and new value and the first step it affects,
comparing with the plan file, else with a successful build of this root recorded in its
build history, else printing both digests. When the approved digest belongs to another
command class of the root, the refusal says which. Refusals are `K0007` with exit status
1. `--expect-plan` with `--replace` compares the replaced plan, which still cannot be
released. A command that measured the native recipe builds with exactly that measurement.

**The kernel is checked again after the proof run.** Saniwa inventories the Lean
installation once per process, so the identity the gate compares and the identity the
proof run records (the Ofuda's `toolchain.kernel` on the release path) are one
measurement. Comparing them cannot show a file that changed after the inventory. A
command that passed `--expect-plan` and ran Lean therefore inventories the installation
a second time, at the canonical directory it executed, after its last use of Lean: after
the Lean fallback of `check`, `run`, `test` and `build`, and in a release after replay
and before the lock is written, anything is compiled or the generation is published. It
refuses with `K0007` unless that inventory and the run's recorded kernel both equal the
approved kernel. The refusal discards the run's verdicts, withdraws a local receipt held
for a base with the contents of the one the run built and writes no lock and no
generation. Such a command elaborates its replay base afresh and keeps no copy of it, as
a release does: it does not reuse a base that an earlier run cached under one inventory,
and it leaves no copy for a later run. Saniwa issues no receipt for that base either:
the run does not need one, because its proof processes get their imports from the base
it holds and a receipt authorizes only opening a base from disk. A process killed before
its second inventory, a withdrawal that fails and a preparation that fails after
elaboration therefore leave no receipt of the run. A receipt is named by the base's
manifest, which lists the digests of the compiled modules, so a copy with the same
manifest that a command without approval cached holds one; that is the receipt a
refusal withdraws, and the refusal says whether one was held. A later command that
caches the same base issues it again. The JSON record is `kernel-recheck`
(`approved`, `run`, `measured`, `matched`). The second inventory costs what the first
does (about 8 s with a debug toolchain build). If the receipt cannot be withdrawn the
refusal says so. The inventory is taken when a proof run completes: a run whose replay
base cannot be prepared takes no second inventory and writes no lock and no generation.
Only `build` and `build --release` record build history, and they record a refused run
too. The evidence cache may keep proof bytes that a refused run produced, and every
later use replays them against that run's own base. These stay open: a change that is
undone before the second inventory is not detected; and a command without approval,
other than a release and `verify`, keeps and reuses its base under one inventory, and an
approved run withdraws the receipt of such a copy only when it refuses and the
withdrawal succeeds.

### 2.3 Inputs outside the plan

**Nothing ambient.** Each process input either enters a digest, cannot change the bytes or
verdicts a command produces, or is listed below with what it can change. `plan` prints the
host settings it uses under *Settings outside the plan* (JSON `settings`: producer jobs,
native witness store, witness store budget, Lean evidence cache, each with its origin);
they enter neither digest.

| Input | Read by, and when | What it can change | Proposed fix |
| --- | --- | --- | --- |
| working directory | resolving relative `--package`, `--replace`, `--emit` and `--plan-file` paths | nothing in a digest, artifact or verdict: roots are canonicalized and plans hold no paths | — |
| `HOME`, `XDG_CACHE_HOME` (absolute only) | default native witness store | availability; a store can hold a different valid witness, which changes evidence and Ofuda bytes but never a verdict | — |
| `KAMOTSU_EVIDENCE_CACHE`, `KAMOTSU_WITNESS_CACHE_BYTES`, `KAMOTSU_JOBS` | cache locations, store budget, producer parallelism | as above; jobs change scheduling only | — |
| `ELAN_HOME`, else `HOME/.elan` | Saniwa, whenever the Lean profile runs or a kernel identity is measured | availability only: the installation is authenticated against the pinned distribution digest (`W0011`), its identity is in the approval digest, and a command that passed `--expect-plan` inventories it again after its proof run (§2.2) | — |
| `SANIWA_PRODUCER_SECONDS`, `SANIWA_TEST_WATCHDOG_MS` | Saniwa's producer watchdog, at every Lean producer step | an inconclusive outcome (`W0012`) instead of evidence in that run; never the verdict of accepted evidence | show it among the settings outside the plan |
| `MAKOTO_WINDOWS_CRYPTO` | native Windows TLS or crypto planning, checked builds, releases and verification | absolute location of the provisioned static provider. The plan binds the provider inventory and linked bytes. The runtime does not use this variable to load code | a trusted [provider directory](../docs/windows-services.md#static-tls-and-cryptography) |
| `MAKOTO_BLST_PREFIX`, else a source-tree `target/host-libs/blst` (development builds), `/opt/homebrew/opt/blst`, `/usr/local` | the plan and the checked native builds (`build`, `test --native`) of a program whose sources name the BLS signing host operation | where blst is read, and availability. The header and archive contents are in the approval digest of the checked classes and the build links verified copies (§2.2), so other bytes are another digest | — |
| `MAKOTO_UNIX_CRYPTO` | macOS: planning, building and verifying a release that needs TLS or cryptography. Linux: checked builds of such a program too | absolute location of the static OpenSSL provider, and availability. Its lock, headers and archives are in the approval digest, and a release links it only when the compiler names the lock (§11.6). A program without TLS or cryptography never reads the variable | a trusted [provider directory](../docs/unix-services.md) |
| `/opt/homebrew/opt/openssl@3` (fixed) | macOS: the plan and the checked native builds of programs whose sources name a TLS or cryptographic host operation. A release never reads it | availability; its header and static archive contents are bound as above | — |
| SDK and compiler headers the checked host runtime reads beyond the generated prelude's (`sys/socket.h`, `netdb.h`, …) | the plan and the checked native builds of programs whose sources name an operation of the external host runtime | nothing outside a digest: their names and contents are `host_runtime` in the approval digest of the checked classes, and the build refuses a header outside the inventory or with other bytes (§2.2, D-161) | — |
| the compiler runtime archive (`libclang_rt.osx.a`) | nothing: the checked host link is the recipe's linker, which is not given the archive, and every file the linker opened is checked against the stage and the recipe (§2.2, D-162) | nothing | — |
| `OPENSSL_CONF`, `OPENSSL_CONF_INCLUDE`, else `openssl.cnf` in the directory compiled into the measured archive (`/opt/homebrew/etc/openssl@3` for Homebrew, `/etc/ssl` for the Unix static provider); `OPENSSL_MODULES`, `OPENSSL_ENGINES` | nothing: the host runtime initializes OpenSSL with `OPENSSL_INIT_NO_LOAD_CONFIG` before any other OpenSSL call, so no configuration file is read and no provider module or engine is loaded (D-159) | nothing | — |
| the trust store of `os_tls_verified`, Windows ROOT on Windows or `cert.pem` in the directory compiled into the measured `libcrypto.a` on macOS and Linux (D-211). The Unix static provider uses `/etc/ssl/cert.pem` and trusts no authorities if that file is missing. | a checked executable, each time it runs `os_tls_verified` | which certificate authorities that operation trusts. The contents are a run-time input like the peer and the clock (ch. 01 §6.4). They do not affect the executable bytes or the plan digest. Neither `SSL_CERT_FILE` nor `SSL_CERT_DIR` selects the store. | — |
| the operating system's random source, as the measured `libcrypto.a` reads it: `CCRandomGenerateBytes`, else the random devices it names (`/dev/urandom`, `/dev/random`) | a checked executable that links `libcrypto`, when OpenSSL seeds its random generator: a TLS handshake | the secrets of the handshake, and availability. Never the executable's bytes or a plan digest. `os_random` asks the operating system directly (`arc4random_buf`) | — |
| `OPENSSL_armcap`, on x86-64 `OPENSSL_ia32cap` | OpenSSL's processor capability setup, in a checked executable that links `libcrypto`, before `main` | which implementation of an algorithm runs, and availability: a value that names an instruction the processor lacks stops the program. Never a result, the executable's bytes or a plan digest. `QLOGDIR` and `OSSL_QFILTER`, which the archive also names, are read only for QUIC connections, and the runtime opens none | — |
| `PATH` | `git` for `fetch` and `update` | availability only: Kamotsu rehashes every object against its pin; `GIT_*` variables are removed and global and system Git configuration ignored | a fixed or configured Git executable |
| `TMPDIR` | Saniwa scratch directories for replay and production; the scratch stage in which the headers of the host runtime are inventoried | availability only: the stage holds verified copies of measured files and the toolchain's own sources | scratch under the package target |
| process umask | files created without an explicit mode: locks, plan records, build outputs outside a release generation | their modes only, never bytes, digests or verdicts. A published generation does not follow it: publication sets every directory and executable file to 0755 and every other file to 0644 (§2, layout under `target/`) | — |
| `CC`, `CFLAGS`, `LDFLAGS`, `CPATH`, `SDKROOT`, `DEVELOPER_DIR`, `MACOSX_DEPLOYMENT_TARGET`, other variables | nothing: native tools run from fixed paths with a cleared environment (`LC_ALL=C`, `SOURCE_DATE_EPOCH=0`, `ZERO_AR_DATE=1`) | nothing | — |
| `TZ`, `LANG`, `LC_*`, `SOURCE_DATE_EPOCH` | nothing in Kamotsu; Saniwa programs get `LC_ALL=C` and `TZ=UTC` | nothing | — |

The test suite plans one package under two environments that differ in each of these
inputs (home and cache directories, time zone, locale, junk compiler variables, failing
tools first on `PATH`, working directory, relative and absolute `--package`, separate
package directories) and requires equal plan and approval digests. It releases a
library under umask 022, 077 and 027 and requires the same generation with the same
mode on every entry. The tests that need the Xcode tools of the recipe are ignored by
default with that requirement as their reason and fail when they are asked to run on a
host without the tools (`-- --ignored`), so a missing tool is never reported as a
pass. The package-test workflow does not ask for them, because its hosted runner does
not resolve the recipe; there they are reported as ignored. On a host that resolves
the recipe (arm64 macOS with Xcode at `/Applications/Xcode.app`) they release the
package in both environments, each with its own empty witness store and
evidence cache, and require equal verdicts, executable, Ofuda and evidence bytes. Equal
Ofuda and evidence bytes hold only for empty caches: a shared cache can supply a different
valid witness, which changes evidence and Ofuda bytes without changing a verdict or the
executable.

The host inputs have their own regressions. The back end compiles the real `host_io.c`
against its inventory and requires a refusal when the inventory holds other bytes for
`sys/socket.h`, does not hold it, or holds a header the compile does not read; it
requires a refusal of a unit with an `.incbin` directive; it links a program that calls
`__builtin_available`, whose helper only the compiler runtime archive defines, and
requires the link to fail; it links an object with debug information in two stages and
requires equal bytes; and it requires a refusal of a link against a dynamic library
stored under an archive's name, and of a stage in which two library files would have
one name. The plan qualification requires two `host_runtime` digests
for two blst prefixes whose `blst.h` differ by one included SDK header, and a
`host_runtime` without libraries for a root that only reads the clock. The host
component tests run built programs under OpenSSL configuration files that the OpenSSL
command line demonstrably obeys: the TLS program under one that activates the null
provider alone and under one that restricts TLS 1.3 to a ciphersuite the server does
not offer, requiring successful handshakes and the same peer certificate, and the
cryptographic program under the first, requiring the same output bytes. Without the
runtime's initialization the null-provider runs fail.

Ordinary compiler operations try the built-in `makoto-linear/3` checker first. If it
cannot verify the program, the compiler can use `saniwa/0.1` when the selected package
profile is Lean. Profile selection for this fallback uses the recognized lock profile,
then the root manifest's optional `toolchain.proof_profile`. Ordinary compilation writes
no package lock and succeeds without Lean whenever the native checker accepts the program.

`prove` and `build --release` accept the mutually exclusive flags `--native-proofs`
(`makoto-linear/3`) and `--lean-proofs` (`saniwa/0.1`). An explicit flag takes precedence.
Otherwise the producer uses the recognized profile in a readable package lock, followed by
the root manifest's optional `toolchain.proof_profile`. If neither selects a profile,
the producer uses the embedded `makoto-linear/3` checker.
`verify` selects the locally implemented replay profile named by the Ofuda.

`kamotsu explain` replays nothing: the status it shows is what the lock records for the
regenerated goal digest, or that the entry is stale or missing.

<!-- milestone 8, package B: frozen closures and `test --bounds` -->
### 2.4 Frozen closures and floor tests

**Frozen closures.** A comparison or a floor test needs a closure that nothing re-reads or
re-resolves. Kamotsu captures one rooted source graph once and compiles those buffers through
the ordinary linked compilation (§3.1): one package per name, one owner per module, each
package checked with its own dependencies and grants, declared generator outputs reproduced
from the captured inputs.

| Input directory | Captured |
| --- | --- |
| editable, no source lock | the root and every package reachable by path declarations; a registry declaration needs a selection |
| editable, format 3 lock | the editable closure checked against the lock, and each selected object rehashed with its version and edges |
| pinned control directory, bundle or release `<name>.sources` | the canonical format 1 or 2 lock and its authenticated reachable objects |
| any of these with a pinned subject `NAME` | the subgraph of the lock reachable from `NAME` along its recorded edges, rooted at `NAME`, with the exact pins and versions; a format 3 lock needs only itself and that pinned subgraph, not the editable root's manifest |

A URL, bare coordinates, a registry range, a file (an artifact or an Ofuda), any path in or
under an object store entry `objects/<64 lowercase hex digits>` (with or without a lock beside
the store), a manifest beside a format 1 or 2 lock, an object store of a pinned lock that is
not an ordinary directory (as `bundle verify` checks it), missing or inconsistent sources and
an unsupported edition are refused. A subject is refused when it is editable or absent, or
when the lock's recorded edges do not reach it from the lock's root or, in format 3, from one
of its editable packages; that check reads only the lock. The capture uses the ordinary
package scan, which reads `Kamotsu.lock` wherever a package has one; those bytes enter no
closure identity, and only the root's are used, by `test --bounds` for admission.

The closure record is `{root, kind, version, nodes}`. `kind` is `binary` or `library`.
Each node, sorted by name, is `{name, version, source, policy, modules, edges}`: `source` is
the package's source digest (its compiler-read snapshot without `Kamotsu.lock`, with the
generator tool and inputs), `policy` the digest of its resolved package policy, `modules`
its owned modules, and `edges` its decoded requests, `["path", target]` without the path
text or `["registry", range]` without the registry name. The closure identity is
`H("makoto.compat-closure.v1", record)`, where `H(tag, v)` is the source digest of the
canonical JSON of `[tag, v]`. No lock digest, index digest, registry name, lock format, Git
pin, proof lock or directory enters it: two projections of one subgraph from any lock format
or index, and an editable directory holding the same compiler-read files, have one identity,
and relocating the tree changes nothing. A changed source, version, policy, owned module or
edge anywhere in the closure changes it.

**`kamotsu test --bounds [--index FILE [--expect-index DIGEST]] [--pin NAME=VERSION]...`**
checks and tests the root at the floor of each direct registry range of its own manifest,
one range at a time in package-name order (case `one/NAME`) and then all together (case
`joint`). A path declaration advertises no range. The floor of a range is its inclusive
declared stable endpoint:

| Range form | Floor |
| --- | --- |
| bare or `^`, `~`, `=`, `>=`, a numeric-prefix wildcard | the stated version with omitted components zero: `1`, `^0.2`, `~1.4`, `=2.3` and `1.2.*` give `1.0.0`, `0.2.0`, `1.4.0`, `2.3.0` and `1.2.0` |
| `*`, an upper bound, a strict `>`, a prerelease endpoint | none: no successor is invented and no index entry is chosen |
| a comma conjunction | its greatest endpoint, which must fit `u32` and satisfy the whole range; otherwise none |

A range without a floor, or whose floor is not a non-yanked release of the index (also when
the active lock holds it), fails each case that forces it at stage `floor` with `K0508`.

With one or more ranges the root needs its active selection and `--index` with that
selection's index: its registry and digest must match the lock, as must `--expect-index` when
given, and every locked record must still be in it. A start that fails these checks, for
example because a record of the active lock is not in the index, is a start error (`K0003`,
exit 1) before any case; `K0508` at stage `floor` is for a floor of a valid starting
selection. A `--pin` that names an editable package of the closure is refused the same way,
because an editable name is not a pin (D-107). Each case solves afresh offline with the
ordinary resolver. Its exact pins are its floors and every `--pin`; a `--pin` that differs
from a forced floor fails the case. A format 2 root keeps its version and Git pin. A package
that a path declaration of a selected package reaches, and that neither a root range nor a
pin reaches, keeps its starting version and pin, also when a range from another package
reaches it too and when the path edge appears only after another candidate was chosen;
without a starting binding the case fails with `K0509` and names `--pin NAME=VERSION`.
Everything else is chosen newest non-yanked release first, with backtracking; a locked
package's exact starting release stays a candidate even when yanked, and a completed
selection may keep a yanked release only where it holds it as above (or as the pinned root),
so the search order never decides whether a held yanked release survives. A starting package
or a `--pin` that the case does not reach imposes nothing. A release missing from the object
store comes from the local Git checkout beside the index file and is authenticated as `fetch`
does; nothing uses the network. A missing Git executable fails the case at `resolve` with
exit 1, as `fetch` and `update` report it.

Each solved case's canonical lock is written, before compiling, to
`target/kamotsu/bounds/v1/<run>/one/<hex>/Kamotsu.sources.lock` (`<hex>` is the lowercase
hexadecimal of the package name's bytes) or `…/<run>/joint/Kamotsu.sources.lock`. The bytes
are staged in a private directory beside the file and linked to its name, which never
replaces a file there: a file that an earlier or a concurrent run published must hold the same
bytes, or the case fails with `K0509`. `<run>` is the hexadecimal of
`H("makoto.bounds-run.v1", [closure, source_lock, index, proof_lock, toolchain_build, pins])`,
with the root's frozen closure identity, the digest of the active `Kamotsu.sources.lock`, the
index digest, the digest of the root's `Kamotsu.lock`, the toolchain build digest and the
`--pin` map, absent values `null`; two selections of one compiled closure with different pins
or root request run in different directories. The case then compiles the graph
reconstructed from exactly that lock and the buffers frozen once (the editable packages, and
for a pinned root the root's `Kamotsu.lock` bytes captured with the closure, which the case
does not read again), checks that its selection digest is the written file's, admits the
package with ordinary compiler checking and runs its tests and examples in the interpreter. A
failure there is `K0510` at stage `check` or `test`. Every case runs, also after a failure.
Neither `Kamotsu.sources.lock` nor `Kamotsu.lock` is written.

A root without direct ranges takes no `--index`, `--expect-index` or `--pin`: it checks and
tests its active selection once as `joint`, which records that lock (format 1, 2 or 3) or, for
a root without a source lock, `null`.

Each case gives a `bounds_case` record: `case` (`one` or `joint`), `package` (null for
`joint`), `floors` (each forced package's floor, or null), `lock` (the digest of the written
file) and `lock_path` (both null when unsolved and for a root without a source lock), `stage`
(`floor`, `resolve`, `check`, `test` or `done`), `passed` and `reason`. A `bounds` record
closes the run: `root`, `run`, `index`, `cases` (the count), `passed` and `closure`. The exit
status is 0 when every case passes, 3 when every failure is infrastructure, and 1 otherwise;
status 3 is for unavailable proof or native infrastructure that check and test report.
`--native`, `--replace`, workspace selection and plan approval are usage errors; usage errors
from the argument parser print the usual help, as for every other command.
<!-- end milestone 8, package B -->

<!-- milestone 8, package C: compatibility certificates -->
### 2.5 Compatibility certificates

```text
kamotsu [--package CONTROL] compat --from OLD --to NEW [--subject NAME] [--cert-dir DIR]
kamotsu [--package CONTROL] compat --from OLD --to NEW [--subject NAME] --replay CERT
```

`compatible` certifies that every client that type-checks and proves against OLD
does so against NEW, with one exception. A client's own `example` naming a subject
function can cease to hold when NEW narrows its allowed outcomes. Replay derives
`narrowed` from the supplied evidence. A retained public executable function is
listed when its outcome required comparison and the record lacks a complete proof
of equivalence on OLD-admissible inputs. NEW must still preserve OLD's sealed
examples of publicly nameable targets and the binary entry. Examples of private
targets participate in ordinary compilation.

OLD and NEW are local directories relative to the invocation directory. Both must
freeze under §2.4 and independently pass the front end. Their root names must agree.
Same-version edits are valid. `--subject NAME` compares the two pinned subgraphs rooted
at NAME. CONTROL selects the default certificate directory. Both sides must use the
same Ukehi rule version or the result is `unknown`. Qualification, comparison and
refutation use the installed native replay profile for that version, `makoto-linear/3`
for Makoto 0.1 and `makoto-linear/4` or the explicit closed-test profile
`makoto-linear/5` for Makoto 0.2. The command leaves both proof
locks and source selections intact.

| Verdict | Required checks |
| --- | --- |
| `compatible` | Both ordinary compilations admit their definitions, replay all obligations with empty assumption ledgers and pass compiler and source-specification policy. Every old structural commitment is preserved. Each changed semantic commitment has replayed preservation evidence. |
| `incompatible`, structural | Both sides pass the front end. Regenerating the comparison exhibits the recorded break, such as an old public field becoming hidden, an additional owner grant or a weakened policy. This certificate has no proof rows and can issue even when OLD has an open obligation. |
| `incompatible`, semantic | OLD qualifies in full. NEW admits its definitions, has an empty ledger and replays the obligations of specification functions, refinements and constants and the declaration obligations of functions and lemmas. A closed public counterexample replays with its antecedents and definedness guards. An open executable caller in NEW cannot mask that counterexample. |
| `unknown` | No break was established and at least one required check remains open. The command names the item, rule, goal when available, and reason. It issues no certificate. |

Comparison includes transitive exports, owned modules, strict dependency opt-ins and
public dependency promises. A client can name a module with `mod m;` even if all its
items are private, so removing it or changing its owner breaks that commitment.
The comparison checks declared effects of private functions and tests
as well as exports, grants by owner, and owners a public transparent alias requires
a strict client to declare. Resolved stage, example minima, obligation families,
empty-ledger, verified-dependency, sealed-contract, sequential-execution and
capability requirements can only strengthen. Compiler and source policy must still
be attainable on both sides for green. Reviewers, kernel lists and rebuild requirements
remain in the captured policy for release verification. A retained regular function
continues to count towards source policy if NEW marks it as a test. Each retained
public regular function must keep its proved example counts. NEW's whole closure must
also meet OLD's attained positive and non-exempt negative minima, including for
newly regular functions. An empty OLD group must stay empty. If every OLD public
contract was sealed, NEW must preserve that coverage. A policy regression alone yields `unknown`.

For functions and lemmas, every old entry must still be admissible and every allowed
new outcome on those entries must satisfy OLD's guarantees. Outcomes include the
result and all final mutable referents. A changed public specification function must
unfold to the same value even through private helpers. Changed observable type
membership and old sealed observations have their own obligations. In 0.2 this
includes dependencies through tuples and `Result` instances. Structural comparison
checks variant payloads, including field names and types. A hidden layout
with no established correspondence, a change between refinements of a shared base,
a changed recursive definition, unsupported carrier transport, an exhausted proof
or witness search, or a package requiring Lean may yield `unknown`. Failure of an
auxiliary proof or a source policy also leaves the comparison open.

The `compat` record includes `package`, the directional closure digests `from` and
`to`, `baseline`, `verdict`, `added_modules`, `narrowed`, `break`, `open`,
`certificate` and `replayed`. A certified label with added modules does not promise
that a consuming root still resolves. Its ordinary `check` repeats the module
collision check in the consumer's own closure.

The canonical certificate has schema `makoto.compat-certificate.v1` and checker
`kamotsu-r15/1`. It includes both full closure records, the installed toolchain,
phase bases and ordered `[phase, id, goal_digest, evidence_digest]` rows. The
baseline is `H("makoto.compat-baseline.v1", [oldClosureID, oldRoot, oldVersion,
oldPolicyDigest, oldInterfaceRecords, oldOrdinaryBase, "source-substitution/1"])`.
The certificate identity is `H("makoto.compat-certificate.v1", record)`, using
§2.4's canonical digest framing. A semantic break also records the failing
public goal and its bindings in binder order. The record is limited to 8 MiB.
A machine-integer binding allows 39 decimal digits and an optional minus sign,
enough for every machine word. An `int` or `nat` binding allows 1,024.

Issuance atomically publishes `DIR/<oldHex>/<newHex>/<certHex>/record.json` and
its `evidence/` after replay. DIR defaults to `CONTROL/target/kamotsu/compat/v1`,
with CONTROL defaulting to the working directory. A crash can leave an unused
`DIR/run-<pid>-<n>/`. Extra files such as `.DS_Store` inside a certificate invalidate
it, and a conflicting directory at its digest must be removed before reissuing.
`--replay` takes the path to `record.json`. The verifier reconstructs the frozen
closures, baseline, toolchain, break or preservation claim, proof bases and
required rows. It verifies the supplied
evidence in regenerated goal order. Exit status is 0 for compatible, 1 for a
checked break or rejected input or certificate, 2 for usage, and 3 for unknown
or unavailable infrastructure. `--replace`, workspace selection and plan approval
are usage errors. `kamotsu explain` describes `K0010`, `K0011`, `K0209`, `K0210`
and `K0211`.
<!-- end milestone 8, package C -->

## 3. `Kamotsu.toml`

```toml
[package]
name = "ledger"
version = "0.1.0"
edition = "2027"
strict_dependencies = true  # optional, default false: name only declared packages (§3.2)

[toolchain]
makoto = "0.1.0"            # exact; a different toolchain is a different build
proof_profile = "makoto-linear/3" # optional, written by kamotsu new

[dependencies]              # optional relative path source libraries
word = { path = "../word", visibility = "public" } # visibility only with strict_dependencies

[verification]              # the publisher's declared policy; see §5.2
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]              # missing entries mean denied
io = true
```

Unknown tables, keys and invalid values are errors. `[package]`
and `[toolchain]` are required; `[verification]` and `[capabilities]` are optional, and an
absent `[verification]` key adds no requirement (the bootstrap floor of §5 applies
regardless). A package name is an ASCII letter followed by ASCII letters, digits, `_` or `-`,
at most 64 bytes — it names the artifact; a version is `MAJOR.MINOR.PATCH` with no
pre-release or build metadata. `toolchain.makoto` must equal the running toolchain's version.
New manifests can select `makoto-linear/3`, the embedded Makoto checker, or
`saniwa/0.1`, the Lean checker. The legacy preferences `makoto-linear/1` and `makoto-linear/2` select
the current native producer for an unlocked build. An earlier Ofuda or locked
rebuild requires the original compiler. The native profile's supported
obligations and evidence format are specified in [A3](A3-native-linear.md).

### 3.1 Local source libraries

A source library has a normal package and toolchain manifest and declares the modules it
owns. Put each implementation and its optional spec, proof and proof scripts in their
usual locations. A library has no `src/main.mkt`.

```toml
[library]
modules = ["word"]
```

A binary or another library can consume it by package name.

```toml
[dependencies]
word = { path = "../word" }
```

Resolve each path relative to its declaring manifest. A dependency must name a local
library of the same package name. A package name identifies one directory in the closure.
Cycles and overlapping module ownership are errors. The compiler makes all dependency
modules available by their ordinary names, including transitive dependencies. A binary
can declare a linked module explicitly with `mod`. Compile every library in isolation
against its own closure and granted capabilities, then compile the consuming program from
the same source snapshots. Each source belongs to exactly one package.

`plan` and `why` use the compiler's graph discovery on the selected root. A shared
library has one node and retains every incoming declaration. Inspection reads local
snapshots and reports graph errors before source compilation. It does not run proof
tools or write a package lock. Success describes the selected inputs and steps.
Compiler and release acceptance still require the checks in §1.

A `Kamotsu.workspace.toml` descriptor lists relative member directories in
`[workspace].members`. Run `plan --workspace` or `build --workspace` in its directory,
or select that directory with `--package`. Repeat `--member` to select declared paths.
The driver visits selected members in declaration order and reports each result. If a
member fails, the other selected members still run and the command returns the first
failure status. Each root retains its own dependency closure, grants, lock and target.
For both commands, `--release` accepts `--locked` and an explicit proof profile.

The source plan digest binds the logical package graph, input bytes, effective policies,
operation, proof profile, toolchain build and target recipe. A locked release also binds
the input lock. Moving a checkout or selecting another workspace member leaves the
digest stable. Native tool identities and generated C are recorded when the build runs.

`why --rebuild` reads the most recent attempt. Its step names are `check`, `goals`,
`search`, `replay`, `native`, `policy` and `publish`. It compares observed inputs with
the previous successful build of the same kind and reports the first affected step.
Search and replay reports include native witness counts. Release verification always
reads evidence from the supplied bundle.

`kamotsu check`, `build`, `run`, `test` and `prove` use this same linked program.
Standalone library tests use a compiler-supplied empty entry point. Ordinary `build` on a
source library proves the linked sources. On a binary it also links the executable.
The `check` source digest covers all module bytes, manifests, policies and proof scripts
in the closure. Module and script paths are unique across that closure. Dependency
manifests and policy files appear under `dependencies/<package>/` in the inventory.

For a library, `build --release` publishes the canonical linked Core bytes under
`target/release/<name>`, a certificate and the complete evidence bundle. The internal
empty entry belongs to the generated Core and is omitted from the source inventory.
The certificate declares no executable entry point. Each consuming binary independently
proves its linked closure and rebuilds its executable.

For a standalone native consumer, `makotoc emit-c --library [--release] PACKAGE` emits
ordinary C11 definitions for each public executable function in the manifest’s library
modules. The source package and dependencies pass the same obligation replay before
emission. `makotoc emit-c --header PACKAGE` emits matching C11 declarations and the
transitive layouts of their parameter and result types. For both outputs, run
`makotoc emit-c --library-json [--release] PACKAGE`. It proves one package snapshot
and prints a JSON object with the C implementation in `source` and its declarations in
`header`. Each string contains the same bytes as its standalone output. Diagnostics go
to standard error, including with `--message-format json`. Link the C translation unit as a
shared library with the host toolchain. This output mode is separate from source-library
release certification. A native refinement claim must identify the linked image used by
its machine proof.

For a 64-bit Rust host, `makotoc emit-c --release --library-json --inline-rust PACKAGE`
also emits a `rust_inline` object. Each key is a C symbol. Its value is a
self-contained Rust source string with an inlinable function of that name.
A host can include individual definitions in a private module and keep the C
exports for other functions. Check for each required key when regenerating.
An absent key means that this lowering does not support the definition.

The entry must have no preconditions. The supported subset includes integers
and booleans, mutable scalar outputs, shared byte slices, local scalar arrays,
branches, loops and calls to supported helpers. Helpers are local to the
entry. Recursive and effectful functions are omitted. So are functions
marked `#[clear_registers]` and all functions that call one, since an
inlined body has no return that clears the registers (D-212). A recognized
unsigned byte comparison also provides `ordering_SYMBOL`, which returns
Rust's `core::cmp::Ordering` directly. The original entry returns its usual
rank in 0 through 2. Checked mode has no inline output.

A loop that compares two byte streams inside the borrowed slices can skip
their common prefix, as in a release C library (§7.1). The skip uses slice
ranges that it has checked against the lengths. For an order or an equality,
it compares up to 16 bytes of both ranges as one number. The slice comparison
of the standard library compares all later bytes. Any other subscript of a
skipped iteration is checked first as well. If one of them would leave its
slice, nothing is skipped, and the original loop panics at the same subscript.

The inline emitter also recognizes the length of a common byte prefix.
Both shared slices must be scanned from zero with the same unit-step
cursor, guarded by both lengths. The first unequal pair and the end
of the scan must each return that cursor. The implementation limits both
slices to the shorter length. Empty ranges return zero immediately and
one-byte ranges use a single comparison. Lengths 2 through 3 use the first
and last two bytes, and lengths 4 through 7 use the first and last four
bytes. Lengths 8 through 16 use two eight-byte words. From 17 through
32 bytes the first and last sixteen-byte words cover the range. From
33 through 48 bytes an additional sixteen-byte comparison at offset
16 covers the gap. Every byte in the overlap of the last word with
earlier words has already matched when that last comparison runs.

The words are little-endian. The number of trailing zero bits in their
XOR divided by eight counts equal leading bytes in a word. A zero XOR
has the full word width in trailing zeros, so adding that count in
bytes to the last word's starting offset gives the whole length. The
sixteen-byte case can return the length directly on equality.

Ranges above 48 bytes start with the same sixteen-byte comparison. If those
bytes match, equality of the remaining slices establishes that the
result is the whole length. Otherwise a separate helper locates the
first mismatch in the remaining slices by comparing eight-byte words
and scanning any final partial word byte by byte. The result includes
the sixteen matched bytes and can end within a UTF-8 character.

The same recognition also provides `bounded_SYMBOL(a, b, limit)`. It
returns the smaller of the common prefix length and the unsigned
`usize` limit. It first compares both slices up to the minimum of the
limit and both lengths. On equality it returns that minimum. Otherwise
an out-of-line call locates the first difference within those slices.
This entry suits code that repeatedly narrows an existing shared prefix.

Two unsigned decrement patterns through 64 bits provide optional results
alongside the scalar entry. For a positive constant `k`, a function that
returns the maximum word when `x < k` and otherwise returns `x - k`
also exports `checked_SYMBOL(x)`. A successful subtraction cannot produce
the maximum word. The optional entry uses `checked_sub`.

For a function that returns `z` on `x == 0 || y != x || z == 0`
and otherwise returns `z - 1`, `reduced_SYMBOL(x, y, z)` returns
`Some(z - 1)` only on the decrement path. An unchanged result gives
`None`. The emitter checks the complete short-circuit guards and
both returns. Restoring `z` when the optional result is absent always
recovers the original scalar result.

For scalar integer comparisons, the inline emitter recognizes a complete
three-way comparison returning consecutive unsigned tags starting at 0 or
1. It uses Rust's `cmp` and shifts the result to the original tag range.
For a direct comparison it also provides `ordering_SYMBOL(a, b)`.
This returns `core::cmp::Ordering` before the shift. Both signed and
unsigned comparisons preserve the order of the source integer type.
Comparisons that transform a key first omit this extra entry.

For unsigned keys through 64 bits it also recognizes reversal of the low
half of the range before comparison. With a word width of $w$, that
mapping replaces $x < 2^{w-1}$ by $2^{w-1}-1-x$ and leaves the high
half unchanged. Descending signed comparison puts the low half first in
reverse order. Flipping the nonsign bits of high-half keys restores their
ascending order. This implementation uses only integer operations and
preserves every bit pattern.

For two keys `(a, b)` and `(c, d)`, the emitter also recognizes
`if a == c { rank(b, d) } else { rank(a, c) }`. All four inputs must
be values of the same integer type. Both arms must return the result
of the same plain three-way comparison helper without preconditions.
The emitter selects `b` and `d` on a tie or `a` and `c` otherwise, then
compares the selected values once and restores the original tags. This
allows conditional moves when the first keys tie unpredictably.

For a public pair comparison the inline library also supplies
`ordering_SYMBOL(a, c, tails)`, which returns `core::cmp::Ordering`.
`Some((b, d))` compares the complete keys. `None` represents the keys
`(a, a)` and `(c, c)`, so comparing the first words suffices. A host
comparing overlapping windows may omit the tails when each final
window is identical to its first window.

`lazy_ordering_SYMBOL(a, c, tails)` returns the same order to a host that
has not read the tails yet. It takes an optional closure returning
`(b, d)`, calls it once if `a == c`, and otherwise drops it without a call.
The source reads `b` and `d` only in the arm for a tie, so the result does
not depend on them elsewhere. The entry itself has no fault or effect. Those
of the closure are the host's, and occur only on a tie. This saves a read
but branches on the tie, which `ordering_SYMBOL` avoids. Which one is faster
depends on the processor and on the order of the comparisons.

An integer selector of the form `if present == 0 { return fallback; } index`
can also export `optional_SYMBOL(index, fallback)`. The presence flag must
be a `u8`, and both values must have the result type. The extra entry
takes two `Option<T>` values and returns the first present one. With a
present fallback the result contains the scalar selection, using a
nonzero flag exactly when the first input is present. When both inputs
are absent the result is `None`. This extension needs no reserved
integer value. The original scalar and C entries retain their signatures.

The inline emitter can tabulate a scaled ceiling quotient for unsigned
integers through 64 bits. Both zero inputs must be guarded. For positive
`x` and `y`, the index `(x - 1) / y` equals $\lceil x/y \rceil - 1$.
The recognized body returns zero at or above a constant index limit
and otherwise returns `scale * (1 + index)`. The table contains up to
32 positive multiples, each representable in the result type. A checked
lookup returns zero outside the table. The original zero guards run
before the subtraction and division.

For unsigned words through 64 bits, the inline emitter can combine
two range checks with subtraction of a wrapping product. The source
must reject both factors outside `1..=N` by returning zero, where
`N` is a common power of two. With wrapping decrements, the condition
`((x - 1) | (y - 1)) < N` checks both ranges, including the zero cases.
The emitter recognizes the product `p = (x - 1) *% y` followed by an
exact helper computing `min(a, b.saturating_sub(1)).saturating_sub(p)`.
It checks the helper's entire body and the argument order. The emitted
limit selects `a` when `a < b` and a wrapping predecessor of `b`
otherwise. The result is zero unless the ranges hold and both `b`
and the limit exceed `p`. This excludes the wrapped predecessor at
zero and permits conditional comparisons without data-dependent jumps.

The inline emitter recognizes a final choice among three integer costs
when the function writes the minimum to the same mutable output on every
path and returns its zero-based position. The source must prefer the first
matching position on ties. The emitter retains the prefix that computes the
costs, then selects twice, replacing the best pair only on a strict decrease.
Different guards, writes or result tags keep the original control flow.
These optimizations leave the C interface and checked execution unchanged.

The inline emitter also recognizes unsigned saturation through 64 bits.
The addition helper must return the maximum when `a > MAX - b` and the
sum otherwise. The subtraction helper returns `a - b` when `a > b` and
zero otherwise. The multiplication helper must widen both operands to an
unsigned type at least twice as wide, multiply, clamp above the original
maximum and narrow the remaining results. The wider product is exact even
for two maximum operands. The emitter lowers these helpers to
`saturating_add`, `saturating_sub` and `saturating_mul`, respectively.

For an exported saturating addition, the inline emitter also provides
`overflowing_<symbol>`. This entry returns the low word of the sum and
a Boolean carry. Selecting the maximum word on carry and the low word
otherwise recovers the original result for every input. The same entry
is available for a one-argument function that returns the result of
calling the recognized helper with its argument and a literal addend.
For example, adding one to the maximum word yields `(0, true)`.
The ordinary inline and C entries still return the maximum.

Both forms of addition also export `checked_<symbol>`. This entry
returns `None` on carry and `Some(sum)` otherwise. A sum of exactly
the maximum word succeeds. A caller can use the result directly in
`try_fold` to stop at the first overflow.

A caller that has independently established that the sum fits may use
the low word alone. When the caller drops the carry, the optimizer can
lower the operation to a plain addition. A caller that needs saturation
for arbitrary inputs should use the ordinary entry.

The inline emitter can remove an early return of zero for a zero input.
It evaluates unsigned upper bounds along the newly reachable path,
starting with that input fixed to zero. Only straight-line assignments to
fresh temporaries, constants, copies, safe additions and multiplications,
recognized bit widths and saturating products qualify. The path must
return zero without overflow, observable writes or precondition checks.
For example, multiplying a count by a bounded function of a bit width
then needs no separate test for an empty collection.

The same zero return is redundant for the product of an unsigned input
and its predecessor when both factors widen to at least twice the input
width before wrapping multiplication. The result may also have a constant
right shift smaller than the product width. At zero the inline Rust
subtraction wraps to the largest input value, but the other factor is
zero. For positive inputs the subtraction and product are exact. The
checked source and the C emitter retain the guard.

For a conditional unit increment, the inline emitter also offers an
active counter. The source must preserve the count and return zero on a
key mismatch or a count at or above the limit. Otherwise it writes the
incremented count and returns one exactly when it reaches the limit.
The emitter checks both writes, the guard and the result tags.

`active_<symbol>::Counter::new(count, limit)` accepts only unsigned
counts below the limit. Private fields preserve that invariant between
steps. `step(a, b)` returns the updated count together with a successor
counter on a miss or a nonterminal increment. Reaching the limit
returns the count and `None`. Each increment fits even at the largest
limit. A loop that uses the returned state needs only the initial
range check. The regular inline and C entries accept all input words.

For a single unsigned argument and a positive literal limit, the
[counter emitter](../crates/makoto-cgen/src/bounded_counter.rs) recognizes
`if index >= LIMIT { return index; } index + 1` on 8-, 16-, 32- and
64-bit words. Both returns must match exactly. The additional inline
entry `slot_<symbol>::Slot::new(index)` returns `None` at or above
the limit. A successful construction stores the original index in a
private field. `index()` recovers it and `advance()` adds one without
retesting the bound. This addition fits even when the limit is the
largest representable word. A host that has already indexed an array
of that length can often eliminate the constructor check as well.
The total function remains available for arbitrary inputs.

The short-circuit byte predicate `if i < end && i + 1 == end { 1 } else { 0 }`
also exposes `slot_<symbol>::Slot` for two unsigned words of the same
width through 64 bits. The constructor rejects only the largest word.
That index can never satisfy the guard. For every other index,
`slot.precedes(end)` tests `slot.advance() == end` for any supplied
end, including zero. Equality implies the original strict guard.
The slot retains the original index and can be reused across different
ends. A caller with arbitrary words can use
`Slot::new(i).is_some_and(|slot| slot.precedes(end))` or the total byte
entry. Changing the guard, addition, comparison or result arms prevents
this specialization.

`Slot::check` accepts an array of fresh `(index, end)` pairs and returns
an array of Boolean results in the same order. The length is a const
generic and can be zero. No index needs prior validation. The portable
path uses guarded addition for arrays shorter than four. For longer
arrays each lane tests `end.saturating_sub(index) == 1`. When the index is at least
the end, subtraction yields zero. Otherwise the difference is exact
and equals one precisely at the predecessor. This form lets the host
compiler use vector subtraction without a separate overflow check.
For four and eight pairs the helper visits the second half first.
For lengths above 32 divisible by 16 it visits blocks of 16 from
the end. Other lengths use a single forward pass. Within each block
it reads forward and writes each result to its original position.
The scalar entry and the C interface are unchanged.

For two or four `u64` pairs on little-endian AArch64 targets with
NEON enabled, the inline emitter uses a register-only fast path.
It subtracts the two indices in parallel with unsigned saturation,
then compares each difference to one. Each resulting lane contains
all zeros or all ones. A byte table lookup selects the high byte of
each lane in input order at offsets 7 and 15, plus 23 and 31 for
the second vector. Shifting those bytes right by seven yields one
Boolean per pair. The input can contain any words, including the largest
index followed by an end of zero.

This specialization uses a target-gated Rust `unsafe` block for the
NEON intrinsics. It uses ordinary Rust indexing and constructs each
vector from scalar values, without relying on tuple layout. A crate
that forbids unsafe code cannot include this helper on those targets.
The result contract covers returned Booleans. Saturating instructions
can set the processor's cumulative saturation flag. Other targets,
word widths and lengths retain the portable loop.

For an exported integer comparison written as `if a < b { 1 } else { 0 }`
with a byte result, the inline emitter can also provide a Boolean
`predicate_<symbol>` entry. It accepts all six comparisons with one or
two integer parameters and integer literals. The comparison must feed
the conditional directly and the only result assignments must be one
on the true arm and zero on the false arm. The Boolean entry uses the
same typed operands and comparison as the byte entry. This lets a
caller branch on the result directly. Both the original Rust signature
and the C interface remain available.

For a single byte tested for equality with 0, 1 or 2, the additional
`order_<symbol>` entry accepts a Rust `core::cmp::Ordering`. It applies
the same encoding as the ordering exports, with 0 for less, 1 for equal
and 2 for greater. The generated function can test the ordering directly.
Callers with arbitrary bytes retain the original predicate and byte
entry, including on values above 2.

The [guarded predicate emitter](../crates/makoto-cgen/src/guarded_predicate.rs)
also accepts three short-circuit forms returning one for true and zero
for false. The inputs must be passed by value, with a byte flag and
unsigned 16-, 32- or 64-bit words.

- For `flag == 0 || word == K` with a nonzero literal, `prefix_<symbol>`
  accepts a Boolean flag and a callback returning an optional byte
  slice. A false flag returns true without invoking the callback.
  Otherwise it calls once and compares the first word's bytes with
  the big-endian representation of `K`. Missing or short slices stand
  for a zero word. The comparison ignores trailing bytes. It is a
  private helper with an inlining hint, so the Rust optimizer decides
  for each caller whether to copy or call it.
- For `flag == 1 && x <= y / K` with a positive literal,
  `predicate_<symbol>` takes two words of the same width followed by a
  Boolean flag. It evaluates the quotient only on the true path.
- For `x >= L && x <= H && flag == 0 && y != 0` with literal bounds
  `L <= H`, `predicate_<symbol>` takes a word, a Boolean flag and a
  second word of the same width. It can test the flag first because
  all four comparisons read only parameters and constants. Both
  endpoints belong to the interval.

The Boolean arguments correspond to byte zero and one. Callers with
other flag values can still use the original byte exports. The emitter
checks both paths through the short-circuit temporary and both literal
results before exposing either entry.

For two byte inputs the release inline emitter recognizes a literal
return guarded by `a == x` followed by a choice between two byte
literals on `a == y && b == z`. It emits one Rust match on the pair,
with a wildcard second byte for the early return. The first-byte
constants must differ. Both inputs must be passed by value and the
short-circuit branches must contain only the corresponding tests
and assignments. Other forms retain their ordinary lowering.

Both release library emitters recognize a signed scaling loop with an
unsigned exponent through 64 bits and a constant positive radix $b ≥ 2$.
The function must reject exponents above a constant cap, start its
counter at zero, check both signed limits before each multiplication,
and write its single output only after all iterations succeed. The
largest power must fit the signed type. The compiler precomputes the
factor $b^e$ and the exact input interval from the two signed endpoints
divided by that factor, truncating toward zero. A product can only grow
in magnitude and keeps its sign. Checking that interval once therefore
preserves rejection at any intermediate step. The generated range test
uses a word-sized modular subtraction and an unsigned comparison, so it
also handles the full interval for exponent zero. Checked builds retain
the source loop.

The compiler replays the same source obligations before emitting either
language. Release lowering relies on those obligations for checked arithmetic
and uses Rust's checked slice indexing. The inline emitter, Rust compiler
and host binding are trusted at stage S0. The source receipt does not
certify a downstream Rust binary.

Public symbols include the package, module and function names. Package and module
lengths delimit the components. Packages containing a hyphen use a separate hexadecimal
encoding of the complete package name. Each header also puts its aggregate types in a
per-package namespace. A root module exports its public functions. Dependency functions,
private helpers, test entry points and intrinsics have no symbols in this interface.
The C compiler implements the target’s aggregate return and argument conventions from
the generated declarations. A by-value Core parameter uses a C value, a mutable loan
uses a pointer and a shared loan uses a const-qualified pointer. Ghost values are erased.

Foreign callers provide valid initialized Makoto values, live storage for every loan
and the separation required by a mutable borrow, including its reachable bytes. A shared
slice borrows its data for reading. Its descriptor contains a data pointer and a
64-bit length. C callers must preserve module invariants for owned values, including
the validated bytes and stored length of a `text::Text`. Use the header produced for
the same package build. [Native string consumer](../examples/norito/native_string/README.md)

The producer and verifier resolve every dependency from its declaring manifest and
apply each dependency's policy to its own grants, interfaces and examples in its
transitive closure when evaluating a release. A downstream example cannot satisfy an upstream
requirement. The root policy and verifier policy cover the entire linked program. Missing
evidence anywhere in the closure prevents compiler acceptance, including for unused functions.

### Exact Git sources

Create a separate directory for a pinned root. Run `kamotsu --package DIR fetch
--catalog FILE --root NAME` to select the root and its reachable dependencies.
Catalog entries use the format in [the library catalog](../libraries/sources.toml).
Offline acquisition reads the exact Git commits in sibling checkouts named for the
packages. An explicit `--online` allows fetching missing commits over HTTPS from
GitHub. The tracked-file SHA-256 covers paths, executable bits and contents,
including files outside the compiler inventory.

`DIR/Kamotsu.sources.lock` records those pins and their manifest edges. Each compiler
load checks them against the bytes in `DIR/objects/`. An ordinary build can run with
Git absent. `update` names one or more pinned packages, and only their pins may
change. Kamotsu keeps every other reached pin as the lock holds it and consults the
catalog only for the named packages and the packages they newly introduce. Two
packages whose new commits exchange module ownership therefore update only together.
A name given twice, a name outside the lock and a named package that the proposed
graph no longer reaches are refused. The preview reports its starting lock, proposed
lock, the outcome for each named package, the packages it introduces and drops, and
the proposal digest. Apply it by supplying the proposal digest to `--apply`; changes
to the reviewed starting lock or proposal require another preview.

Pinned releases ship a `<name>.sources/` directory alongside the artifact, Ofuda,
and evidence. Version 2 of the Ofuda binds the canonical source lock digest in
`sources.lock`. Use the digest printed by `fetch` or `bundle export`; Kamotsu
hashes the canonical lock bytes with its `source` domain tag. Move all four together and run
`kamotsu verify <name>.ofuda <name> --expect-source-lock DIGEST` from a separate
directory to check an independently reviewed source selection, replay the evidence
and reproduce the artifact. The bundle alone can be checked before a release with
`bundle verify`. The digest identifies the selected bytes and declared origins.
Authenticating a publisher requires a separate trust mechanism.

### Restricted source generators

A package can declare one WebAssembly generator. For example, `iroha_pasta` derives its Vesta curve implementation and specification from Pallas. Its reviewed recipe is below. [Vesta source, tool and reproduction instructions](../libraries/generators/iroha_pasta/README.md)

```toml
[generator]
tool = "tools/vesta.wasm"
tool_sha256 = "dfb4c3fa464afc38841fd62ef0471eb714053f769fec04c2bf1342e9bd8c31aa"
inputs = ["src/pallas.mkt", "src/pallas.spec.mkt"]
inputs_sha256 = "3421309551127b60bc12c915d4593db88846809567dd98f62ca07854cafb50be"
outputs = ["src/vesta.mkt", "src/vesta.spec.mkt"]
```

The tool pin is SHA-256 of the raw module. The input pin hashes the ASCII domain `kamotsu.generator.inputs.v1` followed by one zero byte. For each declared input in bytewise path order, append its UTF-8 path, one zero byte and the raw 32-byte SHA-256 of its contents. Paths are relative to the package and disjoint across the tool, inputs and outputs. Outputs must be ordinary `src/<module>.mkt` files or their `.spec.mkt` or `.proof.mkt` companions.

After an intentional input change, review the digest from `generate --inputs-digest`, update the manifest pin and run `generate`. The guest produces all outputs in memory. Kamotsu publishes them only after successful completion and checks destination paths using directory descriptors. `generate --check` works in both editable and pinned roots. Each normal compilation, release and independent verification reruns generators for the packages in the graph and compares their results to the exact source bytes being compiled. Pinned bundles supply their own tools and inputs. `plan` reports declared and observed pins without running generators.

The tool exports linear `memory` and a `generate() -> ()` function. It runs in the integer-only Wasmi interpreter. Its complete external interface consists of two `(i32, i32, i32, i32) -> i32` imports. Pointers address guest memory, paths are exact UTF-8 byte strings, and lengths are in bytes.

| Import | Operation |
| --- | --- |
| `kamotsu.read(path_ptr, path_len, dst_ptr, capacity)` | Return the complete declared input’s length and copy up to `capacity` bytes from its start. Zero capacity queries the length. |
| `kamotsu.write(path_ptr, path_len, src_ptr, length)` | Replace a declared output buffer with `length` bytes, returning that length. The generator must supply every declared output. |

An undeclared path traps and discards the run. The guest has no WASI imports or access to host paths, environment variables, processes, network, clocks or randomness. Each run permits up to 8 MiB of tool bytes, 32 MiB of input, 16 MiB of output, 32 MiB of guest memory, 64 MiB of cumulative host I/O and 50 million units of execution fuel.

### Registry version ranges

A dependency can select a version from a named registry. Each root resolves against one local index snapshot. The package name and registry identify the dependency. Versions in the index are stable `MAJOR.MINOR.PATCH` releases. Requirements use Cargo-style semantic version ranges, including caret, tilde, wildcards, exact versions and comma-separated comparisons.

```toml
[dependencies]
sha2 = { registry = "example", version = "~0.1" }
```

An index is TOML with `format = 1`, a `registry` name and one `[[packages]]` record per release. A registry with no releases can omit the records. Each record carries `name`, `version`, a GitHub HTTPS `url`, the full Git `revision`, and the tracked-file `sha256` from the exact-pin catalog format. All versions of a package share its Git origin. Dependency declarations come from the manifests in the verified commits.

Optional `yanked = true` excludes a release from new selections. An optional nonblank
`advisory = "…"` supplies a notice about that release. An advised release remains
eligible unless yanked. Both fields contribute to the index digest.

This one-package index selects SHA-2 `cd075577`, the library catalog's pin before
`234a3df9`. Put the
index beside the `sha2/` Git checkout for offline acquisition.

```toml
format = 1
registry = "example"

[[packages]]
name = "sha2"
version = "0.1.0"
url = "https://github.com/soramitsu/makoto-sha2.git"
revision = "cd075577ea22a764a9f4b30b2224db24146948c1"
sha256 = "5eb7ac8bace9f973cc694feb66ca4d151e487b2cbee4ab32ebe86f451beb810a"
```

```sh
kamotsu registry digest index.toml
INDEX_DIGEST=sha256:2a5b26645c439e801f5aa104f7e6c82f4edeac794db18e38a8f359ba0482caca
mkdir consumer
kamotsu --package consumer fetch --index index.toml --expect-index "$INDEX_DIGEST" --root sha2 --version '~0.1'
kamotsu --package consumer plan --release
kamotsu registry diff index.toml next.toml
kamotsu --package consumer audit --index next.toml --expect-index "$NEXT_DIGEST"
kamotsu --package consumer update sha2 --index next.toml --expect-index "$NEXT_DIGEST" --previous-index index.toml --preview
kamotsu --package consumer update sha2 --index next.toml --expect-index "$NEXT_DIGEST" --previous-index index.toml --apply "$PROPOSAL_DIGEST"
```

Set `INDEX_DIGEST` and `NEXT_DIGEST` to the digests of snapshots you trust. The digest command identifies a snapshot for review. Kamotsu canonicalizes entries before hashing, so TOML field and record order have no effect. For fetch and update, the lock supplies the expected digest for its own snapshot. A changed index requires an explicitly reviewed digest.

`registry diff OLD NEW` checks the complete history of the two snapshots. A snapshot
of the same registry may add releases and change yanks and advisories. Every earlier
record must keep its name, version, origin, revision and tracked-file digest. A removal
or rewrite reports the old and new values and exits 1. Before acquisition, `fetch`
and `update` over an existing lock accept `--previous-index OLD`. OLD must match
the canonical digest recorded in that lock. Kamotsu checks the full history from
OLD to the supplied index under the same rules as `registry diff`, including
unselected versions. Without OLD it checks the locked records, reports their count
and states that the history of unselected versions was not checked. Fetching an
existing lock preserves its pins and original index digest.

A sibling path such as `leaf = { path = "../leaf" }` supplies no version range.
For any package reached through such a declaration, Kamotsu needs a reviewed binding.
It can replay a held version, including a yanked one. The root can bind the package
with a registry requirement in its own manifest, and the registry root itself has
its root request. The operator can also bind a version with `--pin leaf=1.0.0`.
Every supplied pin must occur in the resulting selection at its exact version and
satisfy all declared ranges. Repeat `--pin` to constrain more than one package.
An unbound path stops resolution even if there is one eligible version or a transitive
package declares a range. The refusal shows the declaration routes and eligible
versions. Naming the path target in an update releases its held version, so a target
without a root range needs an explicit pin whatever else the update names. The lock,
`plan` and `why` retain the original path declaration.

Kamotsu tries eligible versions in descending numeric order. An unavailable candidate
stops resolution until its objects can be acquired, for example from a local checkout
or with `--online`. A failed authentication stops resolution and identifies the failing
record. After authentication, Kamotsu can try an older candidate when ranges conflict,
a manifest requires another Makoto toolchain, a dependency is a binary, or two packages
claim the same module. A binary root's local source modules count toward this check.
Successful fetches and update previews report each bypassed candidate with its version
and reason. Update proposals include these reasons and label every version downgrade.
A failed resolution preserves the previous source lock.

Every declaration of a package in a registry root must name the supplied index's
registry. When requests for one package name different registries, or another
registry than the index's, the report lists every request for that package: the
declaring manifest, the registry, the range and the route from the root. During
resolution it also gives the line and column of each declaration. A request in the
root manifest or in a held release refuses the resolution.
A request in the manifest of an authenticated candidate bypasses that candidate, and
the bypass is reported like the others.

`update` releases exactly the named packages, and Kamotsu fixes that set before it
reads any candidate. Every other locked package that the new selection reaches keeps
its version and pin, including a yanked release. A package leaves the lock only when
no selected manifest declares it any more. A named package that the new selection
would drop is refused, because the result would not contain what the operator asked
to update. When a newer release of a named package needs a held package to move,
Kamotsu leaves the held package where it is. It selects an intermediate release that
the held packages admit, or refuses the update when the named package could only
stay at its locked release. In both cases the report names the release not taken,
the held package and version, and the declaration that needs it to move, so that
package can be named too. If `a@2` requires `b ^2` and `a@1` requires `b ^1`,
`update a` and `update b` are each refused, and `update a b` moves both. A
range in the root manifest is the root's own request and never counts as held: a
release it excludes is reported and the update proceeds.

For each named package the preview says whether it moved or kept its release, and
lists every newer release it did not take with one of three reasons: excluded by a
range that the root, a selected manifest or an operator pin declares; bypassed after
authentication; or yanked. A release that fails only because the releases it needs are
bypassed is itself bypassed, and its reason names them; a range or a held release on
its branch makes it excluded. Kamotsu says that nothing would change only when the
proposed lock has the same bytes as the starting lock. A newer snapshot with every
version unchanged is a change, and the preview shows both index digests. Proposals
use the record `makoto.source-update.v3`, which sorts the names so that their order
on the command line has no effect and binds the compatibility labels and the update
policy ("Compatibility labels and update policy" below). A digest reviewed under
`makoto.source-update.v1` or `v2` no longer applies; preview again.

`audit --index FILE` checks each locked pin in the supplied snapshot before auditing
capabilities and the assumption ledger. A yanked, advised or unknown release produces
a finding and exit status 1. An exact-catalog lock supplies each version through its
verified manifest. Supply `--expect-index` to require a particular audit snapshot.
An update preview reports notices for both its old and proposed selections using the
supplied index. The proposal digest covers both sets of findings, continuity coverage,
operator pins, bypassed candidates and downgrade labels. Repeat the preview's
`--previous-index` and `--pin` options when applying its digest.

Source lock format 2 records the registry name, index digest, root requirement, exact selected versions and each manifest edge. Builds and portable verification check the selected versions and requirements against the bundled sources offline. Registry publication and publisher signatures are separate services.

### Editable roots with registry dependencies

Run `kamotsu fetch --index FILE --expect-index DIGEST` in the consuming
package's directory. Its manifest supplies the root. The command refuses
`--root` and `--version` there. A project whose reachable declarations are all
paths needs no source lock.

Fetch reads the root and follows its editable path dependencies relative to each
declaring manifest. It resolves their registry requests together against the
named index. Every editable package contributes its name and module ownership
before the solver tries a release. An authenticated release that would shadow
an editable module can therefore be bypassed in favor of an older release.
A name must have one source throughout the graph. Inside a registry package a
sibling path addresses the logical catalog. On first fetch it needs a registry
range in the consuming root's manifest or an exact `--pin NAME=VERSION`.

Format 3 of `Kamotsu.sources.lock` records the editable names in sorted order,
the registry pins and versions, the reviewed index digest and each package's
decoded source requests. Loading follows the manifests again and checks the
complete reachable graph against those records. The consuming root owns this
selection even if an editable dependency has a lock of its own. Acquisition
happens during fetch. Ordinary commands read editable files in place and rehash
each selected object under the consuming root's `objects/` directory.
That subtree and the adjacent source lock are reserved control paths.

Source edits take effect on the next command. Changing a decoded path, registry
or range requires a new selection: every loading command and `fetch` refuse and
name `kamotsu update --index FILE --preview`. Changes to TOML layout keep the
selection valid. A replaying fetch can refill missing objects under the existing selection.
The source plan binds the canonical lock digest and the logical source inputs,
so relocating the project and store together preserves the plan.

`kamotsu update [NAME...] --index FILE` in the root's directory reconciles the
lock with the manifests. It compares two sides. The starting side comes from the
lock and its authenticated objects alone, so it works after an editable
directory the lock names has moved or been deleted. The proposed side is the
editable closure as a first fetch captures it, resolved against the supplied
index. Without names the command needs a changed source request: one added,
removed or changed, or a change in the set of editable packages. Otherwise there
is nothing to reconcile, and the packages to move must be named.
`strict_dependencies` and `visibility` are manifest policy, not source requests.
`--catalog` is refused, because format 3 is a registry selection.

The update may move exactly the named pins and every starting pin whose version a
registry request of an editable package no longer admits. Kamotsu fixes this set
before it reads a candidate and records the cause of each forced release: the
declaring package, its manifest location, and the old and new request. Every
other reached pin keeps its version and Git pin, including a yanked release. A
pin leaves the lock only when nothing reaches it, and a newly requested package
is selected as in a first fetch. When the release chosen for a named or forced
package needs a held pin to move, the update is refused and names that pin, its
version and the declaration, so that the pin can be named too. If the root
changes its request for `a` from `^1` to `^2` and `a@2` requires `c ^2`, `update`
alone is refused and names `c`, and `update c` moves `a` as forced and `c` as
named. A forced release loses its held binding as a named one does, so a path
declaration to it inside a registry package needs a range in the root manifest
or an exact `--pin`.

An update stays in the lock's registry. The supplied index must be of that
registry, and `--previous-index` checks every starting pin, including the pins
the update drops. A request for another registry is refused with every request
for that package; changing registry needs a fresh selection, so remove the lock
and fetch again. Removing the last registry request leaves a valid lock with no
pins under the same registry and the proposal's index digest, and a later update
can add to it.

The proposal is the joint-update record with four additions: the forced releases
and their causes, every changed request with its manifest path relative to the
root, the names that changed between editable and registry-selected, and the
capabilities and policy digest of each editable package. An editable package's
sources are reviewed in its own checkout, so the proposal does not snapshot
them. `--apply` recomputes the proposal from the manifests and index on disk and
acquires nothing: the preview read every object that the same inputs need, so an
edit made after the preview leaves the lock and the object store unchanged.

For `--replace NAME=PATH`, every incoming registry range must admit the
replacement's version. An edge from a replacement to an editable dependency
must resolve to the selected directory. A registry request for an unreplaced
pin must use a registry, name and range recorded in the lock. A path to a
pinned sibling is interpreted in the logical catalog. The command traverses
the resulting graph and prunes packages it no longer reaches.

An editable root can fetch before its generator has created the declared
outputs. Those outputs reserve their module names during selection. Run
`generate` to create them before checking or building. The root can also
refresh its own proof-script headers with `prove`.
Portable bundles require fully pinned roots. A release of an editable root is a
version 3 Ofuda, verified in place in the root's directory (§6.2, §6.3).

<!-- milestone 8, package D: compatibility labels and update policy -->
### Compatibility labels and update policy

Every update preview, of a pinned or an editable root, labels each package whose pin or
version the proposal changes. A row is made for every name that both the starting and the
proposed selection hold, pinned or editable, whose Git pin or selected version differs:
named and forced moves, downgrades, and a move to another commit of the same version alike.
A move between a registry pin and an editable directory, either way, also has a row. A
name in only one selection is an introduction or a removal; it keeps its existing record
and has no row. `introduced` and `dropped` compare the complete selections, pinned and
editable names together, so a package that moves between a pin and an editable directory
is listed only under `transitions`. A package that is editable on both sides has no pin
and no row.

Each side of a row is the frozen closure of the package in that side's actual selection
(§2.4): the subgraph of the lock reachable from the package, rooted at it, with the exact
pins and versions, each object rehashed from `objects/`. The starting side needs only the
lock and its authenticated objects, so it works after an editable directory has moved or
been deleted. A package that becomes editable takes its proposed side from the buffers the
update captured: the package and everything it reaches in the proposed graph, never a
second reading of the directory. A package that was editable has no starting side, because
the lock records no snapshot of editable sources. A side that cannot be frozen is null, and
its row is `unchecked` with the reason.

The label comes from the certificates that `kamotsu compat` issued for exactly that
oriented pair. They are looked up under `DIR/<old>/<new>/`, where `<old>` and `<new>` are
the hexadecimal closure identities and `DIR` is `--cert-dir DIR` (relative to the
invocation directory) or, by default, `target/kamotsu/compat/v1` under the control
directory. Only 64-digit lowercase hexadecimal names are candidates. Replay checks
up to 16 in digest order. More than 4,096 directory entries yields `unchecked`,
including when stray files account for the excess.

| Label | Human text | Meaning |
| --- | --- | --- |
| `certified_compatible` | certified compatible | a valid certificate says `compatible` |
| `certified_incompatible` | certified incompatible | a valid certificate says `incompatible` |
| `unchecked` | unchecked | no valid certificate, an exceeded directory limit, or a side without a closure. `reason` says which. |

All valid certificates must agree. The one with the smallest digest decides and is named
in `certificate`. Two valid certificates with different verdicts stop the preview with
`K0211` (`conflicting valid verdicts`). A certificate for the same two releases over
another transitive selection names other closures and does not label the pair, even when
it is copied into the pair's directory. An `unchecked` row still carries both closure
identities, so that the operator can see which pair to certify: `kamotsu compat --from OLD
--to NEW --subject NAME`, with OLD and NEW pinned control directories of the two
selections.

A label speaks only about the package's own public commitments. `compatible` allows added
modules, and a certified label with added modules does not promise that the root still
resolves: a new module can collide with one that the root or another dependency owns. The
root's own `check` after the update stays the gate.

The `update` record adds three fields:

- `compatibility`: the rows sorted by package, each `{package, old_version, new_version,
  from, to, label, certificate, reason}`. A version is the registry selection's, or the
  authenticated manifest version for an exact catalog. `from` and `to` are closure
  identities. An unavailable value is null, and `reason` is null for a certified label.
- `require_certified`: the update policy below.
- `apply_allowed`: whether that policy admits the proposal.

The proposal digest is `H("makoto.source-update.v3", review)` over the whole review, these
fields included, computed before `proposal_digest` and `applied` are added. `proof_impact`
stays `"pending"`. The human preview prints `Compatibility NAME OLD → NEW  LABEL` with the
deciding certificate or the reason, then `closures FROM → TO`; `editable` stands for an old
version that was not recorded and `unavailable` for a missing closure.

**`[updates]`.** A consuming root can require certified compatibility for its updates in
its own `Kotowari.toml`:

```toml
[updates]
require_certified = true   # default false
```

The table is not package policy. Kamotsu reads it into a separate update policy and only
from the consuming root: from the root's file as the update captures it for an editable
root, and from the files of both endpoints when a pinned root itself moves, where either
requirement applies. It is never composed with a dependency's policy and never enters the
package policy, its digest or an Ofuda; a dependency's `[updates]` has no effect. A
verifier policy that contains it is refused with `O0202`. The file is still a
`Kotowari.toml`, in which an absent key takes the strict value (§5.1): a root that had no
`Kotowari.toml` and adds one only for `[updates]` also takes on the strict package policy.
An unknown key in the table and a value that is not a Boolean are errors. An editable
root's update reports them, and a file that is not UTF-8, with the code and location that
`check` gives.

Under `require_certified = true` the preview still succeeds, with exit status 0 and
`apply_allowed: false` when a row is not `certified_compatible`. `--apply` first recomputes
the rows, replays the certificates, and recomputes the policy decision and the proposal.
The digest covers every row's label and deciding certificate, the policy decision and the
starting lock, so a digest reviewed under v2, a removed or replaced deciding certificate, a
changed `require_certified` or a changed starting lock gives another digest, and the apply is
refused. When the digest matches and a row is not `certified_compatible`, the apply is
refused before anything is installed, with one `K0012` per such row, `update requires
certified compatibility for NAME: LABEL`, and exit status 1. Each `K0012` points at the
deciding `require_certified` key, by the logical path `Kotowari.toml` of the root's file.
When a pinned root moves, the first endpoint that requires certification decides, the
starting one before the proposed one, and a note names it. That location is in neither
the record nor the digest. Both locks keep their bytes. Sources fetched to compute the
proposal stay in the content-addressed object store, exactly as after a preview, and no
lock names them. A proposal without rows, for example one that only introduces or removes
packages, is admitted. `fetch` keeps its own selection rules.
<!-- end milestone 8, package D -->

### 3.2 Declared references and edge visibility

The compiler links every module of the closure, so without a rule a package could name a
module of a transitive dependency, and a later release of the package in between could
drop it. A package opts in to R14 with `[package] strict_dependencies = true` (default
`false`). A dependency of a strict package can then say who may see it:

```toml
[package]
name = "packet"
version = "0.1.0"
edition = "2027"
strict_dependencies = true

[toolchain]
makoto = "0.1.0"

[library]
modules = ["packet"]

[dependencies]
wire = { path = "../wire", visibility = "public" }   # appears in the public surface
sha2 = { registry = "example", version = "~0.1" }    # private, the default
```

`visibility` is `"public"` or `"private"`, beside `path` or beside `registry` and
`version`. Any other value is a manifest error, and so is `visibility` in a manifest that
is not strict, because there it would change nothing. Both keys are covered by the
manifest bytes that the plan already binds; they are not written into source locks.

**Declared references (`K0008`).** Every name written in the `.mkt` files of a strict
package P (implementation, spec and proof files) that resolves to an item owned by another
package Q requires Q in P's `[dependencies]`, with either visibility. Such names are `mod q;`
for a linked module, `use q::x;`, a qualified `q::x` in any position (expressions, types,
patterns, struct literals, contracts, specifications, proofs, examples, proof hints) and an
unqualified name imported from Q. Selecting a field or variant of a value, an inferred type,
a built-in and anything the compiler supplies are not references. The diagnostic is at the
reference and names the item, its owner, the manifest that should declare it and the route
of declared edges that links the owner today, for example `p → b → q`. One diagnostic
stands for every occurrence in one module that names one package, and its note gives the count.

**Edge visibility (`K0009`).** Every package Q other than P that owns something in P's public
surface must be declared by P with `visibility = "public"`. The public surface is what a
module of another package can come to depend on:

- all of every spec file: each item, public or private, each `use`, and each example;
- the declaration of every `pub` item of the implementation and proof files: a function's
  parameter and result types, modes, ghost parameters, `requires`, `ensures`, `decreases`
  and effects; a specification function's signature, `decreases` and body; a lemma's or
  axiom's parameters and clauses; every field of a struct, private ones included; the
  variants of an enum; the target of an alias; the base and predicate of a refinement; the
  type and written initializer of a constant;
- P's own definitions that those reach, transitively, private ones included: types with all
  fields, aliases, refinement predicates, specification function bodies and constant
  initializers, including constant expressions inside types such as array lengths.

The body of an executable function, the proof steps of a lemma and an example in an
implementation file are not surface; only the declared-reference rule applies to them. An
item of another package is recorded with its owner and not opened, since its own package's
check covers its definition. A transparent alias of another package is that package's item
too, because a release that changes its target changes P's surface, so it is recorded, and it
is also followed to its target wherever that is defined. If strict P has
`pub type Packet = q::Wire;` and Q has `pub type Wire = r::Token;`, P must declare both `q`
and `r` public, although it never writes `r`. The diagnostic for `r` at `Packet` gives the
route `p::Packet → q::Wire → r::Token`, and each diagnostic gives the remedy: declare the
owner with `visibility = "public"`, or take the item out of the public declaration.

Both diagnostics name the manifest that should change. When the package was read from a
pinned object, the consumer cannot edit that manifest, so the diagnostic names a release of
the package as the place for the change.

Ownership comes from the selected manifests: a library's `[library] modules`, and a binary
root's own source modules. Each package is judged in its own compilation against its own
closure, so a library that every consumer compiles again is judged once. The rules apply
to a strict package wherever it is compiled, as a root or as a dependency, editable or
pinned, in `check`, `build`, `test`, `run`, `prove`, a release and `verify`; a consumer that
does not opt in still receives the errors of its strict dependencies. The findings of every
strict package in the graph are reported together.

**Measuring.** `kamotsu check --strict-dependencies` applies both rules to every package of
the root's graph as if each had opted in, with private edges where a manifest does not say
otherwise. The real manifests are validated first. Findings do not stop the run: every
package whose dependencies could be checked is measured, and a package that could not be
checked is listed with the reason. Ordinary check failures are reported as diagnostics,
separately from the findings. Findings are grouped by rule, referring package and module,
and target package, each with its first occurrence by logical path and position and its
count of occurrences, in the same order in human and JSON output. A summary gives the
packages enumerated, measured and not measured, the findings per rule, and per package the
number of stored proof scripts under `proofs/` that were not examined; this release does not
examine them. Then the root is checked as by `kamotsu check`, unless a package that opted
in has findings, which `kamotsu check` refuses. The exit status is 1 when there is a
finding, when a package could not be measured, or when the check fails.
`kamotsu explain K0008` and `kamotsu explain K0009` describe the two rules.

## 4. `Kamotsu.lock`

The committed lock records the toolchain identity, dependency source trees and each
obligation's goal digest and selected proof (a script digest or `portfolio/<version>`).

- **Format.** TOML in a single canonical form, required byte for byte by the reader: the
  toolchain identity (the same record as the Ofuda's `toolchain`). For a nonempty
  closure a `[dependencies]` table follows, mapping each dependency name in sorted
  order to its source tree digest. This pins its version, module declarations, interface
  sources, policy, proof scripts and transitive sources. Then comes one entry per
  obligation of the package, sorted by id — `id`, `goal`, and `proof`, which is a script
  digest `sha256:…` or `portfolio/<portfolio id>` (for example `portfolio/ukehi_auto/1`). An
  obligation that is not proved is listed without a `proof` key. A lock always lists every
  obligation.
- `kamotsu prove` and `kamotsu build --release` rewrite it; `kamotsu prove --item` replaces,
  in an existing lock, the entries whose id begins with that `<module>::<item>`, and never
  creates a lock that lists only part of the package; `--locked` never rewrites it.
- A `--locked` release compares the **complete** regenerated list against the lock and fails
  on any difference: a different goal list, goal digest or script digest. The comparison is
  made *before* proving, each regenerated entry carrying the proof that is about to be
  attempted (the committed script's digest, or the portfolio); an obligation that then stays
  open refuses the release anyway.
- The toolchain identity in the lock includes the toolchain's build digest (§6.2), so any
  change to the toolchain makes a committed lock stale.
- The lock is build state, not source: it is not part of the source tree digest, it never
  contains an Ofuda digest, and the Ofuda never contains it, so there is no hash cycle.
  Verification does not read it.

## 5. Policy

A **Kotowari policy** is a set of requirements evaluated against an Ofuda. Three are in play:

- the **bootstrap floor**, built into the toolchain and not configurable: every obligation
  `proved`, the assumption ledger empty, the regenerated goal list equal to the certified
  one, every encoding canonical, no native-evaluation evidence, the artifact reproduced;
- the **package policy** — the publisher's declaration, in `Kamotsu.toml` `[verification]` and
  optionally `Kotowari.toml`. `kamotsu build --release` enforces it and records it;
- the **verifier policy** — supplied by whoever decides to accept the artifact
  (`kamotsu verify --policy`); without `--policy`, the built-in strict policy of §5.1.

**Acceptance requires all three to pass.** A policy shipped by the publisher cannot grant
itself authority — the package policy is recomputed and evaluated by the verifier, and can
only add requirements. Policies compose monotonically: allow-lists intersect, minima take
the maximum, mandatory Booleans are or-ed. There is no key that disables an obligation
family.

Rules of evaluation:

- The **policy digest** is `digest(policy, canonical JSON of the resolved policy record)` —
  the record after the manifest shorthand, the policy file and the defaults have been
  combined — so that a policy spread over two files, or the built-in policy with none, has
  one identity. The policy digest of an acceptance (§6.3) is the verifier policy's.
- "**Public exec function**", for contract placement and example minima, means a `pub`
  executable function that is not a `#[test]`; `main` is included if it is `pub`.
- An example **counts** toward a minimum only when every one of its goals is in the
  obligation list and `proved`. The only exemption from the negative minimum is a *singleton
  outcome* (ch. 02 §10.2), and an exempt function has no negative examples.
- The capability ceiling `allow` applies to the union of the granted, used and reachable
  sets.
- `public_contracts_in_spec_files` is decided from the regenerated sources (which public
  functions have their contract outside a spec file), not from the Ofuda.
- A requirement the toolchain can never meet is reported before any proving, and still
  refuses a release in which every proof is accepted.

### 5.1 `Kotowari.toml` and the built-in strict policy

The values shown are those of the built-in strict policy.

```toml
[policy]
minimum_stage = "S0"
kernels = []                           # accepted kernel build digests; empty = exactly the running toolchain's

[specification]
public_contracts_in_spec_files = true  # every pub exec fn is declared in a *.spec.mkt
positive_examples = 1                  # minimum per public exec function
negative_examples = 1                  # minimum per public exec function, unless exempt (ch. 02 §10.2)
review_attestations = 0                # distinct signatures over the complete specification
reviewers = []                         # accepted reviewer public keys (verifier policy only)

[capabilities]
allow = ["io"]                         # ceiling the artifact's capabilities must fit

[reproducibility]
rebuild = true                         # verification must reproduce the artifact bytes
```

Unknown keys and values are errors. A key absent from a `Kotowari.toml` takes the strict
value shown above. `kernels = []` means exactly the running toolchain's kernel, which
verification enforces by comparing toolchain identities; a non-empty list additionally
requires membership, and two lists compose by intersection (disjoint lists accept nothing).
`reviewers` is meaningful only in a verifier policy and is an error in a package's own file.
The release driver and independent verifier each require at least one review
by default, including on locked rebuilds. Both need `--policy FILE` with trusted `ed25519:<64 lowercase hex digits>`
keys and `--reviews DIR` containing the corresponding raw 64-byte signatures named
`<hex>.sig`. The largest threshold across the closure, verifier and default applies. Each
signature covers the [complete signed subject](../docs/specification-review.md#signed-subject)
(ch. 02 §10.3). A missing quorum or invalid review gives O0915. A pin alone cannot
satisfy the threshold. Compatibility rejects a decrease of an owner's threshold.
A compatibility result addresses the source relation and carries no signed approval.

The explicit `--unreviewed` local rehearsal is available only when all configured
thresholds are zero and `--reviews` is absent. The driver reports the rehearsal,
retains every other check, and records `reviewed: false` on success. No setting
in the package, lock, environment or Ofuda can request this mode. Each command
must opt in separately. Approved workspace builds resolve signatures relative
to `--reviews DIR` in a subdirectory named by each member's 64-digit review
digest. The verifier policy is common to the selected roots.

<!-- milestone 8, package D: `[updates]` -->
A package's own file may also hold `[updates] require_certified`. It is the update policy of
a consuming root, read only by `kamotsu update` and never part of the package policy (§3.1,
"Compatibility labels and update policy"). A verifier policy that contains it is refused.
<!-- end milestone 8, package D -->

Ordinary compilation enforces the package and dependency requirements for the assurance
stage, accepted kernel builds, capability ceilings and public specifications. Each
kernel contributing a proof must be allowed by the linked policies. Release and independent
verification additionally evaluate the applicable artifact and reviewer requirements.

### 5.2 The `[verification]` shorthand

The outline's manifest keys, defined. Anything else fails closed.

| Key | 0.1 meaning |
| --- | --- |
| `memory_safety = "required"` | all `memory_safety` obligations proved, plus the ownership, initialization and loan checks. No other value accepted |
| `arithmetic_safety = "required"` | all `arithmetic_safety` obligations proved. Explicit `%` operators remain legal. No other value accepted |
| `functional_correctness = "required"` | all `functional_correctness`, `termination`, `spec_wellformedness` and `specification_evidence` obligations proved; every public exec function has its contract in a spec file; example minima of at least one positive and one negative per public exec function (a `Kotowari.toml` can raise them) |
| `concurrency_safety = "required"` | the sequential source language has no thread or shared-mutation capability. Compiler scheduling of independent stores belongs to the trusted native backend recorded in the Ofuda |
| `verified_dependencies = true` | recheck the full local source closure under this policy and each dependency's closure under its own policy. The manifest requires `true` |
| `verified_codegen = false` | accepts back-end evidence kind `trusted-native-rebuild`. `true` demands stage S3 and **fails on every bootstrap build** |
| `allow_unproven_assumptions = false` | the assumption ledger is empty. `true` is rejected for release builds in 0.1 |

`verified_codegen = true` and `allow_unproven_assumptions = true` are well-formed claims:
they parse, become requirements of the package policy, and refuse every evaluation. A value
the table calls "not accepted" or "rejected" without qualification — `memory_safety =
"optional"`, `verified_dependencies = false` — is a manifest error.

The outline's sample manifest therefore fails as written, on `verified_codegen = true`, even
with every proof accepted. That is the intended behaviour: the gate refuses claims the
toolchain cannot back. (As written it is also not a 0.1 manifest: it has no `[toolchain]`
table, its dependency versions omit the registry name, and it uses undefined capability names.)

## 6. Ofuda

An Ofuda binds an artifact to its sources, sealed interfaces, Core program, goals, evidence,
assumptions, toolchain and build recipe.

### 6.1 Encoding

**Makoto canonical JSON** — every value has exactly one byte representation:

- UTF-8, no byte-order mark, no whitespace between tokens, the whole input consumed;
- values are objects, arrays, strings, integers, `true`, `false`, `null`; no floats;
- object keys are unique (compared after decoding) and sorted ascending by their UTF-8
  bytes, which is Unicode scalar-value order;
- integers match `-?(0|[1-9][0-9]*)` and lie in the signed 64-bit range; `-0` is forbidden.
  Anything that can exceed that range — word values up to `u64::MAX`, natural literals of
  the logic — is a string of decimal digits in its own schema;
- strings escape `"` and `\` as `\"` and `\\`; U+0008, U+0009, U+000A, U+000C, U+000D as
  `\b \t \n \f \r`; every other code point below U+0020 as `\u00xx` with lower-case hex; and
  nothing else. No other escape is canonical, so no surrogate escape can appear; text is not
  Unicode-normalized.

A decoder MUST reject non-canonical input, and MUST reject fields unknown to the schema it is
decoding. File extension `.ofuda`. The toolchain ships positive and negative conformance
vectors: non-ASCII keys, alternate escapes, duplicate keys, negative zero, large integers.

Every digest is domain-separated: `SHA-256("makoto." kind ".v1\0" ‖ preimage)`, written
`sha256:` followed by 64 lower-case hex digits, with a distinct `kind` for source files,
source trees, interfaces, Core, definitions, goals, bases, scripts, evidence, the prelude, the proof
library, generated C, recipes, tools, artifacts, policies and the Ofuda itself. The preimage
of a file-like object is its raw bytes; the preimage of a structured object is the canonical
JSON of a record specified where the digest is defined, so list structure and field
boundaries are part of what is hashed. The **Ofuda digest** is the digest of its canonical
bytes. Signatures are *detached* — an endorsement signs an Ofuda digest or an attestation
payload and is carried alongside, never inside, so nothing signs itself. (Norito encoding,
once Norito exists in Makoto: [future].)

The structured preimages, each as canonical JSON:

| Digest | Preimage |
| --- | --- |
| source tree | the `sources.files` array of §6.2: `[{"digest", "path", "role"}, …]` sorted by path |
| interface of a module | `{"edition", "spec": <source digest of its spec file>, "uses": [{"interface": <digest>, "module": <name>}, …]}`, `uses` ascending by module and without the module itself. Only a module with a spec file has an interface; a use of a module without one, and a cycle, are errors |
| policy | the resolved policy record (§5) |
| toolchain build | `[[path, lower-case SHA-256], …]` sorted by path, followed by `["rustc", <compiler version line>]`. The inventory covers the workspace manifests and lock file, every crate's manifest, build script and sources, the vendored mimalloc C sources and headers, the embedded `std/*.mkt` modules including `intrinsics.spec.mkt`, the tool-owned Lean sources, both Lake manifests and the embedded Lean distribution checksum. Tests, documentation and generated output are excluded. The bootstrap names its build by these inputs because compiler binaries can vary across hosts and profiles. Any change to a toolchain source identifies a different toolchain |
| proof library | `[[path, <source digest>], …]` sorted by path over the proof library's sources; checked at run time to be the sources of the library the producer actually imports |
| kernel build, base | appendix A1 §9 (the base's `support` member lists the termination-support module with its source digest) |
| goal, definitions, prelude | appendix A1 §9 |
| script, evidence | appendix A2 |

### 6.2 Contents

The example shows a version 1 certificate. The format version `ofuda` is the
certificate's source mode: it says where a verifier takes the linked sources from.

| `ofuda` | Released from | `sources.lock` | Verified from |
| --- | --- | --- | --- |
| `1` | an editable tree without a source lock | absent | the package directory |
| `2` | a pinned root (source lock format 1 or 2) | required | the portable `<name>.sources/` sidecar |
| `3` | an editable root with a locked registry selection (source lock format 3) | required | the root's directory, in place |

The source lock the build loaded decides the version; no option chooses it.
`sources.lock` is the digest of that lock's canonical bytes. All three versions use
the same linked inventory, proof records and artifact fields. A version 2 and a
version 3 certificate with the same lock digest are different certificates, because
they are verified from different places.

A version 3 certificate binds the bytes of every linked source file: the root's, its
path dependencies' and its registry packages'. Through the lock digest it also binds,
for the registry packages, the registry, the index snapshot, the versions, the Git
origins, the commits and the tracked-tree digests. It does not bind where the root
and its path dependencies came from: they are verified as the bytes present in the
checkout. It is not portable: a verifier needs the checkout, its source lock and its
objects. Publishing a package freezes its root as an exact source object; that is a
later milestone.

```jsonc
{
  "ofuda": 1,
  "edition": "2027",
  "stage": "S0",
  "package": { "name": "ledger", "version": "0.1.0", "kind": "bin" },
  "entry_points": ["main::main"],
  "toolchain": {
    "makoto": "0.1.0", "build": "sha256:…",
    "kernel": { "name": "lean4", "version": "4.30.0", "build": "sha256:…" },   // tool digest of the installed file inventory (A1 §9)
    "prelude": "sha256:…", "proof_library": "sha256:…", "portfolio": "ukehi_auto/1",
    "ukehi_rules": 1, "saniwa_profile": "saniwa/0.1"
  },
  "sources": {
    "tree": "sha256:…",                       // over the sorted (path, role, digest) records
    "files": [ { "path": "src/ledger.spec.mkt", "role": "spec", "digest": "sha256:…" }, … ]
  },
  "interfaces": [ { "module": "ledger", "digest": "sha256:…" } ],
  "core": "sha256:…",
  "definitions": "sha256:…",
  "base": "sha256:…",                         // base digest (appendix A1 §9): what evidence is bound to
  "capabilities": { "granted": ["io"], "used": ["io"], "reachable": ["io"] },   // manifest grant; effects occurring in any function; effects reachable from the entry point
  "obligations": [
    { "id": "ledger::transfer#s12.overflow.1", "class": "overflow", "span": "src/ledger.mkt:14:5",
      "goal": "sha256:…", "status": "proved", "evidence": "sha256:…",
      "axioms": ["propext"], "depends_on": [] }
  ],
  "summary": { "total": 61, "proved": 61, "assumed": 0, "open": 0 },
  "assumptions": [],                          // { kind, id, span, statement } — empty in a release
  "examples": [
    { "function": "ledger::transfer",
      "positive": [ { "example": "ledger::@example1", "goals": ["ledger::@example1#d.example.1", "…"] } ],
      "negative": [ { "example": "ledger::@example2", "goals": ["…"] } ],
      "exempt": null }                        // or the reason, e.g. "singleton outcome"
  ],
  "environment": ["E-HW", "E-OS", "E-STACK", "E-IO", "E-CC"],
  "codegen": {
    "evidence_kind": "trusted-native-rebuild",
    "target": "arm64-apple-macos",
    "generated_c": "sha256:…",
    "recipe": { "id": "cc-macos-arm64/1", "digest": "sha256:…" },
    "tools": { "cc": { "version": "Apple clang 21.0.0", "digest": "sha256:…" },
               "linker": { "…": "…" }, "sdk": { "…": "…" } },
    "reproducible": true
  },
  "artifact": { "name": "ledger", "size": 33608, "digest": "sha256:…" },
  "package_policy": { "digest": "sha256:…", "verdict": "pass" }
}
```

The evidence bundle accompanies the Ofuda. In 0.1 it is a directory `<name>.evidence/`
containing one regular file per distinct selected evidence object of appendix A2, named by
the 64 lower-case hex digits of its digest — the digests in `obligations[].evidence`. A
verifier checks each file's canonical bytes against the digest that names it.

Every field is **normative and regenerable**, except the evidence digests, which identify
the evidence that was selected. Nothing in an Ofuda is believed because it is written there.

Beyond canonical JSON, an Ofuda has one admissible form:

- **Orders.** `sources.files` by path; `interfaces` by module; `examples` by function;
  set-valued lists (capabilities, axioms, `depends_on`) ascending; `environment` in the
  order of ch. 00 §4.2; obligations, assumptions, entry points and an example's goals in
  production order. A reader rejects any other order and any duplicate.
- **Vocabulary.** Source roles: `manifest`, `policy`, `module` (the root module included),
  `spec`, `proof` (a `.proof.mkt` companion), `script` (a file under `proofs/`). Statuses:
  `proved`, `assumed`, `open`. Ledger kinds: `axiom`, `assume`. A `bin` package uses
  `trusted-native-rebuild` with tools `cc`, `linker` and `sdk`. A `lib` package uses
  `{"evidence_kind":"canonical-core-rebuild","reproducible":true}` for a reproduced
  artifact. Its entry point list is empty and its environment excludes `E-CC`.
  A package that calls `read_byte` records `E-INPUT` in its environment. A package
  that uses call-scoped scratch storage records `E-WORKSPACE`. Verification regenerates
  both conditions from the linked Core.
  `package_policy.verdict`: `pass` or `fail`. `exempt`: `null` or `"singleton outcome"`.
- **Spans** are `path:line:column` with a package-relative path; an obligation or ledger
  entry without a source location is not admissible.
- **Per-record consistency** is checked by the reader: an obligation's class agrees with its
  id; `evidence` is present exactly when the status is not `open`; an exempt function lists
  no negative example; an example's goals are of class `example`. Relations *between* parts
  — the tree digest against the files, the summary against the obligations — are not the
  reader's business: they are normative fields, compared with the regenerated certificate at
  step 4 or 5 of §6.3, which is what makes "an obligation removed" a refusal there.

In the source tree, files that are not sources — anything in `src/` that is not `*.mkt`, in
`proofs/<module>/` that is not `*.proof` — are ignored: they are never read, so they can
influence nothing that is hashed or compiled. Source names are ASCII (they derive from
identifiers), so no two can collide under Unicode normalization; a non-ASCII candidate name
is rejected. The evidence bundle, by contrast, admits nothing but its evidence files.

### 6.3 Independent verification

`kamotsu verify <ofuda> <artifact> [--policy P] [--expect-source-lock DIGEST]` checks
one immutable source snapshot. Step 2 takes the sources from where the certificate's
version says they are. Before anything is compiled, it refuses a source selection the
certificate does not bind:

- Version 1 reads the package in the invocation directory. A directory with a source
  lock is refused, because that lock selects sources the certificate does not bind.
- Version 2 reads the accompanying `<name>.sources/` bundle, checks its lock against the
  certificate and rehashes its objects. A source lock in the invocation directory must
  be the bound one, so the certificate is refused in an editable root.
- Version 3 reads the editable root in the invocation directory. The directory must
  have a `Kamotsu.sources.lock`, that lock must be format 3, and its digest must be the
  certificate's. Kamotsu then loads the root as every command does: editable files in
  place, every object rehashed against its pin. It never reads a sidecar and never
  uses the network.

`--expect-source-lock` must name the lock the certificate binds; a version 1
certificate binds none. Each refusal names the condition that failed, with both
digests where there are two. The following steps apply to every version.

1. **Decode** the Ofuda strictly.
2. **Inventory the sources by its own rules**, never from the Ofuda's file list: the
   manifest, the policy file if present, the binary root module when applicable, every
   module declared by `mod` or the library manifest in the full dependency closure,
   their `.spec.mkt` / `.proof.mkt` companions, and the proof scripts under `proofs/`. Reject
   a companion or script that belongs to no declared module or item, duplicate roles, paths
   that escape the package, symlinks, and paths that collide under case folding or Unicode
   normalization. Hash raw bytes; the tree digest is over the sorted `(path, role, digest)`
   records. Generated output, version-control data, the lock and detached endorsements are
   not sources.
3. **Regenerate** Core, the trusted definitions, the interface digests, the capability sets,
   the assumption ledger, the per-function example records and the **entire goal list**, and
   take the stage, toolchain and kernel identities from the running implementation.
4. **Compare** the regenerated source, goal and running-toolchain fields of the Ofuda with
   what was regenerated — package kind and entry points, sources, interfaces, Core,
   definitions, toolchain, stage, capabilities, obligation ids, classes and goal digests,
   ledger, examples and exemptions, environment assumptions — and reject any mismatch. In
   particular the goal list must be equal: same ids, same goal digests, none missing, none
   extra.
5. **Replay.** Recompute the content digest of each selected evidence object and compare it
   with the digest that selects it; replay it with Saniwa — no cache, no search, no proof
   script; then recompute and compare statuses, exact axiom sets, dependencies and the
   summary counts.
6. **Evaluate every source-checkable policy predicate** of the bootstrap floor, the
   recomputed package policy and *P* (§5), on the regenerated certificate. The recorded
   package-policy digest is compared with the recomputed one here; its verdict at step 8.
7. **Rebuild.** For a library, compare the regenerated canonical Core bytes with the
   recorded artifact digest and every byte of the supplied artifact, then proceed to
   step 8. For a binary, if the verifier has no native tool environment, stop here and report
   *source-proof replay passed*, with the native checks pending. A verifier that has native
   tools whose identities differ from the recorded ones **refuses** — it cannot tell an
   edited record from a different host — saying that steps 1–6 passed and the native checks
   could not be completed. Otherwise: regenerate C and
   compare its digest; verify the identities of the recipe template the verifier's own
   toolchain selects for the stage and target (§7.3) and of its tools against the recorded
   ones; check the linked imports; and compare **every byte** of the rebuilt artifact with
   the recorded artifact digest and with the presented artifact.
8. **Evaluate the remaining policy predicates** — those that depend on the rebuild,
   mandatory reproducibility among them.

Outcomes: **accepted** — issued only after every normative comparison of steps 1–8 and all
three policies have passed; **source-proof replay passed** — steps 1–6 passed on a verifier
without the native tool environment, which is a different outcome and never an acceptance;
**refused**, with reasons. No bytes are ever masked to make a rebuild compare equal.

An acceptance is a decision for the triple (Ofuda digest, artifact digest, policy digest) —
which is the unit a deployment system would record. What that decision means is exactly
Guarantee G of chapter 00.

## 7. Back end

### 7.1 Bootstrap: restricted C11 [0.1]

Makotoc emits one closed C11 translation unit per package, in a stable order, from Core, and
invokes the native C compiler using its host target recipe (§7.3). C was chosen
over a Cranelift-style generator (which adds a dependency while leaving semantic preservation
exactly as unproved) and over a bespoke native emitter (which would put instruction selection
and the ABI ahead of the proof language).

The emitter is kept small enough to inspect, and obeys:

- **Order.** Core's explicit temporaries are emitted as C locals and Core's statements as C
  statements, in Core order — calls and initializers included. The emitter never relies on
  C's argument or operand evaluation order. When an integer or boolean call result is copied
  immediately into a local and that copy is its only executable use, checked and release C
  write the result directly to that local. The call executes at its original statement.
- **Local declarations.** In checked and release C, a function with eight or more executable
  local slots groups declarations by their complete C type, up to 16 names per declaration.
  Scalar values and aggregate values retain their own slots. Reference parameters retain
  their individual pointer declarations. Clang and GCC mark the grouped locals as possibly
  unused, so a value can be computed solely for its effects or checks.
- **No reliance on undefined behaviour being absent.** Proofs remove *checks*, never
  definedness margins. Words are held in exact-width unsigned carriers. An operation is
  performed on operands first widened to an unsigned type at least as wide as `unsigned int`
  and at least as wide as the result needs, and the result is masked to the declared width —
  casting the result of a promoted `uint16_t * uint16_t` is too late. Signed interpretation,
  negation, signed division and remainder, arithmetic right shift and narrowing go through
  small helper functions that never perform an out-of-range signed conversion or a signed
  left shift of a negative value, and that have a defined branch for every input, including
  the off-domain ones (zero divisor, `MIN / -1`, invalid shift count) that a release build
  has proved unreachable. A full-width product does not fit a 128-bit signed intermediate:
  for `u64` and `usize` the fit of a checked product is decided with a 128-bit unsigned
  product or an equivalent overflow predicate, a wrapping product is the low 64 bits of the
  unsigned multiplication, and a signed interpretation is taken only after the width
  reduction. For checked signed 32- and 64-bit addition and subtraction, the emitter
  uses compiler overflow builtins when available. The portable path checks the sign
  bits of the operands and the unsigned sum or difference. Checked signed multiplication through 32 bits tests the exact 64-bit product
  against the destination range. At 64 bits the backend uses a compiler overflow predicate
  when available, or divides the permitted magnitude by a nonzero operand before comparing.
  For a checked integer cast the emitter compares the source and destination
  type ranges during compilation. It emits an overflow guard only when some source value
  falls outside the destination range. For signed narrowing the guard adds a bias
  modulo the source width to map the valid interval onto an unsigned interval starting
  at zero. Casts involving an unsigned type test the common upper bound directly.
  Compiled with `-fwrapv -fno-strict-aliasing`.
- **Widening sums.** A unit-stride loop that adds unsigned slice elements to a
  local 64-bit unsigned accumulator can sum groups using a partial sum twice
  the width of an element. Each group fits its partial-sum type. Checked additions replay a group
  in source order if its total could overflow the accumulator. The original
  loop handles the remaining elements and any span that fails the range guard.
- **Byte counts.** A loop that compares consecutive bytes against a threshold
  and increments an unsigned counter on each match can sum the matches in
  groups of 16 or 64. The guard checks the input extent and that the counter
  can accommodate a hit at every remaining position. Otherwise the loop
  executes its original bounds and arithmetic checks in order.
- **Slice comparisons.** A loop that advances one byte at a time and returns a
  boolean or integer constant on the first mismatch can compare eight or 32 bytes
  at once. The emitter checks both spans, including any starting offsets, before
  loading a group. A short or invalid span follows the original byte-by-byte loop
  so that an early mismatch can still return before a later bounds fault.
  When a unit-stride loop returns the first differing index of two integer slices
  or arrays, it can skip 64-byte groups of equal elements. It compares the first
  element in source order, checks both extents, then resumes the original loop at
  the first group with a difference. Wider integer comparisons that return a
  constant on mismatch can return that constant as soon as a group differs.
- **Lexicographic byte order.** A 0.1 release C library can use C11 `memcmp`
  for a pure function over two shared byte slices. The emitter matches the
  complete Core body, including a zero-based unit stride, both length guards,
  the first lesser or greater byte returning 0 or 2, and a length tie-break
  returning 1 for equality. It uses only the sign of the comparison and reads
  only within the shorter length. Through 16 bytes, fixed-size reads of
  the first and last bytes cover that span. Any overlap has already compared equal before
  the second read. An empty span needs no data pointer. Checked builds and
  standalone executables retain the source loop.
- **Byte ranges.** A release library can skip the common prefix of two byte
  streams before the loop that compares them. The streams can be ranges of one
  buffer, or of slices, arrays and vectors in local values and struct fields.
  The [analysis](../crates/makoto-cgen/src/stream_prefix.rs) evaluates one
  iteration for two equal bytes. That iteration may only move each cursor by one.
  It must test at least one limit. Each test besides the one of the two bytes must
  compare values of an unsigned 64-bit type whose distance falls by one per
  iteration. The analysis follows such values modulo 2^64, as release arithmetic
  computes them.
  It stops following a value that changes to another type, and starts again only
  when a narrower unsigned value widens to 64 bits. A loop whose limit is computed
  in `BigInt`, `BigUint`, a signed or a 128-bit type is therefore not rewritten.
  Neither is a loop whose iteration for equal bytes divides or shifts a `BigInt` or
  `BigUint` or takes its remainder, even with a constant right operand. The loop can
  still do so after a difference.
  Both compared subscripts must advance by one. Every other subscript of the
  iteration must advance by one or stay fixed. A division or shift needs a
  constant right operand that cannot fault. The analysis then evaluates a smaller
  and a larger left byte. Neither may continue the loop. The smallest distance to
  a limit at the entry gives the number of bytes to compare. The comparison runs
  only if every subscript that it passes over lies within its sequence. If a smaller
  and a larger left byte return different constants, `memcmp` orders the two ranges.
  Equality and the position of a difference read whole words inside them.
  If a difference returns constants or the position, and has no other effect,
  subscript or possible fault, the function returns immediately. Otherwise the
  cursors move to the first difference. They also do so in a function that
  releases big integers at its exit. The original loop always follows. It
  runs the remaining iterations, including those of a range that leaves its
  sequence. Checked builds and standalone executables retain the source loop.
- **Checked signed addition.** Release libraries recognize a complete Core
  helper taking two same-width signed values and a mutable output. For a
  positive second operand `b`, the helper rejects `a > MAX - b`. For a
  negative `b`, it rejects `a < MIN - b`. Each rejection returns 0 without
  touching the output. Success stores the sum and returns 1. Inline Rust
  uses `checked_add`. C adds unsigned representations and checks whether
  the sign bit of the result differs from both input signs. This works
  for signed widths from 8 through 128 bits without signed C overflow.
- **Unsigned bit width.** A release library can replace a count of halvings
  until zero with the input width minus its leading zero count. The
  recognizer requires the complete unsigned loop, including a zero initial
  count and an early return capped at exactly the carrier width. Inputs
  through 64 bits reach zero before that guard can fire. Inline Rust uses
  `leading_zeros`. C checks for zero before using `__builtin_clzll` on
  supported 64-bit carriers and otherwise counts shifts. Both optimizations
  leave checked C and standalone execution unchanged. They rely on the
  release emitters and do not change the source proof obligations.
- **Integer searches.** A unit-stride loop over a shared byte slice that returns
  its cursor when a byte equals a literal or immutable byte parameter can skip groups
  of 16 or 64 bytes. This applies with the test immediately before or after the cursor
  increment. The emitter checks the range before loading whole words and leaves the
  matching group and tail to the original loop, preserving its return value and faults.
  A scan for the first byte that differs from a literal or a byte parameter can
  also skip groups of equal bytes. The first scalar iteration handles an immediate
  mismatch. The grouped path checks its full span before loading it.
  The same equality and inequality searches over 16-, 32- and 64-bit integers
  can compare 64 bytes of elements at a time. The first scalar iteration handles
  an immediate hit. If a group contains a hit, the scalar loop locates its first
  position. Signed and unsigned needles use their full element width.
- **Layout.** Arrays are structs wrapping fixed arrays (value semantics); `()`, empty
  structs and zero-length arrays have a one-byte sentinel representation; `Option` and enums
  are tagged structs; slices are a base pointer and a length; reference parameters are
  pointers. Equality compares members individually and only active payloads; padding is
  never read or compared. Byte width, integer widths and the layout assumptions are asserted
  with `_Static_assert`. For fixed arrays of integers, booleans or fieldless enums,
  equality compares complete groups of 16 bytes and stops at the first differing
  group. Each enum comparison reads its tag. Any remaining elements are compared
  separately using the array length known at compile time.
- **Console.** Output intrinsics write exactly the bytes of ch. 01 §6.4, with explicit
  lengths. Integer output converts two decimal digits at a time and writes the signed or
  unsigned result in one call. An immediately following single-byte literal or
  `println()` can share that write. A boolean followed immediately by a short
  literal or `println()` can also use one write. Two adjacent string literals,
  or a string literal followed by `println()`, can be joined at compile time.
  Every `println()` flushes the stream after its newline. `read_byte` reads one byte or clean EOF,
  subject to `E-INPUT`.
- **Host operations.** `os_wipe` clears the supplied slice using volatile byte stores.
  Calls that require the external host runtime are refused during proof generation.
- **Slice loop bounds.** For a flat reduction such as `while i < end`, checked and release
  C can compare `end` with the input slice lengths once before the loop. A saved length
  or computed prefix in an immutable `usize` local is eligible when the loop head reads
  it before doing other work. In a forward loop that ends with `i += 1`, the body
  may also contain short `if` or `match` arms that preserve the cursor. One guard
  covers the slice bounds used by those arms. A countdown `while i > start` that begins with `i -= 1`
  can check the initial cursor against the slice lengths when the rest of the body
  preserves the cursor. A failing comparison selects the original ordered loop,
  including its per-access checks. Array offsets computed inside the loop keep their
  original evaluation order.
- **Cursor bounds.** Release C can also check a subscript once at the entry when its
  check depends on the data of earlier iterations. The
  [analysis](../crates/makoto-cgen/src/cursor_bounds.rs) follows each path through an
  iteration without nested loops and applies to borrowed slices. The middle of a halved
  search interval stays below the end of the interval, so the first end has to fit the
  slice. The subscript can add a fixed offset and scale the middle by a constant. A cursor
  that advances by at most one, and on no path further than the cursors in the loop head
  together, stays within the distance from those cursors to their limits. That distance
  at the entry has to fit behind the cursor. This covers a filter that appends each
  element at most once, and a merge or intersection. A failing condition selects the
  original loop with its per-access checks. A subscript or limit that reads a scalar
  through a reference never qualifies, because a foreign caller could make the reference
  overlap a stored element. Other cursors keep their checks, which the
  processor predicts. An entry test would slow short loops.
- **Loops in 0.2 programs.** The loop forms above depend on the statements and types of
  the loop itself. A loop with only 0.1 statements and values compiles in the same way
  if another part of the program uses a 0.2 construct. Loops that contain `break`,
  `continue`, wide integers, tuples, payload enums or subslices keep the 0.2 lowering,
  apart from the skip of a common byte prefix. Automatic parallelization and bulk
  kernels apply to 0.1 programs only. In a 0.2 program the C compiler can still
  vectorize the guarded form of a pointwise map.
- **Automatic parallelization.** A pointwise map reads only its own input elements and
  loop-invariant scalars and writes a distinct output element. The native back end
  recognizes such loops in Core. Contiguous fills of at least 512 bytes can use a
  byte fill when every byte of the integer value is equal, including runtime zero.
  In release mode the source proofs also justify checked
  addition, subtraction, multiplication and eligible shifts, including a shift count
  captured from a function parameter. The generated range and overlap guards select the
  fast path. On macOS the runtime partitions sufficiently large maps with substantial
  work per element across workers and joins them before the loop returns. Small maps,
  unsupported bodies and failed guards preserve scalar execution. The scheduling theorem
  counts every index once for any order of the workers. The checked-map theorem proves
  that if the scalar expression succeeds with its specified value at each index, every
  interleaving of the chunks produces that value and preserves memory outside the range.
  For each valid chunk index, the unsigned word model of the C worker computes the
  same offset and length as the schedule. The multiplication, offset, length and
  exclusive end fit in `size_t`. The length adds one to the quotient only when
  that chunk is assigned a remainder element. For valid aligned buffers, the unsigned
  size and address-distance guards imply that every input stream is either exactly in
  place or disjoint from the writes. Pointer provenance and machine-code translation
  still rely on the trusted back end.
  [Scheduling proofs](../formal/lean/Makoto/NativeLoops.lean) · [Checked-map proof](../formal/lean/audit/ParallelMap.lean) · [Chunk arithmetic proof](../formal/lean/audit/ParallelChunkWords.lean)
- **Borrowed tree folds.** In 0.2, checked and release C can use a continuation
  stack for a total function with a shared record argument, a `u64` measure
  argument and a scalar result. The [analysis](../crates/makoto-cgen/src/fold_stack.rs)
  checks for direct calls on boxed children, scalar locals, immutable bindings,
  exhaustive branches and no other calls or loops. It computes the locals
  needed after each call. The generated code saves those values and the
  resumption site, evaluates the child and resumes with the returned scalar.
  The first 32 frames use fixed local storage. A deeper descent obtains
  256-frame pages via `calloc` and frees them while returning. Allocation
  failure terminates native execution. Core, the termination check and
  the interpreter's active-call limit are unchanged.
- **Closure.** On macOS the linked artifact's imported symbols are checked against the allowed
  libSystem runtime set. The macOS recipe permits the standard stream objects and
  console and exit calls (`___stdinp`, `___stdoutp`, `___stderrp`, `_fgetc`, `_ferror`,
  `_fflush`, `_fputs`, `_fwrite`, `_exit`), bulk memory operations
  (`_memcpy`, `_memmove`, `_memset`, `_bzero`), call-scoped allocation and release
  (`_calloc`, `_free`), stdin locking and the SDK's unlocked buffer refill
  (`_flockfile`, `_funlockfile`, `___srget`), and joined worker scheduling
  (`_dispatch_apply_f`). Any other import refuses the build.
- **Fixed-array subscripts.** For a literal index or a chain of immutable local copies of
  that literal, checked and release C use the subscript directly when it falls inside the
  fixed array, including one stored in a struct field. Checked C keeps the original fault, source span and evaluation order for an
  index outside the array, including every access to an empty array. Release C uses its
  defined modulo reduction or zero-length scratch path. A checked-index slot observed
  outside an element projection keeps its ordinary binding.
- **Erased checks stay defined.** In a release build a checked index is still reduced into
  range where it is bound (modulo the length; an empty sequence uses a live, aligned scratch
  element), so loads and stores through it are defined for every input, and an erased
  `Unreachable` returns a zero-initialized value. These branches are unreachable in a
  verified program; they exist so that the C has no undefined behaviour to exploit.
- **Entry.** The entry adapter calls `main`; a `()` result exits with status 0, a `u8`
  result with that byte.

Both build modes require compiler acceptance before code generation.

- **Checked build** (`kamotsu build`) retains runtime guards for `bounds`, `overflow`,
  `div_zero`, `shift` and `unreachable` sites as a defense against faults in trusted
  components. All reporting sites in a checked C unit share one C11 function that writes
  the record to standard error and exits. A guard may establish safety for several operations together. Execution preserves the fault's identity (the obligation id: originating
  item, site, class and ordinal) and source span on standard error, flushes the output
  already written, and exits with the status of its class: 101 `bounds`, 102 `overflow`,
  103 `div_zero`, 104 `shift`, 105 `unreachable`. (A `u8`-returning `main` can produce any
  status, so it is the record on standard error that identifies a fault.) The span is
  reported as the package-relative path and half-open byte offsets, `path:lo..hi`.
- **Release build** erases those runtime guards after proof replay.

Checked and release C share a file-scope constant object for equal fixed
integer lookup tables. A local qualifies when its single initializer is an
explicit array of integer literals occupying at least 32 bytes and at least
one use reads an element. Other permitted uses are bounds checks and length
queries. A write, loan, whole-array copy or return keeps the ordinary local
representation. Sharing requires equal element types and equal values in
the same order. Bounds checks retain their source sites.

Release C may inline a call to a pure function returning two to eight scalar
array elements when the caller reads a single element at a constant index.
The emitter traces arithmetic dependencies in a straight-line producer,
including small by-value scalar leaf calls. It selects projections that discard
at least eight operations and a quarter of the arithmetic used by the whole
result. Inlining is limited to four projected call sites and 32,768 estimated
Core statements per producer, including its scalar callees. Full-array callers
and public exports retain the ordinary calling convention.

For programs using only 0.1 Core constructs, release C can also inline a
record update called at one production site inside a loop body. The first
argument must borrow a whole local record mutably. The other runtime
arguments are one or more scalar values, and the result must be scalar.
The helper and its callees must have bodies, be free of effects and contain
no recursion or loops. The emitter limits expansion to 512 estimated Core
operations per call and twelve Core call sites, including calls from tests.
It counts sites before splitting guarded loops. The hint applies only to
the private C function. Checked builds and public entry points keep their
existing signatures.

For the SHA-256 compression transition in `makoto-sha2` revision `234a3df9`, the
release C emitter recognizes the executable bodies of both the block function and
its rotate helper, including the round constants, message schedule and feedforward.
The emitter normalizes a bounded set of equivalent expressions before comparing
the entire executable graph. These include bitwise choose and majority formulas
verified over all eight input triples, regrouped wrapping sums, permutations of
XORed rotations and equivalent combinations of disjoint shifted bits. These
rewrites preserve checked operations and require single-use intermediate values.
Checked emission and unrecognized implementations keep the original bodies.

On little-endian AArch64, Clang and GCC targets that guarantee SHA2 and NEON can
accelerate this transition with the SHA256H, SHA256H2, SHA256SU0 and SHA256SU1
instructions. Other targets execute the original scalar body.

Release C also recognizes the word-oriented encoder that supplies the same
compression function with 16 big-endian message words. The hardware path accepts
these words directly. For adjacent calls on whole arrays that update independent
states, the backend can interleave their rounds. Both calls may read the same message. Separate local arrays establish
independence at compile time. When both arguments could refer to external
storage, the generated code checks for overlap between the first state and
the second state or message and preserves source order on overlap.

A [prefix compression](../crates/kamotsu/tests/fixtures/sha256_prefix.mkt)
returns all eight working words before feed-forward. Its 64-word schedule
receives exactly the expanded words at indices 16 through `count - 1`. The
backend identifies the full executable graph, including the rotate helper
and constants. The hardware path requires disjoint inputs and a round count
from 16 through 64 divisible by four. Other counts or overlapping storage
use the original execution order without any speculative writes.

For a source loop marked `#[unroll]`, release C asks Clang to fully unroll the
remaining scalar loop. GCC 8 and later receive an unroll factor of 64. A backend
may retain the loop. Checked C and other C compilers use the ordinary loop.

Release C can infer the same loop hint for a function with one top-level
unsigned counter, a strict upper bound, and a final unit increment. A loop
with literal endpoints qualifies for up to 64 iterations and a small body
of at most 32 estimated Core operations. Its function keeps ordinary linkage
and inlining policy.

For a private helper with a by-value parameter supplying either bound, the
compiler inspects every direct call in the package. It can resolve a bound through
up to 32 immutable local copies of an integer literal. A mutable loan or multiple
definitions disqualify the copied local. It requests inlining and unrolling when
all bounds resolve to literals, with at most four call sites, 64
iterations per call and 128 across the sites. The estimate charges for
callee bodies and aggregate initializers, with a 192-operation limit per
iteration and 16,384 across the sites. The body may contain conditionals.
Nested loops, escaping or modified bounds, recursion and opaque calls
disqualify inference. The original function and loop are still emitted, with
the same verified behavior if the target compiler declines a hint.

Checked and release builds have identical source semantics.

Realistic validation of the bootstrap back end is: deterministic Core-to-C regeneration,
layout assertions, symbol checks, differential execution against the Core interpreter,
boundary-value tests, sanitizer runs in testing, and independent byte-for-byte rebuild. These
catch wrong code; they prove nothing, and the Ofuda says so: `trusted-native-rebuild`.

### 7.2 Path to verified code generation [future]

Lower Core to a small explicit control-flow IR and then to a limited AArch64 subset; prove
or validate each function's instructions against its IR, including memory layout, calling
convention, progress and faults; validate final instruction bytes, relocations, the entry
adapter and the actual link image, with the witness checked by Saniwa. This reaches
`verified_codegen = true` without first verifying a general-purpose C compiler or linker.

### 7.3 Build recipes [0.1]

A **recipe** is a versioned template, part of the toolchain, for one stage and target. It
fixes the tools invoked and how: compiler driver, linker, SDK or sysroot, deployment target,
headers, startup objects and runtime, each bound by identity and digest; the flags; the
environment (an allow-list, a fixed locale); source base names and path mapping; and the
volatile linker and signing inputs. Arguments are generated from typed fields and validated
paths, and tools are invoked directly — no shell, no response files, no plugins.

The verifier selects the recipe from its own toolchain. The Ofuda records the recipe's id and
digest and the tool identities so that a mismatch is detected; **a command line is never
taken from an Ofuda**. An unknown executable, flag, environment variable or input is a
refusal. A verifier whose tools do not match the recorded identities cannot complete the
native checks, and refuses at step 7 of §6.3.

The 0.1 recipe `cc-macos-arm64/1` selects Apple clang and its linker from the standard Xcode
location, with macOS 14.0 as deployment target; it binds, by digest, the compiler and linker,
the SDK (version, settings, the target's header dependencies and the system library link
stubs) and the tool libraries the native tools load; the linker's ad-hoc signature is part
of the artifact bytes. The recipe uses `-O3` and libSystem memory routines. The compiler
can select deterministic bulk operations, concurrent disjoint maps and CPU instruction
kernels from validated Core. A failed optimization guard preserves sequential behavior.
Compiler-inserted stack helpers are disabled (`E-STACK`).

On Linux the build host selects `cc-linux-arm64-musl/1` for `aarch64-unknown-linux-musl`
or `cc-linux-x86_64-musl/1` for `x86_64-unknown-linux-musl`. Clang compiles the generated
C and LLD links a static executable against musl. The recipe measures the compiler, linker,
their shared libraries, the C headers, musl startup objects, libc and compiler runtime archives.
Before the link it checks the generated object's external references against the runtime
allowlist. After the link it checks the ELF machine, load segments, entry point and absence
of a dynamic loader. The verifier replays the source evidence,
repeats the native build with its locally measured recipe, inspects the resulting ELF image
and compares its bytes with the released artifact. Linux executable releases use the S0
`trusted-native-rebuild` assurance level.

On Windows, `cc-windows-arm64/1` selects `aarch64-pc-windows-msvc`, and
`cc-windows-x86_64/1` selects `x86_64-pc-windows-msvc`. The recipe compiles the
generated C with Clang and links with LLD. It binds the compiler, linker, LLVM
installation DLLs, recipe headers, runtime, stack probes and Kernel32 import definitions.
The generated object's external references must belong to the runtime allowlist.
The PE32+ inspector checks the target machine, console entry point, section layout,
data directories and named Kernel32 imports. Windows supplies the loader and system DLLs.
Independent verification replays the source proofs and rebuilds the executable using
the verifier's own recipe. The certificate records `trusted-native-rebuild` at S0.

Release builds MUST be reproducible under the recipe: same sources, toolchain and target,
same artifact bytes.

## 8. Reference interpreter, tests and examples [0.1]

The interpreter executes Core directly and is the executable reference for chapter 03 §4.
The compiler establishes proof acceptance before user-facing `run` and `test` commands
give it a program. The interpreter also serves the toolchain's internal semantics and
back-end conformance tests.

- **State.** A frame holds initialized values and moved slots, and an immutable entry
  snapshot of the parameters for `old`. `Return`, `fault(site)` and normal completion
  propagate through every block, loop heads included. `&mut` arguments keep alias identity,
  or use copy-in/copy-out, which whole-root exclusion makes equivalent. A read-only
  loan of a whole array, slice or struct can share its storage across calls.
  Whole-local copies and by-value calls can also share array or struct storage.
  Writing to either copy gives it independent storage, preserving value semantics.
  A whole mutable loan transfers the slot to the callee and back. A checked
  call retains an entry snapshot when contracts, proof code or recursive
  termination checks may read it. A write to shared storage preserves any existing snapshots.
  A contract can read a scalar struct field, an array or slice length, or a single
  element directly from an executable value. These projections can follow nested
  fields of a local, its entry snapshot selected by `old`, or the return value.
  Each expression node consumes its usual step. A move transfers owned storage
  and preserves live snapshots. Executable `==` and `!=` on two copyable locals
  compare their values in place, which avoids cloning arrays or structs before
  checking their contents. Whole-value postconditions and checks on refined
  aggregate results share a conversion to the specification representation.
- **Faults.** It stops on every fault. A fault carries its identity — originating item,
  site, class and within-site ordinal, the id of the obligation it violates — unchanged
  through every caller; the source span is obtained from that identity. Arithmetic is exact:
  a product of two 64-bit values is computed in arbitrary precision (or 128-bit unsigned)
  before its fit is decided or its low bits are taken.
- **Contracts.** It additionally *checks* executable contracts — `requires`, `ensures`,
  invariants, `assert`, refinements, strict decrease of measures — and reports a failed
  contract with its obligation id, as a contract violation distinct from a fault. Evaluating
  a specification expression yields `true`, `false`, or `uncheckable(reason)`, and reports a
  well-definedness violation separately. An `uncheckable` value propagates through every
  operation that needs it; a branch is never selected by treating a skipped quantifier as
  true. A quantifier whose binders all carry a range (ch. 03 §2) is executable by
  enumeration, its endpoints evaluated once in the scope of the preceding binders; a
  quantifier with a typed binder is `uncheckable`, even when its body states an equivalent
  range guard. Enumeration and recursive spec evaluation have explicit resource limits,
  whose exhaustion is `uncheckable`, never a verdict.
- **Checking does not change execution.** A contract violation is recorded and execution
  continues, so a run's outcome and output are the same with checking on or off. `assume`
  statements and an axiom's conclusions are not evaluated: they are assumptions, not checks.
  A ghost branch whose condition is `uncheckable` is not entered, and is counted. A
  refinement coercion that fails *inside* a clause or assertion is reported as a
  well-definedness violation of the enclosing check, not under an obligation id of its own.
- **Limits.** Execution steps, call depth, output size, evaluation steps per check and
  specification recursion depth are bounded by published defaults (10,000,000 steps, depth
  2,000, 64 MiB of output, 2,000,000 evaluation steps per check, specification depth 1,000);
  exhausting one is a *resource limit* outcome, distinct from a fault and from a verdict.
  By default, the interpreter reuses the active frame for eligible direct
  child calls in a borrowed tree fold. Suspended calls use heap storage
  and still consume the step budget. Passing explicit limits through
  `Interpreter::with_limits`, including `Limits::default()`, counts each
  logical child call toward the supplied depth bound.
- `#[test] fn name() { … }` marks a parameterless exec function as a test.
- Each spec `example` is run: each reference argument is initialized in separate harness
  storage from the supplied value, the function is executed, and its actual outcome —
  result and all final `&mut` referents — is checked against the contract.
  The report labels each contract observation `admits` or `forbids`, including examples
  written with `==` or `!=`. The interpreter reports when the actual outcome differs
  from an admitted one, showing the first difference on a normal return. A different
  outcome that satisfies the contract still passes. For exact observations, use an
  assertion in a `#[test]` (ch. 02 §10.2).
- `kamotsu test --coverage` records executable statement start lines reached by the
  interpreter in the root package and writes LCOV to `target/coverage/lcov.info`.
  `--coverage-report FILE` chooses the output path. Both forms include uncalled
  executable lines as misses and report the union of test and example execution.
- `kamotsu test --native` runs tests and examples through the back end as well and compares
  with the interpreter: on normal return, the output bytes, the result and all final `&mut`
  referents; on a fault, the output prefix and the originating fault identity (final
  referents are not compared after a fault). It also evaluates checkable postconditions on
  the native observations — by requiring them to equal the interpreter's, on which the
  contract checks ran. The checked suite contains a generated function for each test and
  executable example. Each invocation selects one function and runs it in a fresh process.
  Closed example arguments use their evaluated values, including calls to specification
  functions. A case that could not be run natively never counts as agreeing.

Tests are for regression and for testing the trusted components themselves. They discharge
no obligation and are not evidence in an Ofuda.

## 9. Harae and Misogi

- **Misogi** formats to one canonical style with no options. It is idempotent and preserves
  the parse tree, the meaning of every token and the attachment of doc comments; it changes
  nothing but whitespace, comment placement and trailing commas. It checks this itself —
  the output must re-lex to the same tokens, re-parse to the same tree and carry the same
  comments — and otherwise refuses and changes nothing; it also refuses a file with parse
  errors. The style: width 100, indentation 4; one contract clause per line under the
  signature, with the body's `{` on its own line after clauses; a group stays on one line
  when it fits; vertical lists take trailing commas; at most one blank line is kept where
  the source had one; a comment that shared a line with the preceding token stays at the end
  of that line, and every other comment gets its own.
- **Harae** reports: a contradictory `requires`, only when a proof of the contradiction is
  found (in 0.1 a syntactic one: a `false` clause, `p && !p`, or `p` together with `!p`);
  public functions without `ensures`; `assume` and `axiom` uses; unused variables and
  parameters; `uses` wider than needed; missing examples.
  With `kamotsu lint --deny-division`, Harae also reports `H0007` for
  integer division and remainder in executable Core, including helper and
  dependency bodies. This source check covers all widths and constant
  divisors before optimization. Specification and ghost expressions are
  excluded. Like other lint findings, a violation gives exit status 1.
  Use this option for packages that forbid these operations. Passing it
  leaves timing behavior, including branches, memory access, intrinsics and
  instructions introduced during compilation, unverified.

## 10. Diagnostics

Every diagnostic carries a stable code, a primary span and a message, and diagnostics are
emitted in a deterministic order (by file, then position, then code). Machine spans are a
package-relative file path with `/` separators and zero-based half-open UTF-8 byte offsets;
displayed positions are one-based line and Unicode-scalar column. Stable codes exist for
parse errors, unsupported-in-0.1 features (naming the feature), static check failures, open
obligations, policy refusals and infrastructure `inconclusive` results, which are never
presented as a verdict on the program.

A code's letter and range name the component that issues it:

| Codes | Component |
| --- | --- |
| `E0001`–`E0299` | lexer, parser, formatter; one code per unsupported-in-0.1 feature |
| `E0300`–`E0899` | front end: loading, resolution, typing, modes, constants, Shimenawa, totality, capabilities |
| `E0900`–`E0999` | ill-formed Core — an internal compiler error, never a user diagnostic |
| `U…` | Ukehi: emission and proof-script files |
| `W…` | Saniwa: toolchain, base, production, replay, evidence decoding |
| `O…` | manifest, policy, lock, source inventory, Ofuda, comparison, evidence bundle, policy refusals |
| `K…` | Kamotsu: pipeline, release, verification steps, tests |
| `H…` | Harae |

An open obligation is reported with its id, class and span, the claim in *source* terms, the
facts in scope, its reason (`no_evidence`, `rejected`, `inconclusive`) and the unsolved
residue of the last attempt. `refuted` is reported only with a confirmed counterexample
(ch. 04 §8 rule 4). All tool output has a machine-readable form (`--message-format json`)
with a published schema, because the primary consumer of diagnostics is expected to be an AI
agent. In 0.1 the schema is `makoto.kamotsu.message.v0`: one canonical JSON object per line,
each with `schema` and a `kind` — `status`, `diagnostic`, `text`, `check`, `obligation`,
`test`, `example`, `release`, `verify`, `explain`, `audit`, `run` — and that kind's fields.
A `test` or `example` record names the item, the mode (`interpreter` or `native`) and whether
it passed, for both modes alike. The schema, like the proof-report and AI-request shapes
(`makoto.proof_report.v0`, `makoto.ai_request.v0`), is provisional.

## 11. Toolchain changes for the services profile [0.2]

This section amends §1 to §10 for 0.2 (ch. 09). Where it is silent, the 0.1 text applies.

### 11.1 Manifest

- `toolchain.makoto = "0.2.0"`. `proof_profile` accepts `makoto-linear/4`, the opt-in
  [closed-test profile](A3-native-linear.md#6-closed-test-assertions) `makoto-linear/5` and `saniwa/0.2`.
  `kamotsu new` writes `makoto-linear/4`. Requesting a 0.1 profile from a 0.2 toolchain is
  refused (`O0920`). A 0.1 Ofuda is rebuilt with the 0.1 toolchain (D-193).
- `[capabilities]` accepts `io alloc fs net time rand env thread`, each `true` or `false`.
  `ffi` and `hw` stay refused with `capability `X` is not supported in 0.2`.
- New optional table:

  ```toml
  [runtime]                   # binary packages with `thread` or a host effect only
  workers = 0                 # `thread` only: worker threads; 0 = online CPUs at start-up
  task_stack_kib = 256        # `thread` only: reservation per task, 64..=8192, plus a guard page
  max_handles = 65536         # open host handles, 128..=16777216; exhaustion returns -EMFILE
  ```

  `[runtime]` is part of the build: it is in the plan and the Ofuda (§11.5), and changing
  it changes the artifact. It is an error in a library, in a package with neither `thread`
  nor a host effect, and `workers` or `task_stack_kib` without `thread`. The 0.1 table of
  128 handles becomes this bound. Handles are `(generation << 24) | slot`, never repeat
  within a process, and are checked on every call (ch. 04 §9.12).

### 11.2 Policy

- `[capabilities] allow` accepts the eight effect names. The strict built-in policy keeps
  `allow = ["io"]`. A service therefore verifies only under a verifier policy that allows
  the effects it uses. This is deliberate: capability growth is the verifier's decision.
- New key `[policy] allow_partial = false` (strict default). When it is `false`, any
  reachable partial function refuses the evaluation. Composition: `false` wins (mandatory
  Booleans are or-ed as "deny").
- **Example minima for generic functions.** The minima of §5 (one proved positive and one
  proved negative example per public exec function) are met for a generic function by
  examples at any of its instances. An impl's methods meet them per impl. `std` meets the
  minima for every public function, so a consumer is never refused (`O0913`, `O0914`)
  because of `std`.
- `[verification] concurrency_safety = "required"` in 0.2 means: every spawned task's
  functions satisfy G-Core under every interleaving the runtime permits; data-race
  freedom follows from the type rules (D-187); mutex deadlock freedom follows by
  construction (D-188). Deadlock freedom of channels, joins and parking, and liveness, are
  not claimed and are not satisfiable requirements in 0.2. A policy key demanding them
  does not exist.

### 11.3 Commands

| Command | Meaning |
| --- | --- |
| `kamotsu run/test … --sched-seed S` | the interpreter's task scheduler seed (D-197); default 0 |
| `kamotsu run/test … --alloc-fail-at N` / `--alloc-fail-seed S` | make allocation `N` fail (counting from 1), or fail allocations pseudo-randomly from seed `S`. The two options exclude each other |
| `kamotsu run/test … --world FILE` | JSON world for `time`, `rand` and `env` in the interpreter and in native test comparisons: `{"env": {...}, "args": [...], "steady_ms": [...], "unix_ms": [...], "random_hex": "..."}`. Exhausted sequences make the run `inconclusive` |
| `kamotsu test --native --sanitize` | also build the checked native tests with AddressSanitizer and ThreadSanitizer as separate builds (development only; never a release) |
| `makotoc emit-rust PACKAGE` | emit a Rust binding crate for the `emit-c --library` interface (§11.9) |

Each interpreter test starts from the specified world. Clocks contain nonnegative
millisecond values through `i64::MAX` and `random_hex` uses lowercase byte pairs.
An exhausted world or Core conformance error returns status 3 and stops comparison.
With `kamotsu test --native --world FILE`, each checked native case starts
with the same data and fresh cursors as its interpreter run. Wall clock
milliseconds and seconds share one sequence. Both `os_steady_ms()` and
`os_steady_ns()` consume one entry from `steady_ms`. The latter multiplies
the entry by 1,000,000 and returns −34 if the result exceeds `i64::MAX`.
An invalid random-byte request
leaves the cursor unchanged. A native over-read fails the comparison.
The native scheduler still controls task order. For a supplied world,
the scheduler clock starts at zero and advances to the latest steady
reading or expired deadline. Successful relative sleeps advance time
from their start. A repeated deadline expires immediately. A permit or
cancellation does not advance the clock. An unbounded park stays unbounded. The test inputs have no effect on proofs, normal
native runs or release artifacts.

The JSON records for `run`, tests and executed examples include `allocations` and
`tasks_spawned`.

Sanitizer qualification currently requires Xcode on Apple ARM64. The compiler runs
the checked native suite and two separately instrumented builds. A skipped case,
an empty suite or an unexpected runtime diagnostic fails qualification. A
`test-native` approval omits the sanitizer libraries, so `--sanitize` cannot be
combined with `--expect-plan`. Sanitizer results cover the executions tested.

`makotoc emit-c --library` refuses to export a generic or partial function, a function with
an effect other than `io` and `alloc`, or a function with a heap-typed parameter (`C0722`,
§11.9).

### 11.4 Kamotsu pipeline

The pipeline of §1 is unchanged in shape. After resolution, the front end monomorphises,
converts closures and function values, elaborates drops and lowers to Core (D-165). The
`std` library is source carried by the toolchain. Kamotsu selects one set of
modules across the 0.2 source graph. Qualified `std::` paths select modules,
including their specification companions and transitive standard-library uses.
Comments and literals do not select modules. The selected source is linked once
as a dependency named `std` and verified with the program (D-166). Unused modules
add no proof obligations or host capabilities. A `std` function is charged to a
package's capabilities only when a function outside `std` in that package's closure
reaches it by calls, so a module that only a sibling dependency imports charges
nothing (D-207). The digest of the complete carried
library and the digest of `std::intrinsics` are part of the toolchain identity (§11.5). Komainu
reports the eight effects for the granted, used and reachable sets.

### 11.5 Ofuda additions

A certificate produced by a 0.2 toolchain has these additional normative fields. A 0.1
reader refuses them as unknown fields, which is the intended outcome.

```jsonc
{
  "toolchain": { …, "makoto": "0.2.0", "ukehi_rules": 2, "saniwa_profile": "saniwa/0.2",
                 "std": "sha256:…", "intrinsic_contracts": "sha256:…" },
  "capabilities": { "granted": ["alloc", "net", "thread", "time"], "used": […], "reachable": […] },
  "intrinsics": [ { "name": "os_recv", "contract": "sha256:…" },
                  { "name": "vec_try_reserve<u8>", "contract": "sha256:…" } ],
  "partial": ["main::main", "main::serve_connection"],
  "runtime": { "workers": 0, "task_stack_kib": 256,
               "components": [ { "id": "host-runtime/2", "digest": "sha256:…" },
                               { "id": "scheduler/1", "digest": "sha256:…" },
                               { "id": "context-switch-arm64/1", "digest": "sha256:…" },
                               { "id": "openssl", "digest": "sha256:…" },
                               { "id": "allocator", "digest": "sha256:…" } ] }
}
```

- `intrinsics` lists every intrinsic record reachable from the entry point (for a library,
  from its public functions), in name order. `contract` is the digest of kind
  `intrinsic_contract` over the canonical Core of the record's clauses.
- `partial` lists every reachable partial function, in production order.
- `runtime` is present for a binary package with a host effect or `thread`, and absent
  otherwise. `components` lists the measured runtime inputs of the recipe that the
  artifact links, in id order. A verifier recomputes them from its own recipe and compares.
- Vocabulary additions: obligation classes `variant`, `disjoint`, `impl_contract`;
  capability names; the environment list is unchanged. `E-STACK` covers task stacks, and
  `E-OS` covers an OS that ends the process for memory pressure.
- **Wording.** A 0.2 artifact is reported as checked against its specification at stage
  S0, with the trusted base named. That base includes the monomorphiser, closure
  conversion, drop elaboration, the intrinsic contracts and the runtime components listed
  in the certificate (D-164). A partial entry point is reported as "partially correct:
  termination not proved".

### 11.6 Back end and runtime

**Current release support.** On Apple ARM64 the verifier selects
`cc-macos-arm64/2` for a 0.2 program requiring the embedded host or task runtime.
The recipe binds the underlying tool measurements, runtime units, headers, compile
and link arguments and the additional permitted imports from libSystem. A program
without those runtime requirements continues to use the original recipe. A program
that links a TLS or OpenSSL-backed cryptographic operation needs a static provider
that the compiler names, on every host (*Unix static provider* and *Windows static
provider* below). The Unix list names none yet, so on Apple and Linux hosts such a
release is refused. A release that needs BLS signing is refused there in any case.

Restricted C11 (§7.1) gains: unions (in enum layouts only), `_Atomic` integer types with
`memory_order_seq_cst` (in `Atomic` and `Shared` reference counts only), `unsigned
__int128` and `__int128` with `__builtin_{add,sub,mul}_overflow` on recipes whose compiler
identity provides them, and `restrict` on exclusive reference parameters (justified by the
loan rules). Layout, all trusted (ch. 00 §4):

| Core | C |
| --- | --- |
| `u128`, `i128` | `unsigned __int128`, `__int128`; refused on recipes without them (`C0720`) |
| enum with payloads | `struct { uint32_t tag; union { struct {…} v0; … } u; }`; payload-free enums keep the 0.1 layout; `Option<Box<T>>` and `Option<Shared<T>>` use a null pointer for `None` |
| `Box<T>` | `T *` |
| `Vec<T>` | `struct { T *ptr; uint64_t len; uint64_t cap; }` |
| `Shared<T>` | pointer to `struct { _Atomic uint64_t rc; T value; }` |
| `Mutex<T>` | `struct { makoto_lock lock; T value; }`, inline |
| `Atomic<T>` | `_Atomic` of `T`'s integer carrier |
| `Task<T>` | runtime handle `uint64_t` |
| function-type enum | the enum layout; dispatch is a `switch` |
| `BigInt`, `BigUint` | `struct { int64_t small; struct mk_big_value *p; }`; see *Arbitrary-precision integers* |

- **Drop glue.** One `static` drop function per affine type with heap storage, called at
  each Core `Drop` and inside intrinsics that discard values. It releases recursively.
  Shared reference counts are decremented with `seq_cst`, and the payload is released at
  zero.
- **Arbitrary-precision integers.** [`bigint.h`](../crates/makoto-cgen/src/bigint.h) is
  part of the emitted unit, and only of a unit that uses `BigInt` or `BigUint`. A value that
  fits in `int64_t` is stored inline with a null `p` and never allocates. Any other value has
  its sign in `small` and an immutable, counted magnitude of little-endian 64-bit limbs in
  `p`. The representation is canonical, so equality and zero tests need no normalization.
  - *Ownership.* Core has no `Drop` for these Copy scalars. The emitter keeps one count for
    each C slot that stores one: a store retains the new value and releases the old one, a
    by-value argument is borrowed, a result belongs to the caller, and the single exit of a
    function releases its locals. Values inside affine containers are released by the
    container's drop glue. A magnitude is therefore freed when the last slot that holds it is
    overwritten or leaves its function. A loop keeps only its live values.
  - *Threads.* Counts are `_Atomic` when the program has the `thread` effect, or in a
    library. Otherwise they are plain. A big constant is a static object with count zero,
    which nothing writes.
  - *Algorithms.* Schoolbook multiplication, then Karatsuba from 24 limbs. Knuth's algorithm
    D with a precomputed reciprocal, then Burnikel–Ziegler recursion from 32 limbs. Decimal
    output is quadratic in the number of digits.
  - *Failure.* When an allocation fails or a size exceeds the address space, the process
    writes `arbitrary-precision integer allocation failed` to standard error and exits with
    a failure status. This is resource exhaustion, like a stack overflow, and not a fault of
    ch. 03. Division by zero and a negative `BigUint` are checked faults (103 and 102).
  - The runtime is trusted with the back end. It uses `malloc`, `free` and the `memcpy`
    family from the C library and no arbitrary-precision library.
- **Checks.** Checked builds keep `VariantCheck` (status 106) and `RangeCheck` (status
  101) guards. Release builds erase them after proof replay, like bounds checks.
- **Instances.** Every monomorphised function is an ordinary `static` C function with an
  index-based internal name. Generic code costs nothing at run time beyond its instances.
- **Register clearing (D-212).** A function with Core `clear_registers` is emitted as
  `static __attribute__((noinline, disable_tail_calls, zero_call_used_regs("all")))`, in
  checked and release builds: never inlined, and with no tail calls, since a tail call
  clears before the callee runs and the callee then returns to the caller uncleared. The
  unit carries a guard prelude that stops the C compiler with `#error` unless it is clang,
  has both attributes and targets x86-64 or AArch64 (clang accepts the attribute for
  32-bit ARM and clears nothing, so the target test is needed). The
  recipe's translation-unit screen accepts exactly that declaration prefix and that guard in
  its prelude slot. With clang 21 (Apple) a return clears, on AArch64, `x1`–`x17` (and
  `x18` on Linux) and `v0`–`v7`, `v16`–`v31` in full; on x86-64 System V, `rcx`, `rdx`,
  `rsi`, `rdi`, `r8`–`r11`, `xmm0`–`xmm15` and the x87 stack; on x86-64 Windows, `rcx`,
  `rdx`, `r8`–`r11`, `xmm0`–`xmm5` and the x87 stack. The registers holding the result,
  the callee-saved registers (restored to the caller's values), the upper halves of
  AArch64 `v8`–`v15` and of x86-64 `ymm`/`zmm` registers, and memory are not cleared. The
  stack is the program's concern (for example a scrub, as in `libraries/p256`).
- **Spawn and WithLock.** `Spawn` boxes the moved arguments in one allocation and calls
  `makoto_rt_spawn(entry, block)`. `WithLock` is `lock; call; unlock`. A lock body cannot
  block (D-188), so the runtime lock is a short spin followed by an OS wait
  (`os_unfair_lock` on macOS, a futex on Linux).
- **Runtime.** The host runtime is toolchain source measured by the recipe:
  `host_io.c` (0.1), `host_net.c` (sockets, TLS client with mTLS and ALPN, handle table
  with generation tags), `rt_sched.c` (worker threads, per-worker run queues, timer heaps,
  kqueue or epoll reactor, park and unpark, cancellation, task stacks reserved with
  `mmap` and a guard page) and `rt_switch_{arm64,x86_64}.S` (the context switch, about
  60 instructions each). OpenSSL and blst are linked statically as in 0.1. Tasks do not
  migrate between workers in 0.2. A listener accepts on each worker with
  `SO_REUSEPORT` where available.
- **What holds a worker.** Network waits, sleeps, joins and `os_signal_wait` (D-215)
  suspend only the calling task, on its worker's reactor or timer heap. File system
  calls and name resolution run on a separate blocking pool, so they also suspend only
  the task. The console intrinsics are the exception: `read_byte` waits in the C library
  (`fgetc`), and `print_*`, `println` and `eprint_bytes` write through it, so a task
  blocked on standard input, or on a pipe that is not being read, holds its worker
  thread. Because tasks do not migrate and each worker accepts its own share of
  connections, that worker's other tasks and connections wait until the call returns
  (seen in the operator gateway port: with 4 workers, every fourth connection timed out
  while a task waited on standard input). Services take their stop request from a
  control socket or `os_signal_wait`, not from standard input. Computation also runs on
  the worker, the crypto operations included: an `os_argon2id` call with a large memory
  cost, or a TLS handshake, delays the worker's other tasks for its duration. Proposal for the owner,
  not made: run `read_byte` through the blocking pool in programs with `thread`.
- **Stop signals (D-215).** The first `os_signal_wait` installs one handler for SIGINT,
  SIGQUIT and SIGTERM (`SA_RESTART`). It only writes the signal number to a
  non-blocking, close-on-exec pipe. Each wait reads the next byte through its own
  duplicate of the read end, so waiters on one worker do not replace each other's
  reactor registration.
- **Recipes.** `cc-macos-arm64/2` (kqueue), `cc-linux-x86_64-musl/2` and
  `cc-linux-arm64-musl/2` (epoll, static, mimalloc pinned by digest, D-185). The Unix runtime import
  allowlists gain the socket, polling, `mmap`/`mprotect`, futex or `os_unfair_lock`, and
  `pthread` symbols the runtime uses, and the file, path and signal calls of D-206, D-214
  and D-215 (`openat`, `fstatat`, `getegid`, `strchr`, `strrchr`, `pipe`, `pthread_once`,
  `pthread_sigmask`, `sigaction`). Nothing else is allowed. The `/3` recipes add a static
  OpenSSL (*Unix static provider* below).
- **Windows services.** `cc-windows-arm64/2` and `cc-windows-x86_64/2` bind the
  corresponding console recipe, the services compile and link flags, the embedded
  headers, and the sources and import declarations of `windows-host-runtime/1`.
  The PE inspector checks each named import against its DLL. The generated
  object's additional references are limited to the host ABI. The runtime uses
  non-migrating Windows threads and Winsock. The [Windows limits](../docs/windows-services.md)
  apply. Verification requires a matching native rebuild at S0.
- **Windows static provider.** The matching `cc-windows-arm64/3` and
  `cc-windows-x86_64/3` recipes require an explicit `MAKOTO_WINDOWS_CRYPTO`
  directory. The host operations in the regenerated program select the recipe.
  The plan binds the provider inventory and individual link inputs, including
  the static CRT, bridge objects, OpenSSL and blst. The Ofuda carries both
  `windows-host-runtime/1` and `windows-static-crypto/1`. Regenerate the
  inventory from local inputs during verification. Refuse an absent provider
  (`C0721`), a mismatched inventory or a change after measurement. The
  [provider recipe](../docs/windows-services.md#static-tls-and-cryptography)
  permits additional named imports and the static CRT load configuration
  only for this profile. The assurance stage remains S0.
- **Unix static provider.** `cc-macos-arm64/3`, `cc-linux-x86_64-musl/3` and
  `cc-linux-arm64-musl/3` are the `/2` recipes with a static OpenSSL. The compiled
  program selects them: one that links no TLS or cryptographic operation keeps `/2`, its
  recipe digest and its bytes. The runtime's own C units are compiled against the
  provider's headers. BLS signing is not in the provider and stays refused (`K0102`).
  - *The directory.* `MAKOTO_UNIX_CRYPTO` names it. It holds exactly
    `include/openssl/*.h`, `lib/libcrypto.a`, `lib/libssl.a` and `provider.lock`, without
    links or other files. The lock is canonical JSON: the target, the version and SHA-256
    of the pinned OpenSSL source, the configure options, and the digest of each file. The
    compiler regenerates it from its own pins and the directory and requires equal bytes.
  - *What a release accepts.* Only a provider whose lock digest the compiler names for
    the target in its embedded list `unix-providers-qualified.txt`. An environment, a
    manifest or a policy cannot add one. The list is empty until a provider has been built
    from the pinned source, and then no release with TLS is possible.
  - *What this proves.* The linked bytes equal the bytes recorded in the list. It does
    **not** prove that those bytes came from the pinned source: anyone can write a correct
    lock over any archive. That rests on who made the entry and on anyone who repeats the
    build and gets the same lock. The provider is part of the trusted base, as the
    compiler, the linker and the runtime are.
  - *What is bound.* The lock and archive digests enter the recipe digest. The approval
    digest binds the headers and archives, and the Ofuda lists `unix-static-crypto/1` with
    the digest of the lock. Verification measures the verifier's own provider and never
    one the certificate names.
  - *What is linked.* The exact set of archives, staged as verified copies. On macOS the
    additional imports are the closed list `macos-provider-imports.txt`, whose digest is
    in the recipe. On Linux the program is static and its link inputs are the closed set.
  - *Refusals.* No provider, or one for another target: `C0721`. A lock, file or archive
    that differs, or a provider the compiler does not name: `C0712`. An import outside the
    lists: `C0713`. A plan approved with another provider: `K0007`. Another component in
    the certificate: `O0701`.
  - *Checked builds.* macOS keeps the installed OpenSSL. Linux has no fixed location for
    one, so it uses the provider, which need not be on the list.

  The [provider guide](../docs/unix-services.md) has the build. The assurance stage
  remains S0.
- **Performance rules.** No garbage collector and no reference counting except
  `Shared`. Monomorphised containers. Proved checks erased in release. `restrict` from
  loans. Bulk byte operations and recognised kernels (§7.3) apply to `Vec` and slice
  places alike. A request handler in makoto-actix-web parses in place over an owned buffer
  using index spans, so no copy is made for references the language cannot store.

### 11.7 Diagnostic code ranges

| Codes | Meaning |
| --- | --- |
| `E0230`–`E0249` | syntax: constructs outside the 0.2 profile, one code per feature (`not supported in 0.2: …`). The 0.1 codes `E0201`–`E0229` stay reserved with their 0.1 meaning and are still issued by a 0.2 front end for features ch. 09 §1 keeps excluded |
| `E0410`–`E0449` | generics, traits, impls, coherence, instantiation (`E0419`: polymorphic recursion or depth > 64) |
| `E0520`–`E0559` | patterns, payload enums, tuples, methods, closures, `?`, function-type coercion |
| `E0660`–`E0679` | path-disjoint loans, in-place bindings, linear values (`E0665`), drops, closure captures |
| `E0702`–`E0715` | lock body effects (`E0702`), spawn of a borrowing closure (`E0703`), intrinsic effects |
| `E0737`–`E0745` | `loop`/`break`/`continue`, partial calls (`E0738`), cycles through function values |
| `E0820`–`E0849` | 0.2 exclusions found by the front end (`not supported in 0.2: …`) |
| `E0920`–`E0939` | ill-formed 0.2 Core: internal compiler errors (ch. 03 §6.3) |
| `U0007` | Ukehi: an intrinsic record without a contract (replaces, under rules version 2, the whole-program `U0006`) |
| `U0008` | Ukehi: a host intrinsic contract outside the permitted shapes H1–H6 (ch. 04 §9.12) |
| `U0009` | Ukehi rejects an unsupported, invalid or unverified finite contract case (ch. 04 §9.14) |
| `W0921` | Kamotsu: one generic item has more than 32 instances in a program (a warning about proof time only) |
| `C0720`–`C0729` | back end: 128-bit integers unsupported by the recipe, host effects on a target without a host runtime, refused exports |
| `O0920`–`O0939` | manifest, policy and Ofuda fields of 0.2 |

### 11.8 Interpreter

§8 extends as follows. Values gain unbounded-width integers (128-bit at least), payload
enums, `Vec` with capacity, `Box`, `Shared`, mutex and atomic cells, tasks and function-type
enums. The interpreter executes `Drop` and checks linearity at `Return` as a conformance
check. It runs tasks on one OS thread, switching only at blocking intrinsics, `task_yield`,
`task_park`, `task_join` and `WithLock` boundaries, in an order fixed by `--sched-seed`. It
implements the allocation oracle (success unless injected), the world file, and every
heap and synchronisation intrinsic. It refuses `fs` and `net` (D-197), and it reports a
deadlock (no runnable task while the entry task is blocked) as `inconclusive`, never as a
fault.

For `vec_try_reserve(v, n)` the interpreter uses the 64-bit process
layout of the element type, including padding. Let `limit` be 2^62
bytes divided by the element size, rounded down. An existing capacity
that covers `len + n` needs no allocation. Overflow of the sum or a
growth request above `limit` returns `false` without consulting the
allocation oracle. Otherwise growth consumes one answer. On success
the new capacity is twice the old capacity if that covers the request
and stays within `limit`, or exactly `len + n` otherwise. Failure
leaves the vector and its capacity unchanged. A native allocator may
refuse a request within the limit.

### 11.9 C and Rust export

`makotoc emit-c --library`, `--header` and `--library-json` (§3.1) are the sanctioned
incremental route for calling proved kernels from existing native programs (D-192, D-201).

- **Compatibility.** The 0.1 interface is kept. Public symbols stay
  `makoto_<package component>_<module length><module>_<function>`, aggregate types stay
  in the per-package `makoto_<package component>_` namespace, and parameter conventions are
  unchanged: value, pointer for `&mut`, const pointer for `&`, slices through a
  `{ data, len }` descriptor. For a package whose exported signatures use only 0.1 types and
  whose functions have effects ⊆ {`io`}, the 0.2 header is byte-identical to the 0.1
  header, and the emitted functions have the same ABI. Kernels exported today keep
  working unchanged (fixture X-1, ch. 09 §7).
- **Methods.** For a public method, `<function>` is `<type>_<method>`. Each part of the type's
  path is written with its length first, as in `makoto_6amount_6amount_6amount11AmountError_code`
  for `AmountError::code`. No function name begins with a digit, so the names stay distinct.
- **What 0.2 exports.** Public, monomorphic, total functions whose effects are ⊆ {`io`,
  `alloc`}. A generic kernel is exported through a monomorphic public wrapper. Parameters
  may be 0.1 types, `u128`/`i128`, tuples, and payload enums and structs of these, all by
  value or by loan, and slices. Results may additionally own heap values (`Vec`, `String`,
  `Box`, and enums and structs containing them). Heap-typed parameters are refused,
  because a foreign caller cannot build a Makoto heap value with the right allocator and
  invariants. This includes a slice whose elements own heap storage, such as
  `&[Vec<u8>]`. Inputs arrive as slices of plain values.
- **New layouts in the header.** The layouts of §11.6, named in the same namespace:
  `makoto_<pkg>_vec_<T>`, `makoto_<pkg>_box_<T>`, `makoto_<pkg>_e<k>` for payload enums
  (tag and union), and `unsigned __int128` / `__int128`, which match Rust's `u128` and
  `i128` on the three host targets from rustc 1.77.
- **Arbitrary-precision integers.** `BigInt` and `BigUint` may appear in any exported
  parameter or result, also inside arrays, tuples and Copy records. The header declares
  their carrier as `makoto_<pkg>_big` with four functions: `makoto_<pkg>_big_import(limbs,
  n, negative)` builds a value from little-endian 64-bit limbs, `makoto_<pkg>_big_export(x,
  limbs, room)` stores the low limbs of the magnitude and returns their full number,
  `makoto_<pkg>_big_share(x)` makes another owned copy and `makoto_<pkg>_big_discard(x)`
  ends one. The carrier owns one count. A function borrows its by-value arguments, updates
  an exclusive argument in place, and returns results that belong to the caller. Counts are
  atomic, so any thread can use or release a value. An object with all bytes zero is 0. A
  `BigUint` argument must not be negative, which is part of the callee's precondition.
- **Releasing results.** For each heap-owning type in an exported result, the header
  declares `void makoto_<pkg>_drop_<T>(makoto_<pkg>_<T> *)`. These names cannot collide
  with function symbols, which have a digit after the package component, or with type
  names, none of which begins with `drop_`. In library mode, the heap intrinsics call the
  embedding process's C `malloc`, `realloc` and `free`, through `static` functions in the
  emitted unit. The drop functions are the only correct way to release a result.
- **Not exported in 0.2.** `fs`, `net`, `time`, `rand`, `env` and `thread` need the Makoto host
  runtime (handle table, scheduler), which the embedding process does not run. Partial
  functions carry no termination claim. These stay with the certified ABI of 0.3.

`makotoc emit-rust PACKAGE` emits a crate with `extern "C"` declarations, `#[repr(C)]` mirrors
of the header's types, and safe wrappers. The wrappers take `&[T]` and `&mut [T]`, so the
Rust borrow checker establishes the separation the C interface requires. They convert
result enums to Rust enums and own returned heap values through the drop functions. The
crate's documentation states the claim: G-Core for each kernel under its `requires`, which
the Rust caller must establish and nothing checks, at stage S0 with the C toolchain
trusted. It is **not** a certified ABI (0.3). Hand-written bindings against the header, as
used today, remain valid.

### 11.10 Proof economy for instances and `std`

Generic code multiplies obligations: every instance is verified (D-166), `std` is verified
with every program, and trait laws and heap views add goals. None of the following changes
what is proved. Every goal of every instance is regenerated by Ukehi and its evidence
replayed in every build. These are producer and cache rules, and are not trusted (D-202).

- **Goal-local witness keys.** The native witness store key becomes
  `makoto.witness-key.v2`: the toolchain, the profile and portfolio, and the digest of the
  goal's canonical statement together with the canonical definitions it references
  transitively (spec functions, datatypes, lemma statements). The program base digest and
  the obligation identity leave the key (they are in `v1`). The same goal in two programs,
  in two instances, or before and after an unrelated edit therefore shares one witness. A
  stale or colliding entry costs a search, never a verdict, because replay against the
  regenerated goal decides every hit. The native search MUST be a function of the key's
  inputs, so a stored witness is byte-identical to a fresh one. A test compares cold and
  warm release evidence for the acceptance packages.
- **Seeded store.** The toolchain carries witnesses for the `std` instances its own test
  package uses (`u8` to `u128`, `i64`, `usize`, `String`, `Vec<u8>`). It installs them into
  the witness store on first use. They are data and are replayed like any witness.
- **Sibling replay.** For an instance goal with no stored witness, the producer first tries
  the witnesses of the same generic item, site and class at other instances, then searches.
- **Scripts per generic item.** A `saniwa` proof script whose key names the generic item
  with `<*>` in place of the type arguments (`sorted::insertion_sort<*>#s4.overflow.1`)
  applies to every instance. Each application is checked separately.
- **Reporting.** `kamotsu proof-coverage` groups instance obligations by generic item, with
  instance count, searches, replays and time. `W0921` warns when one item has more than 32
  instances in a program.
- **Budget gate.** Ch. 09 §7 records cold and warm proof times for the acceptance packages.
  After an edit to one function, a warm check searches only the goals whose closure
  changed.
