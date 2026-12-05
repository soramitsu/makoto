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
| `kamotsu generate` | reproduce the editable root’s declared source files and replace changed outputs | yes |
| `kamotsu generate --check` | rerun the pinned generator and compare every output with the package sources | yes |
| `kamotsu generate --inputs-digest` | print the raw SHA-256 pin for the declared input tree | yes |
| `kamotsu fetch [--root NAME] [--catalog FILE] [--online]` | import exact Git sources for a root, or verify and refill an existing source lock | yes |
| `kamotsu update NAME --catalog FILE (--preview \| --apply DIGEST) [--online]` | review the named package update or apply the reviewed proposal | yes |
| `kamotsu registry digest FILE` | print the order-independent digest of a local registry snapshot | yes |
| `kamotsu registry diff OLD NEW` | compare two local snapshots and report additions, changed notices and rewritten records | yes |
| `kamotsu fetch --index FILE [--root NAME] [--version RANGE] [--expect-index DIGEST] [--previous-index OLD] [--pin NAME=VERSION]... [--online]` | select versions for a new root, or verify and refill the existing selection | yes |
| `kamotsu update NAME --index FILE [--expect-index DIGEST] [--previous-index OLD] [--pin NAME=VERSION]... (--preview \| --apply DIGEST) [--online]` | review or apply a targeted registry update | yes |
| `kamotsu bundle export DIR` | export the full pinned source graph to a new directory | yes |
| `kamotsu bundle verify DIR [--expect-source-lock DIGEST]` | rehash a portable bundle, check manifest edges and report the linked source tree and Core digest | yes |
| `kamotsu plan\|build --workspace [--member <path>]...` | plan or build the selected workspace members with their individual package settings | yes |
| `kamotsu check` | verify the linked program through the compiler, including static checks and proof replay | yes |
| `kamotsu prove [--item <path>]` | produce and replay evidence with the selected proof profile, update the lock and report open obligations. With `--item`, only that item's lock entries are updated | yes |
| `kamotsu prove --export <dir>` | write open obligations as AI-protocol requests (ch. 04 §8) | yes |
| `kamotsu prove --report <file>` | also write a proof report in the provisional format of ch. 07 §4.1 | yes |
| `kamotsu proof-coverage [--report <file>]` | measure which obligations replay under the native profile and report open obligations without changing the lock | yes |
| `kamotsu build` | verify the linked program and build with defensive runtime safety checks | yes |
| `kamotsu build --release [--locked]` | verify the linked program, enforce release policy, build a reproducible artifact and write its Ofuda and evidence bundle. `--locked` preserves the lock and refuses an out-of-date lock | yes |
| `kamotsu run` | verify the linked program and execute it in the reference interpreter | yes |
| `kamotsu test` | verify the linked program, then run `#[test]` functions and spec `example`s in the interpreter. `--native` also compares back-end execution | yes |
| `kamotsu fmt [--check]` | Misogi | yes |
| `kamotsu lint` | Harae | yes |
| `kamotsu verify <ofuda> <artifact> [--policy <file>] [--expect-source-lock DIGEST]` | independent re-verification (§6.3) | yes |
| `kamotsu explain <obligation-id>` | claim in source terms and in the logic, facts, status, provenance | yes |
| `kamotsu audit` | Komainu: capability use and assumption ledger | yes |
| `kamotsu audit --index FILE [--expect-index DIGEST]` | also check every locked source for registry yanks and advisories | yes |
| `kamotsu repair`, `kamotsu prove --search` | run an Omoikane/Naobi provider | future |
| `kamotsu add`, `publish`, `doc`, `new --lib` | registry, Fumi, library scaffolding | future |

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

Kamotsu assembles the release in a staging directory and checks the source sidecar of a
pinned root against the digest in its certificate. Under the writer lock it then gives
every staged entry its published mode: 0755 for a directory and for a file with an
execute bit, 0644 for every other file. A generation therefore has the same modes
whatever the umask of the publishing process. A staged file that has a second hard link
is refused first, since changing its mode would change the other name's too. If
`releases/<Ofuda hex>` already exists, Kamotsu compares every relative path, file type,
execute bit and file byte with the staged generation, without following symbolic links.
An identical generation stays in place. A difference refuses publication. The diagnostic
names the generation and its first differing relative path. The installed tree and
public link remain available for inspection. Remove the named directory and release
again to publish the reproduced bytes.

A generation published by an earlier Kamotsu under another umask is never rewritten. It
is reused when its execute and search bits equal the published ones, as under umask 002
(files 0664, directories 0775). A umask that removes a search bit from directories, 077
or 027, left directories 0700 or 0750, including the generation directory itself. Such a
generation is refused, and the diagnostic says that a permission bit differs and not
that the bytes do (JSON `release-divergent`, `difference`: `permissions` or `content`).
The recovery is the one above.

Kamotsu publishes the generation by renaming a fresh symbolic link over `target/release`.
The success report gives both this link and the immutable generation path. A switch
keeps the generation previously named by the link and removes older generations.
Republishing the current generation leaves its predecessor in place. A reader that
needs the bytes beyond the next switch can copy the generation.

**Order of refusals in `build --release`.** Static refusals come before any proving: a policy
value the toolchain cannot back (§5.2), a non-empty assumption ledger, and under `--locked` a
lock that differs from the regenerated one. Each release builds the release C twice, in two
directories, under the recipe; `codegen.reproducible` records whether the bytes are equal.

The evidence cache location and the number of parallel producers are settable through the
environment (`KAMOTSU_EVIDENCE_CACHE=<dir>|off`, `KAMOTSU_JOBS=<n>`); neither can change a
verdict (ch. 04 §5, §7).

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
| `build --release` | measured for a binary root, null for a library; never a host input | measured when the release profile is `saniwa/0.1` |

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
compiles no host runtime and links no host library. A required input that cannot be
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
environment names (D-84). The trust store of `os_tls_verified` is a run-time input of
the program and is not bound (§2.3, D-85). After `--expect-plan` passes nothing more is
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
approved kernel. The refusal discards the run's verdicts, withdraws the local receipt of
the replay base the run built (so its compiled modules are not reused) and writes no
lock and no generation. The JSON record is `kernel-recheck` (`approved`, `run`,
`measured`, `matched`). The second inventory costs what the first does (about 8 s with a
debug toolchain build). If the receipt cannot be withdrawn the refusal says so and
names the directory to remove. The inventory is taken when a proof run completes: a run
that fails earlier, for example because the replay base cannot be prepared, is a failed
command that writes nothing, and it takes no second inventory. One window stays open: a
change that is undone before the second inventory is not detected.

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
| `MAKOTO_BLST_PREFIX`, else a source-tree `target/host-libs/blst` (development builds), `/opt/homebrew/opt/blst`, `/usr/local` | the plan and the checked native builds (`build`, `test --native`) of a program whose sources name the BLS signing host operation | where blst is read, and availability. The header and archive contents are in the approval digest of the checked classes and the build links verified copies (§2.2), so other bytes are another digest | — |
| `/opt/homebrew/opt/openssl@3` (fixed) | the plan and the checked native builds of programs whose sources name a TLS or cryptographic host operation | availability; its header and static archive contents are bound as above | — |
| SDK and compiler headers the checked host runtime reads beyond the generated prelude's (`sys/socket.h`, `netdb.h`, …) | the plan and the checked native builds of programs whose sources name an operation of the external host runtime | nothing outside a digest: their names and contents are `host_runtime` in the approval digest of the checked classes, and the build refuses a header outside the inventory or with other bytes (§2.2, D-86) | — |
| the compiler runtime archive (`libclang_rt.osx.a`) | nothing: the checked host link is the recipe's linker, which is not given the archive, and every file the linker opened is checked against the stage and the recipe (§2.2, D-87) | nothing | — |
| `OPENSSL_CONF`, `OPENSSL_CONF_INCLUDE`, else `openssl.cnf` in the directory compiled into the measured archive (`/opt/homebrew/etc/openssl@3` for Homebrew); `OPENSSL_MODULES`, `OPENSSL_ENGINES` | nothing: the host runtime initializes OpenSSL with `OPENSSL_INIT_NO_LOAD_CONFIG` before any other OpenSSL call, so no configuration file is read and no provider module or engine is loaded (D-84) | nothing | — |
| the trust store of `os_tls_verified`: the file `SSL_CERT_FILE` names, else `cert.pem` in the directory compiled into the measured `libcrypto.a`; the directories `SSL_CERT_DIR` names, else `certs` in that directory | a checked executable, each time it runs `os_tls_verified` | which certificate authorities that operation trusts. Never the executable's bytes or a plan digest. It is a run-time input of the program by decision, like the peer and the clock (ch. 01 §6.4, D-85). A set-user-ID or set-group-ID process ignores the two variables and uses the compiled-in locations. The harnesses of `test --native` run with a cleared environment, so the two variables do not reach them | — |
| the operating system's random source, as the measured `libcrypto.a` reads it: `CCRandomGenerateBytes`, else the random devices it names (`/dev/urandom`, `/dev/random`) | a checked executable that links `libcrypto`, when OpenSSL seeds its random generator: a TLS handshake | the secrets of the handshake, and availability. Never the executable's bytes or a plan digest. `os_random` asks the operating system directly (`arc4random_buf`) | — |
| `OPENSSL_armcap` | OpenSSL's processor capability setup, in a checked executable that links `libcrypto`, before `main` | which implementation of an algorithm runs, and availability: a value that names an instruction the processor lacks stops the program. Never a result, the executable's bytes or a plan digest. `QLOGDIR` and `OSSL_QFILTER`, which the archive also names, are read only for QUIC connections, and the runtime opens none | — |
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
host without the tools (`-- --ignored`; the package-test workflow runs them), so a
missing tool is never reported as a pass. On arm64 macOS with Xcode they release the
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

## 3. `Kamotsu.toml`

```toml
[package]
name = "ledger"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"            # exact; a different toolchain is a different build
proof_profile = "makoto-linear/3" # optional, written by kamotsu new

[dependencies]              # optional relative path source libraries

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
proves its linked closure and rebuilds its executable. Native library ABIs remain on the 0.2 roadmap.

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
Git absent. A targeted update reports its starting lock, proposed lock and proposal
digest. Apply it by supplying the proposal digest to `--apply`; changes to the
reviewed starting lock or proposal require another preview.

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

This one-package index selects a SHA-2 release from the library catalog. Put the
index beside the `sha2/` Git checkout for offline acquisition.

```toml
format = 1
registry = "example"

[[packages]]
name = "sha2"
version = "0.1.0"
url = "https://github.com/soramitsu/makoto-sha2.git"
revision = "b6d8dbc248bc61a219b3a70238fa664677696983"
sha256 = "cca5848df52dfe334ee01713e741722006c0d11e9e96728f06701b9694830235"
```

```sh
kamotsu registry digest index.toml
INDEX_DIGEST=sha256:e52045db17fb94d2ed3139f9921cc54080ca527006e03b1777ac0ac6bdacdf2e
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
versions. Updating the path target releases its held version, so a target without
a root range needs an explicit pin. The lock, `plan` and `why` retain the original
path declaration.

Kamotsu tries eligible versions in descending numeric order. An unavailable candidate
stops resolution until its objects can be acquired, for example from a local checkout
or with `--online`. A failed authentication stops resolution and identifies the failing
record. After authentication, Kamotsu can try an older candidate when ranges conflict,
a manifest requires another Makoto toolchain, a dependency is a binary, or two packages
claim the same module. A binary root's local source modules count toward this check.
Successful fetches and update previews report each bypassed candidate with its version
and reason. Update proposals include these reasons and label every version downgrade.
A targeted update holds other reachable locked releases fixed, including yanked releases.
A failed resolution preserves the previous source lock.

`audit --index FILE` checks each locked pin in the supplied snapshot before auditing
capabilities and the assumption ledger. A yanked, advised or unknown release produces
a finding and exit status 1. An exact-catalog lock supplies each version through its
verified manifest. Supply `--expect-index` to require a particular audit snapshot.
An update preview reports notices for both its old and proposed selections using the
supplied index. The proposal digest covers both sets of findings, continuity coverage,
operator pins, bypassed candidates and downgrade labels. Repeat the preview's
`--previous-index` and `--pin` options when applying its digest.

Source lock format 2 records the registry name, index digest, root requirement, exact selected versions and each manifest edge. Builds and portable verification check the selected versions and requirements against the bundled sources offline. Registry publication and publisher signatures are separate services.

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
review_attestations = 0                # required signatures per interface digest; > 0 fails closed in 0.1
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
| toolchain build | the toolchain's source inventory: `[[path, lower-case SHA-256], …]` sorted by path, over the workspace manifests and lock file, every crate's manifest, build script and sources, the tool-owned Lean sources, both Lake manifests and the embedded Lean distribution checksum; followed by `["rustc", <compiler version line>]`. Tests, documentation and generated output are excluded. The bootstrap compiler's own build is not byte-reproducible across hosts and profiles, so the bootstrap names its build by what it was built from; any change to a toolchain source is a different toolchain |
| proof library | `[[path, <source digest>], …]` sorted by path over the proof library's sources; checked at run time to be the sources of the library the producer actually imports |
| kernel build, base | appendix A1 §9 (the base's `support` member lists the termination-support module with its source digest) |
| goal, definitions, prelude | appendix A1 §9 |
| script, evidence | appendix A2 |

### 6.2 Contents

The example shows a version 1 certificate for an editable package. A pinned
release sets `ofuda` to `2` and adds the required digest `sources.lock`.
Both versions use the same linked inventory, proof records and artifact fields.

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

`kamotsu verify <ofuda> <artifact> [--policy P]` checks one immutable source snapshot.
Version 1 reads the local package. Version 2 reads the accompanying source bundle,
checks its lock against the certificate and any supplied `--expect-source-lock`,
and rehashes the objects before compilation. The following steps apply to both formats.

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
invokes the system C compiler for a single target (`arm64-apple-macos` in 0.1). C was chosen
over a Cranelift-style generator (which adds a dependency while leaving semantic preservation
exactly as unproved) and over a bespoke native emitter (which would put instruction selection
and the ABI ahead of the proof language).

The emitter is kept small enough to inspect, and obeys:

- **Order.** Core's explicit temporaries are emitted as C locals and Core's statements as C
  statements, in Core order — calls and initializers included. The emitter never relies on
  C's argument or operand evaluation order.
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
  reduction. Compiled with `-fwrapv -fno-strict-aliasing`.
- **Layout.** Arrays are structs wrapping fixed arrays (value semantics); `()`, empty
  structs and zero-length arrays have a one-byte sentinel representation; `Option` and enums
  are tagged structs; slices are a base pointer and a length; reference parameters are
  pointers. Equality compares members individually and only active payloads; padding is
  never read or compared. Byte width, integer widths and the layout assumptions are asserted
  with `_Static_assert`.
- **Console.** Output intrinsics write exactly the bytes of ch. 01 §6.4, with explicit
  lengths. `println()` flushes the stream. `read_byte` reads one byte or clean EOF,
  subject to `E-INPUT`.
- **Host operations.** `os_wipe` clears the supplied slice using volatile byte stores.
  Calls that require the external host runtime are refused during proof generation.
- **Automatic parallelization.** A pointwise map reads only its own input elements and
  loop-invariant scalars and writes a distinct output element. The native back end
  recognizes such loops in Core. In release mode the source proofs also justify checked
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
- **Closure.** The linked artifact's imported symbols are checked against the allowed
  libSystem runtime set. The native recipe permits the standard stream objects and
  console and exit calls (`___stdinp`, `___stdoutp`, `___stderrp`, `_fgetc`, `_ferror`,
  `_fflush`, `_fputs`, `_fwrite`, `_exit`), bulk memory operations
  (`_memcpy`, `_memmove`, `_memset`, `_bzero`), call-scoped allocation and release
  (`_calloc`, `_free`), and joined worker scheduling
  (`_dispatch_apply_f`). Any other import refuses the build.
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
  components. A guard may establish safety for several operations together. Execution preserves the fault's identity (the obligation id: originating
  item, site, class and ordinal) and source span on standard error, flushes the output
  already written, and exits with the status of its class: 101 `bounds`, 102 `overflow`,
  103 `div_zero`, 104 `shift`, 105 `unreachable`. (A `u8`-returning `main` can produce any
  status, so it is the record on standard error that identifies a fault.) The span is
  reported as the package-relative path and half-open byte offsets, `path:lo..hi`.
- **Release build** erases those runtime guards after proof replay.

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
  or use copy-in/copy-out, which whole-root exclusion makes equivalent.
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
- `#[test] fn name() { … }` marks a parameterless exec function as a test.
- Each spec `example` is run: each reference argument is initialized in separate harness
  storage from the supplied value, the function is executed, and its actual outcome —
  result and all final `&mut` referents — is checked against the contract. (The actual
  outcome may differ from an admitted example's outcome when the contract permits several.)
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
