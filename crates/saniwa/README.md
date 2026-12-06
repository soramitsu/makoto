# Saniwa 0.1

Saniwa checks one closed proof against one obligation selected from the verifier's regenerated package. Its public entry points are the Rust crate and the following command.

```sh
saniwa check <verifier-base-dir> <obligation-id> <canonical-evidence-file>
```

The command writes one JSON verdict and exits with 0 for accepted, 1 for rejected, or 2 for inconclusive. Acceptance includes the sorted set of axioms used by the final theorem.

## Building the base

Pass the trusted Ukehi emitter's definition text, goal text and ordered obligation IDs to `Base::build_generated`. Alternatively, place the canonical JSON array of IDs in `workdir/goal-ids.json` and use `Base::build`. Both return the fresh directory through `Base::directory()`. The caller owns that directory and may remove it after verification. A package's source files, proof scripts and bundled compiled modules are outside the trust boundary of the build interface.

`Toolchain::locate()` authenticates the local arm64 macOS Lean installation, provisions the tool-owned Lake executables offline, and builds its pinned copies of the Makoto library. This checkout's `formal/saniwa/.lake` is verifier-owned writable provisioning storage. Each successful generation by `Base::build_generated`, `Base::build` or `Base::build_generated_cached` leaves a local receipt there. `Base::build_generated_live` leaves none and keeps no cached copy: its base is used only through the returned value, for a caller that must leave no receipt of its own when it stops early. Its directory still opens if another build issued a receipt for the same manifest. The CLI requires that receipt and reads the issued bytes of the approved modules into a fresh import directory. On a new verifier, regenerate the base from source. Reuse the returned base across a package’s obligations. Each new CLI process fingerprints the installed distribution again.

## Production and replay

`produce` runs the fixed wrapper and the exporter in separate deny-by-default macOS Seatbelt processes, with a fresh writable scratch directory and read-only imports. It returns evidence after public replay succeeds. If the sandbox cannot start a producer program, `produce` returns W0005 before it elaborates any script text. Diagnostics for unfinished goals can carry the untrusted frontend residue. The profile denies network access and process creation, restricts executable mappings and file contents, and permits filesystem metadata queries everywhere, listing of the root directory (which dyld requires) and read-only system queries. Confinement is partial. See NOTES.md for what is and is not enforced. Scratch storage and diagnostic output can still consume host resources. The host watchdog defaults to 120 seconds per producer step. Set `SANIWA_PRODUCER_SECONDS` to a whole number from 1 through 1800 to adjust it. Invalid settings use the default. Sandbox startup probes always have 120 seconds. When a worker handles a fixed batch of tool-owned scripts, each new goal gets its own deadline. Deterministic elaborator and kernel limits apply independently. Replay checks each proof term in a fresh kernel environment, even when the same bytes were accepted earlier.

`produce_many` can share a confined worker across up to 16 consecutive tool-owned scripts. Each goal starts from the same imports and gets its own evidence object. If the watchdog stops a worker, Saniwa replays completed exports, reports the interrupted goal as inconclusive and starts the remaining jobs in a fresh process. Custom scripts retain individual sandboxes. `check_many` can reuse a verifier process across independent admissions.

For stored evidence, use `check_bytes` or `bundle::read` followed by `check`. The native programs in `formal/saniwa` are private parts of this protocol. The Rust entry points enforce A2's byte format, limits, envelope, proof-only reachability and artifact authentication before the native replay worker sees the DAG.

`ProofScripts::add_file` in the `scripts` module consumes the contents of an inventoried file and the regenerated goal list. It checks headers, normalizes script text, and preserves the recorded digest for stale-entry handling by Kamotsu.
