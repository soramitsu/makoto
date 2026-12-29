# Named temporary files for Makoto

This Kamotsu library implements the named, publish-once staging operation used by the Iroha observer. It follows Rust tempfile 3.27.0’s deterministic named creation and no-clobber persistence semantics. A caller with a private, single-writer directory can reuse a known staging filename to recover after a crash.

`named_temp::publish_new` takes the staging path, destination path, and initialized prefix of a byte buffer. It creates a mode-0600 file exclusively, writes the prefix with partial-write handling, syncs and closes the file, links it into place without replacing an existing destination, and removes its staging name. The caller supplies distinct, non-aliasing staging and destination names inside its controlled directory and syncs the containing directory before acknowledging the publication.

- `Published::Complete` means the file contents were synced and the installed file has its final name.
- `Published::Refused` means the call did not install the destination. The caller can recover its own staging name under its directory lock if cleanup was interrupted.
- `Published::CleanupPending` means the destination was installed and its staging name still requires cleanup.

Add `tempfile = { path = "../tempfile" }` to the consuming package’s dependencies and enable the `fs` capability. On Makoto 0.2, functions that call `publish_new` declare `uses fs`. The library has no package dependencies. Its Rust correspondence is `Builder::new().prefix(name).rand_bytes(0).tempfile_in(dir)`, a synced write, and `TempPath::persist_noclobber`. An identical supplied staging and destination path is refused before creating a file, so a publication cannot expose the staging name as its intended final path.

## Proof boundary

The `makoto-linear/4` contracts require refusal when the data length exceeds
the supplied buffer, either path prefix is empty or out of bounds, a prefix
contains a NUL, or equal-length names use identical buffers. Only initialized
bytes participate in path comparison. The helper returns the length of the
common prefix and identifies the first mismatch if one exists. A native test
checks equal prefixes with different unused suffixes.

The write loop bounds its offset and advances only by a positive count that
fits the remaining data. The source proofs rely on the host return-value
contracts. File contents, permissions, cleanup, synchronization and the
outcome of simultaneous publications depend on the filesystem.

## Local verification

The example verifier policy grants only `fs`. Review this capability before
choosing the policy. To rehearse a release under it, run these commands in
this package.

```sh
kamotsu build --release --unreviewed
kamotsu verify --unreviewed --policy Kotowari.toml target/release/tempfile.ofuda target/release/tempfile
```

The rehearsal leaves specification approval outstanding.

## Conformance

Run `kamotsu test --native` in this package. The separate probe uses `env` for arguments, `alloc` for its scratch buffer and `fs` for publication. Run `python3 conformance/compare.py --kamotsu /path/to/kamotsu --rust-deps /path/to/iroha/target/debug/deps` with an existing Rust build containing tempfile 3.27.0. The conformance program checks file contents, file mode, ownership of pre-existing staging names and competing publications. Its largest case uses a 32 MiB buffer.
