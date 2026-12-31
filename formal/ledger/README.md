# Proof-obligation ledger

Build the self-hosted Makoto tools once from the repository root with
`PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot`. The ledger scripts
look for `makoto-package` in `target/toolchain`. Set `BIN` to use a different
tool directory.

After editing [ledger.toml](ledger.toml), run the first command below to
publish the updated page. The second checks the committed page and runs
the refusal controls.

```sh
formal/ledger/ledger.sh --write
formal/ledger/check.sh
```

Without `--write`, `formal/ledger/ledger.sh` checks that the
[generated Markdown](../../docs/assurance-ledger.md) agrees with the source.
The shell builds the checker and replaces the page only after a successful
render. The Makoto executable uses the local
[TOML library](../../libraries/toml_v1) and accepts a checkout root followed
by an optional `--render` flag. This lets the controls run against isolated
fixtures.

Each entry needs a unique ID, area, title and status. The checker enforces
the supporting fields for each status, resolves dependencies, rejects cycles
and checks cited files and declaration names. The declaration check is
lexical. It gives no assurance about the proof itself. The checker treats
paths as relative to the checkout and reads regular files up to 64 MiB.
