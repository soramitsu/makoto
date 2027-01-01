# Use Makoto from Codex

Codex starts the Makoto MCP server as a local process. The Python MCP SDK handles stdio and tool discovery. The server runs the configured `kamotsu` and `makotoc` binaries and returns their JSON records. Point it at a workspace containing packages you trust. Kamotsu resolves package dependencies and invokes the local proof and build tools they require.

## Connect

From the Makoto checkout, use Python 3.11 or newer and the C11 compiler described in the [source build instructions](../README.md#build-from-source). These commands keep the server's programs in their own directory. If you already have a matching `kamotsu` and `makotoc`, set `bin_dir` to their directory and skip the build.

```sh
repo="$(git rev-parse --show-toplevel)"
cd "$repo"
bin_dir="$repo/target/mcp-build/bin"
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed "$repo/target/mcp-build"
python3 -m venv "$repo/target/mcp-venv"
"$repo/target/mcp-venv/bin/python" -m pip install -r "$repo/tools/makoto_mcp/requirements.txt"

codex mcp add makoto -- "$repo/target/mcp-venv/bin/python" \
  "$repo/tools/makoto_mcp/server.py" --workspace "$repo" --bin-dir "$bin_dir"
codex mcp list
```

Open a new Codex chat and ask “Use Makoto to check `examples/transfer`, list its obligations, and explain the first one by ID.” The example has 28 obligations. In the Codex CLI, `/mcp` shows connected servers. For a different project, set `--workspace` to its absolute path and keep `--bin-dir` pointed at the Makoto binaries. For longer proof runs, you can set `tool_timeout_sec` in the existing `[mcp_servers.makoto]` table in `~/.codex/config.toml`. [Codex MCP configuration](https://developers.openai.com/codex/mcp/)

## Tool calls

Every tool accepts a `package` directory relative to the configured workspace. The default `.` selects the workspace root. Each completed CLI invocation returns its `exit_code`, JSON message `records`, and `stderr` in the MCP result. Nonzero exit codes set `isError` and preserve the CLI diagnostics.

| Tool | Additional arguments | What it establishes |
| --- | --- | --- |
| `review` | — | Returns the sealed specification's digest and review subject. It neither signs nor approves the package. |
| `compat` | `baseline` | Compares a previous package to the candidate selected by `package`. Both paths are relative to the workspace. |
| `check` | optional `expected_review` | Checks the package and replays its required source proofs. If supplied, the digest must match the regenerated specification. |
| `list_obligations` | — | Lists the generated claims in goal order, with IDs, source locations and goal digests. |
| `explain` | `obligation_id` from the list | Shows the claim, premises and status recorded in the lock. |
| `proof_coverage` | — | Reports native replay coverage and open goals without updating the package lock. |
| `verify` | `ofuda`, `artifact`, operator `policy`, `reviews`, optional `expected_review` | Independently replays release evidence, checks the artifact and enforces the selected review policy. File and directory paths are relative to the package. |

## Compare a change against a reviewed specification

1. Call `review` on the approved baseline. Inspect the contracts and the returned
   `subject`, which covers sealed interfaces, policies and capability grants. Keep
   its `digest` with the review decision. The server never writes a signing payload.
2. Call `check` on the candidate with that digest as `expected_review`. A pin is
   `sha256:` followed by 64 lowercase hexadecimal digits. Implementation-only
   edits can preserve the pin. A mismatch is reported as `O0915`.
3. To investigate a change, call `compat` with arguments such as
   `{"baseline":"approved/transfer","package":"candidate/transfer"}`.
   Inspect `interface_changes`, `counterexample` when available, and `open`.
   The verdict is `compatible` (exit 0), `incompatible` (exit 1) or `unknown`
   (exit 3). Comparison certificates are generated in a temporary directory
   and discarded. The comparison never updates the approval.
4. Pass the approved digest to `verify` as `expected_review`. Acceptance requires at least one trusted signature.
   Supply the verifier's `policy` file and the `reviews`
   directory containing detached signatures. The CLI verifies them against the
   regenerated review payload and the trusted reviewer keys. A successful
   signature check produces a `review-verified` record. Check the final verification
   outcome as well.

The server resolves all supplied paths inside the configured workspace. For
example, a verifier policy and signatures kept beside the candidate package can
be supplied as `"policy":"../review.toml"` and `"reviews":"../approvals"`.

For a built transfer release, pass `target/release/transfer.ofuda` and `target/release/transfer` as the two required file arguments to `verify`. Full acceptance returns exit code 0 and the `accepted` outcome. Exit code 4 means source-proof replay passed and native artifact checks are still pending.

## Test against transfer

Run the stdio integration test from the same shell. The native release check requires an Apple silicon Mac and the supported system C toolchain. The test builds in a disposable copy because producing a release updates the package lock.

```sh
MAKOTO_BIN_DIR="$bin_dir" "$repo/target/mcp-venv/bin/python" "$repo/tools/makoto_mcp/test_transfer.py"
```
