# Call-scoped byte workspaces

The stack machine accepts ordinary calls that pass fresh byte workspaces
alongside value arguments. [DataGoalRule](DataGoalRule.lean) checks these
after the existing value and place-loan rules. Mixing workspaces with
caller-owned place loans in a single call remains outside this static rule.
A callee may lend its workspace to another function in a separate call.

* [DataGoalGen](DataGoalGen.lean) checks a mutable `[u8]` slice parameter,
  an ordinary function body, a size from 1 through 64 MiB, and the caller's
  `Alloc` effect or the legacy `Io` permission for a version 0.1 package.
  The argument denotes a list of zero bytes. The callee still receives an
  exclusive parameter with a fresh final value and a preserved length.
* [DataCallFrame](DataCallFrame.lean) records no caller place for this
  parameter. On return it collects the value and refuses to discard any
  owners. `workRestored` proves that a complete returned byte slice passes
  this check and the caller's store after argument evaluation survives
  unchanged. `workspacesLend` supplies the rule to `handedLend`.
* The [stack theorems](data_goal.md#programs-with-calls) still require the
  generated obligations to be valid. Their limits cover steps and call
  depth. They assume storage is available and do not model the Rust
  interpreter's aggregate workspace quota or Windows allocation failures.

## Replay

From the repository root, use a fresh directory with the tools listed in
[the release comparison](real_goals.md). The default build produces the
Lean modules and both canonical Core files used below.

```sh
audit=formal/lean/audit/S1
work=/tmp/s1-workspace
python3 -B "$audit/real_goals.py" --work "$work" --suite windows-reader \
  --makotoc target/release/makotoc --print-controls
export LEAN_PATH="$work/lean"
lean --run "$audit/ReadInputs.lean" "$work/inputs"
lean --run "$audit/ScratchInputs.lean" "$work/inputs"
```

| Package | Bodies equal to Ukehi | Function goals equal | Entry with no input |
| --- | ---: | ---: | ---: |
| `pair` | 2/2 | 12/12 | 16 |
| `workspace` | 3/3 | 55/55 | 36 |

These function counts exclude the other release obligations. Both packages
pass the static and layering checks. [ScratchInputs](ScratchInputs.lean)
checks both reads absent, each byte in either position with the other absent,
and 256 complementary byte pairs. It also runs the recursive eight-byte
workspace. All 770 runs check the next two input responses. The controls
check size boundaries, parameter modes, element type, caller permission,
callee body and refusal to discard a box. [ReadInputs](ReadInputs.lean)
separately checks the 770 octet and escape cases.
