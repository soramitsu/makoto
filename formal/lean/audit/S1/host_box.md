# S1 mixed host calls and fallible boxes

[HostBox.engine](HostBoxEngine.lean) adds fallible box allocation to
[the host call machine](HostEngine.lean). Each ordinary call saves a
caller and each return resumes it through `Calls`. The host choice tape,
host effect history, allocation oracle cursor and supply of fresh names
are shared across the stack. A box request uses the active function's
allocation permission. Both the host rule and the allocator protect
shared parameter slots. A tagged box request with a bad declaration or
unavailable operand fails its check.

## Scope of the proof

* [HostBox.checked](HostBoxRun.lean) uses the original typed allocation
  rule in the active frame. A matching function, modeled store, fresh
  stock, successful local check and permission to touch the affected
  slots give a concrete transition under either oracle response. The
  result satisfies the updated static model and `BoxOracle.Response`.
  Allocation preserves the host tape and world. `HostBox.host` runs
  a checked host call without consuming any allocation responses.
* `HostBox.lawful` establishes the engine's ownership and control
  obligations. The initial supply starts above all visible identities,
  including those borrowed through a shared parameter. Conservation
  counts a shared identity only at its owner. The supply is sized by
  evaluation fuel. [HostBox.remaining](HostBoxEntry.lean) proves that a
  running prefix shorter than that fuel still has a name available.
* `HostBox.fromBytes` concerns **successful executions** through
  `Raw.decodeAll`, `Calls.prepare` and `Raw.Full.drive`. It recovers
  the selected function, initial control and store, and proves
  `Full.Correct`, including raw control replay, shape and ownership
  along the run. After cancelling unused names, the result and the
  remaining call inventory, including retired identities, are a
  permutation of the owned inputs and the names issued for actual
  grants. There are no duplicates.

The [nested checker](data_box_nested.md) separately establishes progress
for accepted single-frame bodies. This mixed engine does not supply
whole-program static progress or an obligation-generation proof.
Host responses are assumed to complete under their contracts. The world
records host charges only. Allocation uses the logical oracle and does
not model physical allocation costs, addresses, shared heaps, scheduler
interleavings or vector growth.

## Reproduce

Use Lean 4.30.0, a built `target/release/makotoc`, and trusted matching
objects. Set `S1_CACHE` to the output directory of a successful
[data_package.py](data_package.md) replay and `HOST_CACHE` to the
`proof` subdirectory of [windows_host.py](windows_host.py)'s work tree.
Run from the repository root.

~~~sh
set -eu
work=$(mktemp -d)
python3 -B formal/lean/audit/S1/host_box.py \
  --checked "$S1_CACHE" --host "$HOST_CACHE" \
  --compiler "$PWD/target/release/makotoc" --work "$work/mixed"
~~~

The [driver](host_box.py) reconstructs a disposable source package from
[HostBox.mkt](HostBox.mkt) and asks the compiler to emit canonical Core.
This fixture generates zero native obligations. The driver compares
adjacent source files with the current imported sources before reusing
proof objects. On the measured run it matched 97 dependencies, rebuilt
and replayed four modules and audited 150 theorem declarations.

The [executable tape](HostBoxTrial.lean) supplies either 41 or −1 for the
time call and a distinct response for the next request. The callee tries
to box the signed result of `os_unix_seconds`. Its caller tries to box
the returned option, so a second refusal must retire the first box if
one was granted. [The observer](HostBoxCases.lean) exercised all eight
combinations of status and two oracle answers. It checked the returned
value, retired identities, remaining names, oracle cursor, next host
response, host history, restored stack depth and tick count. Nine
refusals covered missing effects, depth, step and fuel exhaustion, bad
arguments and malformed bytes.
