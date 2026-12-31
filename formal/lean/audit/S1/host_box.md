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
interleavings. The following extension handles vector reservations.

## Reproduce

Use Lean 4.30.0, a built `target/makoto/bin/makotoc`, and trusted matching
objects. Set `S1_CACHE` to the output directory of a successful
[data_package.sh](data_package.md) replay and `HOST_CACHE` to the
`proof` subdirectory of [windows_host.sh](windows_host.sh)'s work tree.
Run from the repository root.

~~~sh
set -eu
work=$(mktemp -d)
sh formal/lean/audit/S1/service.sh host_box \
  --checked "$S1_CACHE" --host "$HOST_CACHE" \
  --compiler "$PWD/target/makoto/bin/makotoc" --work "$work/mixed"
~~~

The [service planner](real_goals.md#shared-service-replay-driver) selects
the parent proof directory for each dependency. The [driver](service.sh)
reconstructs a disposable source package from
[HostBox.mkt](HostBox.mkt) and asks the compiler to emit canonical Core.
This fixture generates zero native obligations. The driver compares
adjacent source files with the current imported sources before reusing
proof objects. On the measured run it matched 97 dependencies, rebuilt
and replayed the four original modules, four vector modules and seven
verification condition modules, and audited 404 theorem declarations.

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

## Reservation across a mutable loan

The same command compiles [a vector fixture](HostReserve.mkt), which
has one native obligation. The caller reserves space, asks for a clock
value, tries to box it, appends the resulting option and passes the
vector to a callee by exclusive reference. [Preparation](HostReserve.lean)
checks a writable whole vector and the active function's allocation
permission. It recognizes the 64-bit strides for unit, booleans,
integers, boxes, optional boxes and nested vectors. Other layouts and
projected vector loans are outside this rule.

[The local rule](HostReserveStep.lean) agrees with the allocation
oracle. Spare capacity and a request above the element limit consume
no draw. An attempt in range consumes one draw. A successful increase
takes a fresh storage identity and retires the old one if present.
The elements keep their own identities. [The engine](HostReserveEngine.lean)
composes this step with ordinary calls, boxes and host replies.
[The entry theorem](HostReserveRun.lean) recovers control and owner
conservation for every successful execution from decoded bytes.
This leaves static progress and general layout correspondence open.

[The observer](HostReserveCases.lean) exercised 40 nested calls, ten
direct exclusive loans, a canonical byte entry and eight refusals.
Requests of 0, 1, 2, 7 and the maximum unsigned 64-bit value exercise
spare capacity, doubling, a larger exact request and size refusal. It
checks the oracle cursor, fresh stock, retired storage, nested owners,
clock tape, effects, restored stack and ticks.


## Conditions for all allocation paths

[The local rule](HostHeapLocal.lean) removes the two streams from the
visible state. It proves that one allocation bit and one admitted host
choice suffice for a step. A continuation can change an allocation
decision if the current step did not consume it. [The induction](HostHeapProof.lean)
retains earlier consumed decisions while constructing any continuation.
For any starting cursor and stock the generated conditions hold exactly
when the driver meets the postcondition on every pair of streams.
Safety allows a resource limit. Bounded return requires a successful
result. Both reject invalid data and control failures.

[Function entry](HostHeapEntry.lean) uses the argument checker and a
supply of names above every visible owner. A successful return must
account for exactly the issued names. This includes the result,
retired storage and every ordinary caller. [The finite checker](HostHeapCheck.lean)
checks both outcomes of allocation sites and prunes the duplicate
choice for ordinary steps. It refuses a reached host operation.
The general theorem still quantifies over every allowed host response.

The same replay compiles [nested allocation](HostHeap.mkt), which
generates zero native questions. [The observer](HostHeapCases.lean)
checks five signed inputs including both extrema and five vector
requests. It excludes each required outcome in turn. Every one of
the 27 weakened outcome lists fails. Four budget pairs distinguish
safety from bounded return. Ten refusals cover allocation permission,
argument type, zero depth, trailing bytes and an uncovered clock call
under both policies. These checks supply explicit input values and
result tests. General source contract generation and shared ownership
still require separate proofs.


## One fuel check per control budget

For a fixed step and depth budget, the initial control rank plus
one is `10 * steps + 4`. [The stock proof](HostHeapStock.lean)
shows that appending fresh names to a nonempty supply commutes with
one operation. [Comparing the two runs](HostHeapBound.lean) preserves
the entire result, including all intermediate memories with the same
suffix of unused names appended. The sole exception is that a shorter
run may exhaust fuel before the control rank falls to zero.

[The cutoff theorem](HostHeapCutoff.lean) is an equivalence for
postconditions that can observe the allocation cursor and the
program state but cannot inspect the unused names. The executable
[one-run checker](HostHeapOnce.lean) always starts at the calculated
bound. Acceptance with limits allowed implies safety at every fuel
value. Requiring return also establishes successful return at every
fuel value at or above the bound. Steps and depth still constrain
execution. Reaching a host call still requires a separate proof.

The expanded `service.sh host_box` run checked 454 theorem declarations.
With 30 steps the cutoff is 304. For each of the ten inputs, the
observer checked safety at 0, 1, 303, 304, 305 and 608 and return
at the last three. All 27 omitted outcomes and ten policies observing
unused names were refused. Two tight budgets passed only the safety
test. Both modes refused a reached clock call.
