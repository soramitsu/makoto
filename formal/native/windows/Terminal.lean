import PatchFrame

namespace Windows

-- A failed write or a successful zero count stops the diagnostic.
-- A positive count is terminal only when it finishes the message.
inductive WriteEnding where
  | failure | stalled | complete

-- In a single-message diagnostic, the final response may vary the
-- arguments saved by the writer, return value, count and stderr.
-- Each concrete terminal frame is checked against this reconstruction.
def terminalFrame (arm : Bool) (base : WriteFrame) (sent request : Nat)
    (err : List Nat) (ending : WriteEnding) : WriteFrame :=
  let s := base.state
  let result := match ending with
    | .failure => Val.knownLow 32 0
    | _ => Val.nonzero32
  let count := match ending with
    | .complete => request
    | _ => 0
  let regs := setReg s.regs 0 result
  let regs := setReg regs (if arm then 24 else 13) (.num sent)
  let regs := setReg regs (if arm then 22 else 15) (.num request)
  let bytes := putBits s.stack.bytes (8 * (if arm then 3964 else 3884)) 32 count
  {base with state := {s with regs, stack := {s.stack with bytes}, err}}

theorem terminal_of_exit {p : Image} {live : List Nat} {cut value : Nat} {f : WriteFrame}
    (empty : f.pending = [])
    (exit : seekWrite p (patch cut value f.state) 4096 = some (.inl ⟨[], 1, f.state.err, live⟩)) :
    diagnosticNext p live (patchFrame cut value f) = some [] := by
  simp [patchFrame, diagnosticNext, empty, exit, show (patch cut value f.state).err = f.state.err from rfl]

end Windows
