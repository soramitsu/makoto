namespace @0@
open HeaderGuards@0@
theorem fixedTrace : trace raw @1@ start fixed = some (@2@,[@3@]) := by decide +kernel
theorem entryReturns @4@ (ok : valid @5@ = true) :
    trace raw @1@ HeaderProgress.start (evaluated @5@) = some (@2@,[@3@]) ∧ WordReturns := by
  rw [guards @5@ ok]
  exact ⟨fixedTrace, calleeReturns⟩
end @0@
