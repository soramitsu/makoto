-- Extracted from Lowering::int_binary by mixed_compare.py.
namespace NativeProof.MixedCompare

inductive Op where | le | gt | ge | lt | eq | ne deriving DecidableEq
inductive Base where | forward | reverse | equal deriving DecidableEq
def plan : Op → Base × Bool
  | .le => (.reverse, false)
  | .gt => (.reverse, true)
  | .ge => (.forward, false)
  | .lt => (.forward, true)
  | .eq => (.equal, false)
  | .ne => (.equal, true)

end NativeProof.MixedCompare
