
namespace Makoto.S1.Heap.Contracts.Fixture
open Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

theorem reserveSite {q : Schema.Program} (seen : CoreBytes.Projected raw Schema.decode q) :
    observed q 6 = expected (.Int .U8) "u8" .VecTryReserve := by
  cases seen.unique projected
  exact Option.some.inj (congrArg (fun l => l[1]?) checked)

end Makoto.S1.Heap.Contracts.Fixture
