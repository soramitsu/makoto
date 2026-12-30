import WindowsRetryLaunch

/-! Run the allocating entry with a mixture of host errors, successful
    zero writes and an accepted nonzero byte, followed by a sentinel.
    The allocator cannot affect these runs. -/
open Makoto.S1 Schema Raw.Full HostLive GateRaw
open WindowsSource.Launch.Retry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

private def obs : Obs := fun _ _ => []
private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def response (v : Fin 256) (a : HostLive.Site) :
    {r : Host.Reply // Host.Admitted obs a.call a.initial r} :=
  if h : a.call.op = .random ∧ a.call.n = 1 ∧ a.initial.buf.length = 1 then
    ⟨⟨0,[v]⟩,by
      simp [Host.Admitted,Host.rangeOK,Host.bounds,h.1,h.2.1,h.2.2,Host.shape,Host.endpoints,
        Host.success,Host.Inside,Host.deterministic]
      decide⟩
  else Host.fallback obs a.call a.initial

private def tape (k : Nat) (v : Fin 256) : Machine.Tape obs := fun i a =>
  if i < k then
    if i % 2 == 1 then Host.fallback obs a.call a.initial else response 0 a
  else if i == k then response v a else response 47 a

private def test (p : Schema.Program) (h : Func) (n : Nat) (v : Fin 256)
    (oracle : HostBox.Oracle) : IO Unit := do
  let req := request (Effects.World.finite []) (tape n v) 55 oracle 512 768
  let .success out := HostReserve.enter p req | failAt s!"retry {n}"
  let sentinel := (out.memory.host.tape 0 (GateLive.site [0])).val
  let start := stock h req
  unless out.value == number 0 .U8 &&
      out.memory.host.world.history == List.replicate (n+1) Effect.rand &&
      sentinel.status == 0 && sentinel.written == [47] &&
      out.memory.next == 55 && out.memory.stock == start &&
      out.history.all (fun s => s.next == 55 && s.stock == start) do failAt "return or stock"
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 1}
    | failAt "fuel"
  let .rejected .limit _ _ := HostReserve.enter p {req with budget := ⟨1,3⟩}
    | failAt "steps"

def main (args : List String) : IO Unit := do
  let [dir] := args | failAt "inputs"
  let bs := (← IO.FS.readBinFile (dir ++ "/gate.json")).data.toList
  let some p := Raw.decodeAll bs | failAt "program"
  let some f := p.fns[6]? | failAt "entry"
  unless p.entry == some 6 && f.mayDiverge && covers bs p [] 6 do failAt "shape"
  if covers (bs ++ [0]) p [] 6 then failAt "wrong Core"
  let mut ran := 0
  for yes in [false,true] do
    let oracle : HostBox.Oracle := fun _ => yes
    for delay in [0,1,2,4,7,11] do
      for v in ([1,127,255] : List (Fin 256)) do
        test p f delay v oracle
        ran := ran + 1
    for stream in ([fun _ a => Host.fallback obs a.call a.initial, fun _ => response 0] : List (Machine.Tape obs)) do
      for budget in [0,1,18,126,256] do
        let req := request (Effects.World.finite []) stream 55 oracle budget (2*budget)
        let .rejected .limit _ _ := HostReserve.enter p req | failAt "return without a hit"
  unless ran == 36 do failAt "incomplete"
  IO.println "Gate returned 36 times with exact stock and suffix. Checked 72 low budgets and 20 waiting runs."
