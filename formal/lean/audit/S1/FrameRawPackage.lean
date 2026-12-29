import FrameRawCommands
import ScalarHostStructured

/-! Reconstruct the exact sequence of calls from the three inputs to an
    original scalar release. The host observations can be supplied by a
    separate verifier. The sequence itself is independent of the host. -/

namespace Makoto.S1.ScalarHost.Execution
open NativeProof RuntimeRefinement EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def requests (expected : Expected) (bytes : Bytes) (input : Prepared) : Option (List Request) := do
  guard (bytes.length ≤ byteLimit)
  let c ← original bytes
  guard (identityFields.all (matchesField c.toExpected expected))
  let canonical ← EvidenceWire.canonical c
  guard (canonical == bytes)
  let ms ← regen direct input c
  guard (!ms.isEmpty && ms.length == c.weights.length)
  return ms.zip c.weights

variable {host : RuntimeRefinement.Calls} {expected : Expected} {bytes : Bytes} {input : Prepared}

theorem certificate : Compared host original expected bytes input ↔
    ∃ qs, requests expected bytes input = some qs ∧ Seen host qs := by
  rw [equivalent]
  constructor
  · rintro ⟨answer,success,agree⟩
    obtain ⟨c,ms,ok⟩ := EvidenceReplay.accepted _ _ _ _ _ _ _ success
    refine ⟨ms.zip c.weights,?_,?_⟩
    · simp [requests,guard,ok.size,ok.decoded,ok.identity,matchesField,identityFields,
        ok.canonical,ok.regenerated,ok.nonempty,ok.count]
    intro q mem
    exact agree c ms q.1 q.2 ok.decoded ok.regenerated mem (ok.every _ _ mem)
  · rintro ⟨qs,accepted,seen⟩
    let answer : EvidenceReplay.Matrix → Weights → Bool := fun m w => decide ((m,w) ∈ qs)
    refine ⟨answer,?_,?_⟩
    · simp only [requests,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at accepted
      obtain ⟨_,size,c,decoded,_,ids,wire,encoded,_,same,ms,rows,_,count,order⟩ := accepted
      have every : (ms.zip c.weights).all (fun (m,w) => answer m w) = true := by
        rw [order,List.all_eq_true]
        rintro ⟨m,w⟩ mem
        exact decide_eq_true mem
      simp only [accept,Option.bind_eq_bind,Option.bind_eq_some_iff]
      exact ⟨_,size,c,decoded,_,ids,wire,encoded,_,same,ms,rows,_,count,by simp [guard,every]⟩
    intro c ms m w _ _ _ yes
    exact seen (m,w) (of_decide_eq_true yes)

def plan (suggest : Suggest) (base : Bytes) (g : Goal) (r : Receipt) : Option (List Request) := do
  let p ← suggest g r
  let x ← Verify.compile p g
  requests (r.expected base g) r.bytes (prepared x)

def schedule (suggest : Suggest) (base : Bytes) :
    List Goal → List Receipt → Option (List Request)
  | [],[] => some []
  | g::gs,r::rs => return (← plan suggest base g r) ++ (← schedule suggest base gs rs)
  | _,_ => none

def prepare (route : Route) (prelude : Bytes) (x : Package) : Option (List Request) := do
  let packet ← inspect route prelude x
  schedule route.suggest packet.base packet.goals packet.receipts

variable {suggest : Suggest} {base : Bytes} {g : Goal} {r : Receipt}
    {gs : List Goal} {rs : List Receipt} {route : Route} {prelude : Bytes} {x : Package}

theorem item : Item suggest host base g r ↔
    ∃ qs, plan suggest base g r = some qs ∧ Seen host qs := by
  simp only [Item,plan,certificate,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p,v,proposed,compiled,qs,ready,seen⟩
    exact ⟨qs,⟨p,proposed,v,compiled,ready⟩,seen⟩
  · rintro ⟨qs,⟨p,proposed,v,compiled,ready⟩,seen⟩
    exact ⟨p,v,proposed,compiled,qs,ready,seen⟩

theorem schedule_iff : Each (Item suggest host base) gs rs ↔
    ∃ qs, schedule suggest base gs rs = some qs ∧ Seen host qs := by
  induction gs generalizing rs with
  | nil =>
    cases rs with
    | nil => exact ⟨fun _ => ⟨[],rfl,by simp [Seen]⟩,fun _ => .nil⟩
    | cons =>
      constructor
      · intro impossible
        cases impossible
      · simp [schedule]
  | cons g gs ih =>
    cases rs with
    | nil =>
      constructor
      · intro impossible
        cases impossible
      · simp [schedule]
    | cons r rs =>
      simp only [schedule,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq]
      constructor
      · intro accepted
        cases accepted with
        | cons one more =>
          obtain ⟨first,ok,head⟩ := item.mp one
          obtain ⟨tail,rest,endSeen⟩ := ih.mp more
          refine ⟨first ++ tail,⟨first,ok,tail,rest,rfl⟩,?_⟩
          intro q mem
          exact (List.mem_append.mp mem).elim (head q) (endSeen q)
      · rintro ⟨_,⟨first,ok,tail,rest,rfl⟩,seen⟩
        exact .cons (item.mpr ⟨_,ok,fun q h => seen q (List.mem_append_left tail h)⟩)
          (ih.mpr ⟨_,rest,fun q h => seen q (List.mem_append_right first h)⟩)

theorem release : Released route host prelude x ↔
    ∃ qs, prepare route prelude x = some qs ∧ Seen host qs := by
  simp only [Released,prepare,schedule_iff,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨packet,inspected,qs,ready,seen⟩
    exact ⟨qs,⟨packet,inspected,ready⟩,seen⟩
  · rintro ⟨qs,⟨packet,inspected,ready⟩,seen⟩
    exact ⟨packet,inspected,qs,ready,seen⟩

run_cmd do
  checkNativeProofAxioms ``certificate
  checkNativeProofAxioms ``schedule_iff
  checkNativeProofAxioms ``release

end Makoto.S1.ScalarHost.Execution
