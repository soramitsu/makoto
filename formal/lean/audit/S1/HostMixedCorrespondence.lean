import HostMixedUkehiInventory

/-! Each accepted label points to the claim at that same position in
    the released semantic table. Claims remain valid for every meaning
    satisfying the decoded specification equations. The separate source
    and scheduling obligations are carried through unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def compare (p : Schema.Program) (seen : Inventory) : Option (Packet × List Row) := do
  let t ← generate p
  let rs ← review p t seen
  return (t,rs)

def verify (bs : List UInt8) (kind : Service) (seen : Inventory) :
    Option (Schema.Program × Packet × List Row) := do
  let p ← release bs kind.route
  let result ← compare p seen
  return (p,result)

variable {bs : List UInt8} {kind : Service} {seen : Inventory}
    {p : Schema.Program} {t : Packet} {rs : List Row}

/-- The ordinary release check has already read these exact bytes in
    the service audit. It can be shared across independent probes. -/
def observe (bs : List UInt8) (seen : Inventory) :
    Option (Schema.Program × Packet × List Row) := do
  let p ← WindowRows.decode bs
  let result ← compare p seen
  return (p,result)

theorem linked (ok : release bs kind.route = some p) :
    observe bs seen = verify bs kind seen := by
  have same : WindowRows.decode bs = some p := by
    simpa only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq] using (inspect ok).1
  simp only [observe,verify,same,ok]

theorem checked : verify bs kind seen = some (p,t,rs) ↔
    release bs kind.route = some p ∧ Evidence bs kind p t ∧
    review p t seen = some rs := by
  simp only [verify,compare,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ok,_,⟨_,gen,_,matchRows,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨_,proof⟩ := proved (kind := kind) ok
    cases Option.some.inj (gen.symm.trans proof.generated)
    exact ⟨ok,proof,matchRows⟩
  · rintro ⟨ok,proof,matchRows⟩
    exact ⟨p,ok,(t,rs),⟨t,proof.generated,rs,matchRows,rfl⟩,rfl,rfl⟩

theorem aligned (ok : verify bs kind seen = some (p,t,rs)) :
    seen.bodies = owners p ∧ (seen.goals.map Label.id).Nodup ∧
    (stream p t rs).map Prod.fst = seen.goals ∧
    (stream p t rs).map Prod.snd = claims t ∧ seen.goals.length = (claims t).length := by
  obtain ⟨_,proof,hit⟩ := checked.mp ok
  obtain ⟨_,_,gen,same,unique⟩ := admitted.mp hit
  obtain ⟨m,eqs⟩ := proof.model
  have order := streamClaims (proof.valid m eqs) gen
  have labels : (stream p t rs).map Prod.fst = seen.goals := congrArg Inventory.goals same
  exact ⟨(congrArg Inventory.bodies same).symm,unique,labels,order,by rw [← labels,← order];simp⟩

theorem element (ok : verify bs kind seen = some (p,t,rs))
    {n : Nat} {key : Label} (atId : seen.goals[n]? = some key) :
    ∃ g, (claims t)[n]? = some g ∧ (stream p t rs)[n]? = some (key,g) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Claim.valid m p g := by
  obtain ⟨_,_,labels,order,_⟩ := aligned ok
  obtain ⟨_,proof,hit⟩ := checked.mp ok
  rw [← labels,List.getElem?_map] at atId
  obtain ⟨⟨k,g⟩,pos,rfl⟩ := Option.map_eq_some_iff.mp atId
  refine ⟨g,by rw [← order,List.getElem?_map,pos];rfl,pos,fun m eqs => ?_⟩
  exact lineValid (proof.valid m eqs) (admitted.mp hit).2.2.1
    (List.mem_iff_getElem?.mpr ⟨n,pos⟩)

theorem attach {m : Meaning} {drivers : Drivers}
    (ok : verify bs kind seen = some (p,t,rs))
    (safety : @Remaining m p drivers kind.route) : Certified bs p drivers :=
  obtainResult (checked.mp ok).1 safety

#print axioms linked
#print axioms checked
#print axioms aligned
#print axioms element
#print axioms attach
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
