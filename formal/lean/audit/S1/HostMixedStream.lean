import HostMixedTags

/-! Global order follows crates/ukehi/src/enumerate.rs,
    enumerate_validated_with, on the supported fragment. The check
    below this layer excludes lemmas and any type with an unsupported
    definedness obligation. Each line retains its semantic claim. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def owners (p : Schema.Program) : List (Nat × String) :=
  (bodies p).map fun (f,i) => (i,name f.name)

def stream (p : Schema.Program) (t : Packet) (rs : List Row) : List Line :=
  emit "spec_fn" (p.specFns.map fun s => name s.name) (t.specs.map (·.map draft)) ++
  emit "function" ((owners p).map Prod.snd) (rs.map (·.2.map draft)) ++
  emit "example" (p.examples.map fun e => name e.name) (t.examples.map (·.map outcome))

def claims (t : Packet) : List Claim :=
  (t.specs.flatMap fun qs => qs.map (fun q => Claim.obligation q.obligation)) ++
  (t.functions.flatMap fun r => r.2.map Claim.obligation) ++
  (t.examples.flatMap fun xs => xs.map (fun x => Claim.example x.2))

variable [Meaning] {p : Schema.Program} {t : Packet} {rs : List Row}

theorem streamClaims (ok : Ordered p t) (gen : (bodies p).mapM (decorate p) = some rs) :
    (stream p t rs).map Prod.snd = claims t := by
  have agree := Option.some.inj (ok.body.generated.symm.trans (erased gen))
  have fs := (atSlot gen).1
  unfold stream claims
  rw [List.map_append,List.map_append,emitClaims _ (by simp [ok.spec.size]),
    emitClaims _ (by simp [fs,owners]),emitClaims _ (by simp [ok.ex.size])]
  simp [agree,List.flatMap_map,Function.comp_def,draft,outcome,strip]

theorem allClaims (ok : Ordered p t) {g : Claim} (mem : g ∈ claims t) : g.valid p := by
  simp only [claims,List.mem_append,List.mem_flatMap,List.mem_map] at mem
  rcases mem with ((⟨qs,here,q,atQ,rfl⟩|⟨r,here,q,atQ,rfl⟩)|⟨xs,here,x,atX,rfl⟩)
  · exact ok.spec.valid _ here q atQ
  · exact ok.body.valid _ here q atQ
  · exact fun ρ => ok.ex.valid _ here ρ x atX

theorem lineValid (ok : Ordered p t) (gen : (bodies p).mapM (decorate p) = some rs)
    {line : Line} (mem : line ∈ stream p t rs) : line.2.valid p := by
  apply allClaims ok
  rw [← streamClaims ok gen]
  exact List.mem_map.mpr ⟨line,mem,rfl⟩

#print axioms streamClaims
#print axioms allClaims
#print axioms lineValid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Ukehi
