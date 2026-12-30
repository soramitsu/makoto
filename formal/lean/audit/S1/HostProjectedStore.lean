import HostProjectedRead

/-! Restore the modified vector through the concrete path, then
    write the Boolean result. Re-enter the static model with every
    backing-name constraint preserved, including nested containers. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

variable {r : Plan} {x : Input} {d : Decision} {w : Full.Value}

def install (s : Store) (r : Plan) (x : Input) (d : Decision) (id : Nat) :
    Option Store := do
  let v ← patch x.path x.container (x.after r d id)
  let h ← s.replace r.target.localId v
  let t ← h.replace r.dst (bit d.ok)
  return {t with retired := dead (x.site r) d ++ t.retired}

def Wrote (s t : Store) (r : Plan) (x : Input) (d : Decision) (id : Nat) : Prop :=
  ∃ v h a, patch x.path x.container (x.after r d id) = some v ∧
    s.replace r.target.localId v = some h ∧ h.replace r.dst (bit d.ok) = some a ∧
    t = {a with retired := dead (x.site r) d ++ a.retired}

theorem installed : install s r x d fresh = some t ↔ Wrote s t r x d fresh := by
  simp only [install,Wrote,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq]
  constructor
  · rintro ⟨a,h1,b,h2,c,h3,eq⟩
    exact ⟨a,b,c,h1,h2,h3,eq.symm⟩
  rintro ⟨a,b,c,h1,h2,h3,eq⟩
  exact ⟨a,h1,b,h2,c,h3,eq.symm⟩

theorem Rule.model (rule : Rule p f st k r u) (live : Static.Models p f st s)
    (ready : Ready p s r x) (names : s.every StaticVec.label = true)
    (yes : Bool) (id : Nat) :
    let d := choose (x.site r) yes
    ∃ t, install s r x d id = some t ∧ Static.Models p f u t ∧ t.every StaticVec.label = true := by
  let d := choose (x.site r) yes
  let v := x.after r d id
  obtain ⟨a,decl,path,z,src,defn,go,found,_,_,back⟩ :=
    Static.complete' live rule.place rule.ready
  cases ready.found.symm.trans found
  obtain ⟨good,named⟩ := ready.updated yes id
  obtain ⟨w,patching⟩ := Static.writes (new := v) (Static.reads go)
  obtain ⟨h,put⟩ := Static.stores (Static.slotLt src) w
  obtain ⟨phase,fill,set⟩ := rule.update
  have changed := Static.writeModels live
    (Static.filled' fill (Static.hasLive good) (fun bad => by contradiction)) src
    (Static.nodeChange go (Static.locatedSingle ready.found) patching) put defn
    (back v w (Static.widen good) patching)
  obtain ⟨⟨target,slot,typed⟩,_⟩ := rule.blank live
  have room : r.dst < h.locals.length := by
    rw [changed.size]
    exact (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨a,output⟩ := Static.stores room (bit d.ok)
  have bitType : Static.Has p true target.ty (bit d.ok) := by rw [typed]; exact .bit
  have final := Static.setModels changed set slot output bitType
    (fun _ => by simp [bit,Full.Value.live,Full.Value.every,filled])
    (fun _ => by simp [bit,Full.Value.owners,Kind.owns])
  have root := List.all_eq_true.mp names _ (List.mem_of_getElem? src)
  have first := replaceEvery names (patchEvery root named patching) put
  have second := replaceEvery first (by simp [bit,Full.Value.every,StaticVec.label]) output
  exact ⟨_,installed.mpr ⟨w,h,a,patching,put,output,rfl⟩,Static.retire final,second⟩

#print axioms installed
#print axioms Rule.model
end Makoto.S1.HostReserve.Projected
