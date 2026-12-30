import HostTypedRejoinLoans
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full Raw.Full.Calls
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {k : Nat} {s : Calls.State} {p : Schema.Program} {d : Calls.Change}

def Fresh (k : Nat) (s : Calls.State) :=
  ∀ tag ∈ s.tags, ∀ v : Raw.Full.Value, some v ∈ tag.2.2.2.2 → k ∉ v.owners

theorem fresh : Fresh k s ↔ k ∉ Spawn.aliases s := by
  constructor
  · intro ok hit
    obtain ⟨a,atFrame,view⟩ := List.mem_flatMap.mp hit
    obtain ⟨⟨v,i⟩,position,owned⟩ := List.mem_flatMap.mp view
    have idx : a.store.locals[i]? = some v := List.mem_zipIdx_iff_getElem?.mp position
    change k ∈ (if a.views.contains i then v.owners else []) at owned
    split at owned
    · rename_i shared
      exact ok (Calls.tag a) (List.mem_map.mpr ⟨a,atFrame,rfl⟩) v
        (List.mem_map.mpr ⟨i,List.contains_iff_mem.mp shared,idx⟩) owned
    contradiction
  intro free tag mem v present owner
  obtain ⟨a,atFrame,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,view,slot⟩ := List.mem_map.mp present
  apply free
  refine List.mem_flatMap.mpr ⟨a,atFrame,List.mem_flatMap.mpr ⟨(v,i),?_,?_⟩⟩
  · exact List.mem_zipIdx_iff_getElem?.mpr slot
  simpa only [List.contains_iff_mem,view,if_true] using owner

theorem Fresh.clear (seen : Fresh k s) (books : k ∉ Calls.engine.books s) :
    k ∉ s.live.store.inventory := by
  have active := List.count_eq_zero.mpr books
  rw [Calls.booksCount,State.acts,totalCons] at active
  have outside : k ∉ shared s.live.views 0 s.live.store.locals := by
    intro hit
    exact fresh.mp seen (List.mem_flatMap.mpr ⟨s.live,by simp [State.acts],hit⟩)
  rw [← List.count_eq_zero,Calls.actCount,(Nat.add_eq_zero_iff.mp active).1,List.count_eq_zero.mpr outside]

theorem Fresh.push {dst : Option Nat} {args : List Arg} {ghosts : List Spec} {i : Nat} {x : Tag}
    (seen : Fresh k s) (books : k ∉ Calls.engine.books s)
    (called : call p s dst i args ghosts = .ok d) (stack : d.data.tags = x :: s.tags) :
    Fresh k d.data := by
  simp only [call,bindOk,mustOk,reqOk,pureOk,Prod.exists] at called
  obtain ⟨_,_,_,_,vs,_,_,_,given,_,_,_,_,rfl⟩ := called
  have away := borrowedAll given (seen.clear books)
  simp only [State.tags,State.acts,List.map_cons,List.cons.injEq] at stack
  intro tag mem v member
  simp only [State.tags,State.acts,List.map_cons] at mem
  rcases List.mem_cons.mp mem with rfl | rest
  · obtain ⟨i,_,hit⟩ := List.mem_map.mp member
    have inside := List.mem_of_getElem? hit
    rcases List.mem_append.mp inside with actual | filler
    · exact fun owner => away (List.mem_flatMap.mpr ⟨v,actual,owner⟩)
    rw [List.eq_of_mem_replicate filler,Raw.Full.noHole]
    simp
  rw [stack.2.1] at rest
  exact seen tag rest v member

#print axioms fresh
#print axioms Fresh.clear
#print axioms Fresh.push
end Makoto.S1.Cooperative.Network.Typed.Rejoin
