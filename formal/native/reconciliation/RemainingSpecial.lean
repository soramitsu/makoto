import RemainingComputed
namespace NiuePay.RemainingSpecial
open RemainingEffect RemainingComputed RemainingRanges OperandSites
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section

structure SiteProof where
  row : Ticket
  zero : row.minimum = 0
  sound : correct row.mode row.program

def sites : List SiteProof := [
  ⟨⟨⟨696,by decide⟩,.duplicateQ,0,dup 128 (by decide),by rfl⟩,rfl,
    duplicate 128 (by decide) (by decide)⟩,
  ⟨⟨⟨697,by decide⟩,.duplicateQ,0,dup 256 (by decide),by rfl⟩,rfl,
    duplicate 256 (by decide) (by decide)⟩,
  ⟨⟨⟨698,by decide⟩,.duplicateQ,0,dup 512 (by decide),by rfl⟩,rfl,
    duplicate 512 (by decide) (by decide)⟩,
  ⟨⟨⟨699,by decide⟩,.duplicateQ,0,dup 1024 (by decide),by rfl⟩,rfl,
    duplicate 1024 (by decide) (by decide)⟩,
  ⟨⟨⟨700,by decide⟩,.duplicateQ,0,dup 2048 (by decide),by rfl⟩,rfl,
    duplicate 2048 (by decide) (by decide)⟩,
  ⟨⟨⟨3999,by decide⟩,.rotate,0,xar 128 8 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 128 8 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4000,by decide⟩,.rotate,0,xar 256 8 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 256 8 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4001,by decide⟩,.rotate,0,xar 512 8 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 512 8 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4002,by decide⟩,.rotate,0,xar 1024 8 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 1024 8 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4003,by decide⟩,.rotate,0,xar 2048 8 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 2048 8 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4004,by decide⟩,.rotate,0,xar 128 16 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 128 16 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4005,by decide⟩,.rotate,0,xar 256 16 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 256 16 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4006,by decide⟩,.rotate,0,xar 512 16 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 512 16 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4007,by decide⟩,.rotate,0,xar 1024 16 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 1024 16 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4008,by decide⟩,.rotate,0,xar 2048 16 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 2048 16 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4009,by decide⟩,.rotate,0,xar 128 32 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 128 32 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4010,by decide⟩,.rotate,0,xar 256 32 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 256 32 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4011,by decide⟩,.rotate,0,xar 512 32 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 512 32 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4012,by decide⟩,.rotate,0,xar 1024 32 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 1024 32 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4013,by decide⟩,.rotate,0,xar 2048 32 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 2048 32 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4014,by decide⟩,.rotate,0,xar 128 64 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 128 64 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4015,by decide⟩,.rotate,0,xar 256 64 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 256 64 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4016,by decide⟩,.rotate,0,xar 512 64 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 512 64 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4017,by decide⟩,.rotate,0,xar 1024 64 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 1024 64 (by decide) (by decide) (by decide) (by decide)⟩,
  ⟨⟨⟨4018,by decide⟩,.rotate,0,xar 2048 64 (by decide) (by decide),by rfl⟩,rfl,
    RemainingComputed.rotate 2048 64 (by decide) (by decide) (by decide) (by decide)⟩]

def targets := (bindings.filterMap id).filter fun b => !ordinary b

theorem tied : sites.map (fun t => key t.row) = targets.map code := by rfl

theorem coverage :
    targets.length = 25 ∧
    (targets.map fun b => b.target.arity).sum = 125 ∧
    (targets.filter fun b => b.target.source == Mode.duplicateQ).length = 5 ∧
    (targets.filter fun b => b.target.source == Mode.rotate).length = 20 := by decide +kernel

theorem safe (p : SiteProof) : Safe p.row := fun r _ => p.sound r

theorem supply (b : Binding) (here : b ∈ bindings.filterMap id) (special : ¬ordinary b = true) :
    ∃ p ∈ sites, p.row.number.val = b.program ∧ p.row.mode = b.target.source := by
  have mem : code b ∈ sites.map (fun t => key t.row) := by
    rw [tied]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨here,by simp [special]⟩)
  obtain ⟨p,h,eq⟩ := List.mem_map.mp mem
  exact ⟨p,h,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem certified (r : OperandMachine.Registers) (d : InnerJoin.Decoder) (i : Nat)
    (b : Binding) (atSite : bindings[d.offset+i]? = some (some b))
    (special : ¬ordinary b = true) :
    ∀ (lt : i < d.count),
      let p := InnerJoin.lookup d ⟨i,lt⟩
      ∀ (ok : atCall p r) (args : Args),
        (∀ c, evaluate p r ok c = some (.invoke args)) → valid args b.target.source := by
  have here : b ∈ bindings.filterMap id :=
    List.mem_filterMap.mpr ⟨some b,List.mem_of_getElem? atSite,rfl⟩
  obtain ⟨q,_,num,mode⟩ := supply b here special
  intro lt p ok args outputs
  have pos : q.row.number = p.index := Fin.ext (num.trans (RemainingEffect.site d ⟨i,lt⟩ b atSite).1)
  have eq : p.program = q.row.program := by
    have out := q.row.same
    rw [pos] at out
    exact out
  rw [← mode]
  exact domain p r q.row (safe q) (by rw [q.zero]; exact Nat.zero_le _) eq ok args outputs

#print axioms tied
#print axioms coverage
#print axioms safe
#print axioms supply
#print axioms certified
end
end NiuePay.RemainingSpecial
