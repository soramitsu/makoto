import InnerLocations
import InnerPrimitive
import InnerReplyRows

/-! Connect mask reply tickets to the helper actually reached in the
composite decoder. The outer read override remains in effect on every
earlier guard. Only a successful run through the final helper can
supply a mask to the execution operands. -/
namespace NiuePay.InnerMaskRealized
open InnerPaths InnerMasks
open InnerReplies (Ticket)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
noncomputable section

def lookup (x : Ticket) : Option Decoder :=
  match x.mode with
  | .mask _ => decoders.find? (fun d => d.name == x.decoder)
  | _ => none

def label (x : Ticket) : Option (String × Mode × Code) :=
  match x.mode with
  | .mask mode => some (x.decoder,mode,x.code)
  | _ => none

def row (d : Decoder) := (d.name,d.mode,actual d)

/-- This checks the decoder name, mask variant and complete path code
for every mask ticket in the 4,817 operand program buckets. -/
theorem rows :
    InnerReplies.table.flatten.map label =
      InnerReplies.table.flatten.map (fun x => (lookup x).map row) := by rfl

theorem linked (k : Nat) (b : List Ticket) (x : Ticket) (mode : Mode)
    (found : InnerReplies.table[k]? = some b) (member : x ∈ b)
    (kind : x.mode = .mask mode) :
    ∃ d ∈ decoders, x.decoder = d.name ∧ mode = d.mode ∧ x.code = actual d := by
  have mem : x ∈ InnerReplies.table.flatten :=
    List.mem_flatten.mpr ⟨b,List.mem_of_getElem? found,member⟩
  have ok := List.map_inj_left.mp rows x mem
  simp only [label,lookup,kind] at ok
  cases h : decoders.find? (fun d => d.name == x.decoder) with
  | none => rw [h] at ok; contradiction
  | some d =>
    rw [h] at ok
    simp only [Option.map_some,row,Option.some.injEq,Prod.mk.injEq] at ok
    exact ⟨d,List.mem_of_find?_eq_some h,ok⟩

variable {α : Type}

/-- A primitive read wrapper and the MOPS wrapper cannot intercept
the DecodeBitMasks call. The terminal event has a constant true guard. -/
theorem final_event (m : Machine (InnerHandlers.World α)) (s : Store (InnerHandlers.World α))
    (r : OperandMachine.Registers) (e : InnerHandlers.Ends α)
    (d : Decoder) (mem : d ∈ decoders) :
    source (InnerPrimitive.concrete (InnerHandlers.machine m r e d.name) false) [last d] s =
      onSource s (sourceValue (args d.mode m.lengths.word)) := by
  let h : InnerRequests.Handlers (InnerHandlers.World α) := InnerExpand.install r
    ⟨fun q s => InnerHandlers.sourceEnd e s (InnerHandlers.transfer s q false),
     fun q s => InnerHandlers.cEnd e s (InnerHandlers.transfer s q true)⟩
  exact (last_action m h s d (links d mem)).1

theorem normal (a : InnerRealized.Environment α) (j : Fin 3909)
    (s t : Store (InnerHandlers.World α)) (k : Nat) (b : List Ticket)
    (x : Ticket) (mode : Mode)
    (found : InnerReplies.table[k]? = some b) (member : x ∈ b)
    (code : x.code = InnerChain.bodyAt j) (name : x.decoder = (InnerChain.decoder j).name)
    (kind : x.mode = .mask mode)
    (ok : source (InnerPrimitive.concrete (InnerRealized.atDecoder a j false) false)
      (InnerChain.bodyAt j).early s = .ok t) : Normal mode a.regs.word.toNat := by
  obtain ⟨d,mem,dec,rfl,path⟩ := linked k b x mode found member kind
  rw [← code,path,(links d mem).2,InnerRealized.atDecoder,← name,dec] at ok
  rw [(prior_paths _ _ _ _).1] at ok
  split at ok
  · contradiction
  · rw [final_event _ _ _ _ _ mem] at ok
    change onSource s (sourceValue (args d.mode a.regs.word.toNat)) = .ok t at ok
    cases eq : sourceValue (args d.mode a.regs.word.toNat) with
    | error f => rw [eq] at ok; contradiction
    | ok pair =>
      obtain ⟨x,y⟩ := pair
      exact ⟨x,y,by rw [← result_eq,eq]; rfl⟩

#print axioms rows
#print axioms linked
#print axioms final_event
#print axioms normal
end
end NiuePay.InnerMaskRealized
