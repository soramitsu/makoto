-- Generated from context::apply_implications by context_implications.py.
namespace NativeProof.ContextImplication

inductive Op where
  | imp | conj | disj
deriving DecidableEq

def extendStep [DecidableEq α] (parts : α → Option (Op × α × α))
    (known : List α) (h : α) : Option (α × α) :=
  match parts h with
  | some (.imp, a, b) =>
      if a ∈ known ∧ b ∉ known then some (b, b) else none
  | _ => none

def scan [DecidableEq α] (parts : α → Option (Op × α × α))
    (known : List α) (used : Nat) : List α → List α
  | [] => []
  | h :: hs =>
      match extendStep parts known h with
      | none => scan parts known used hs
      | some (added, fact) =>
          fact :: (if used + 1 ≥ 128 then [] else scan parts (added :: known) (used + 1) hs)

def extend [DecidableEq α] (parts : α → Option (Op × α × α)) (hyps : List α) : List α :=
  if hyps.length ≥ 128 then hyps else hyps ++ scan parts hyps hyps.length hyps

end NativeProof.ContextImplication
