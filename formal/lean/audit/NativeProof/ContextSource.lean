/- Generated from the Rust context simplifier by context_rules.py. -/
namespace NativeProof.ContextSubstitution

def visitsQuantifier (isOuter : Bool) : Bool := !isOuter
def learnedRelation (l r : α) : Prop := l = r
def splitRelation (p q : Prop) : Prop := p ∧ q

end NativeProof.ContextSubstitution
