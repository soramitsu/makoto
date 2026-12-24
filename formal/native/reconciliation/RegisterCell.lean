import RegisterLifetime
namespace NiuePay.RegisterLife

def simple : List Event := [.reset,.store,.read]
def record : List Event := [.reset,.store,.replace,.read]

theorem projected (ops : List Event) (h : ops = simple ∨ ops = record)
    (name : String) (schedule : List String) : Safe (trace name ops schedule) := by
  apply schedule_safe
  rcases h with rfl | rfl <;> rfl

theorem controls :
    accepts [.reset,.read,.store] = false ∧
    accepts [.store,.read] = false ∧
    accepts [.reset,.replace,.read] = false ∧
    accepts [.reset,.store,.kill,.create,.reset,.store] = false ∧
    walk .dead [.create,.reset,.store,.kill,.kill] = none ∧
    walk .dead [.create,.reset,.store,.kill,.read] = none := by
  decide +kernel

#print axioms projected
#print axioms controls
end NiuePay.RegisterLife
