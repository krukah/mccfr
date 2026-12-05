import Mccfr.Memory.Current
import Mccfr.Regret.Gain
namespace Memory

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Add each infoset's gain to its regret, and its reach-weighted policy to its weight. Rust: `Solver::apply`. -/
noncomputable def
  update
    (memory : Memory I)
    (flow   : Table I)
    (reach  : I → ℝ)
  :
    Memory I
  where
    regret info := memory.regret info + Regret.gain (memory.current info) (flow info)
    weight info := memory.weight info + reach info • (memory.current info).density

end Memory
