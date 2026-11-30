import Mccfr.Memory.Current
import Mccfr.Regret.Gain
namespace Memory

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Add each infoset's gain to its regret, and its reach-weighted policy to its weight. Rust: `Solver::apply`. -/
noncomputable def
  update
    (memory : Memory Info)
    (flow   : Table Info)
    (reach  : Info → ℝ)
  :
    Memory Info
  where
    regret info := memory.regret info + Regret.gain (memory.current info) (flow info)
    weight info := memory.weight info + reach info • (memory.current info).density

end Memory
