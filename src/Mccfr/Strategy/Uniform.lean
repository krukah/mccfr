import Mccfr.Simplex.Uniform
import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- Equal weight on every legal edge, at every infoset. -/
noncomputable def
  uniform
  :
    Strategy I
  :=
    fun _ => Simplex.uniform

end Strategy
