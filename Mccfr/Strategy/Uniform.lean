import Mccfr.Simplex.Uniform
import Mccfr.Strategy
namespace Strategy

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]

/-- Equal weight on every legal edge, at every infoset. -/
noncomputable def
  uniform
  :
    Strategy I
  :=
    fun _ => Simplex.uniform

instance
  :
    Nonempty (Strategy I)
  :=
    ⟨uniform⟩

end Strategy
