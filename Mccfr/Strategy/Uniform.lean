import Mccfr.Simplex.Uniform
import Mccfr.Strategy
namespace Strategy

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]

/-- Equal weight on every legal edge, at every infoset. -/
noncomputable def
  uniform
  :
    Strategy Info
  :=
    fun _ => Simplex.uniform

instance
  :
    Nonempty (Strategy Info)
  :=
    ⟨uniform⟩

end Strategy
