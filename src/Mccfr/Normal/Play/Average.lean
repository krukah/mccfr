import Mccfr.Normal.Play
import Mccfr.Simplex.Average
namespace Normal.Play

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]

/-- The row player's mean policy over the first `epochs`. Rust: `Profile::averaged_strategy`. -/
noncomputable abbrev
  average
    (play   : Play Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Row
  :=
    Simplex.average epochs play.rows

end Normal.Play
