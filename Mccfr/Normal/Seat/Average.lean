import Mccfr.Normal.Seat
import Mccfr.Simplex.Average
namespace Normal.Seat

variable
  {Row : Type*}
  {Col : Type*}
  [CfrEdge Row]
  [CfrEdge Col]

/-- The seat's mean policy over the first `epochs`. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (seat   : Seat Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Row
  :=
    Simplex.average epochs seat.rows

end Normal.Seat
