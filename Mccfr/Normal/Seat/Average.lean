import Mccfr.Normal.Seat
import Mccfr.Simplex.Average
namespace Normal.Seat

variable
  {Hero : Type*}
  {Vill : Type*}
  [CfrEdge Hero]
  [CfrEdge Vill]

/-- The seat's mean policy over the first `epochs`. Rust: `Profile::averaged_strategy`. -/
noncomputable def
  average
    (seat   : Seat Hero Vill)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Hero
  :=
    Simplex.average epochs seat.heros

end Normal.Seat
