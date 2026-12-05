import Mccfr.Normal.Reward.Expected
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}

/-- The rewards as the other player sees them: what one player wins, the other pays. -/
abbrev
  flip
    (reward : Reward Row Col)
  :
    Reward Col Row
  :=
    -reward.transpose

theorem
  expected_flip
    [Fintype Row]
    [Fintype Col]
    (reward : Reward Row Col)
    (row    : Simplex Row)
    (col    : Simplex Col)
  :
     reward.flip.expected col row =
    -reward.expected row col
  :=
    by
    rw [
      expected,
      expected,
      Matrix.neg_mulVec,
      dotProduct_neg,
      Matrix.mulVec_transpose,
      dotProduct_comm,
      Matrix.dotProduct_mulVec
    ]

end Normal.Reward
