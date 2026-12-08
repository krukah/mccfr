import Mccfr.Normal.Reward.Game
import Mccfr.Extensive.Weighted.Average
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Simultaneous regret-matching self-play: each epoch's mixed strategies, as vanilla CFR plays them on the tree. -/
noncomputable def
  solve
    (reward : Reward Row Col)
    (epoch  : ℕ)
  :
    Simplex Row × Simplex Col
  :=
    (Turn.policy Turn.rows (reward.extensive.played epoch),
     Turn.policy Turn.cols (reward.extensive.played epoch))

/-- Neither player has moved before its infoset, so every epoch reaches it. -/
theorem
  reach_past_extensive
    (reward   : Reward Row Col)
    (strategy : Strategy (Turn Row Col))
    (turn     : Turn Row Col)
  :
    strategy.reach (reward.extensive.past turn) = 1
  :=
    strategy.reach_nil

/-- At either turn, the average strategy's policy is the uniform mean of the epochs' policies. -/
theorem
  density_policy_average
    {X      : Type*}
    {turn   : Turn Row Col}
    (reward : Reward Row Col)
    (equiv  : X ≃ Menu turn)
    (epochs : ℕ)
    [NeZero epochs]
    (x      : X)
  :
    (Turn.policy equiv (reward.extensive.solve epochs).average).density x =
    Finset.univ.expect fun t : Fin epochs => (Turn.policy equiv (reward.extensive.played t)).density x
  :=
    by
    have scaled := (reward.extensive.weighted_solve epochs).scaled.average_density_mul_sum (fun _ => zero_le_one) turn
      (equiv x)
    simp only [
      reach_past_extensive,
      one_mul,
      Finset.sum_const,
      Finset.card_range,
      nsmul_eq_mul,
      mul_one
    ] at scaled
    rw [
      Finset.expect_eq_sum_div_card,
      Finset.card_univ,
      Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun t => (Turn.policy equiv (reward.extensive.played t)).density x),
      eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne epochs))
    ]
    simpa [
      Turn.policy,
      Simplex.density_map_equiv
    ] using scaled

end Normal.Reward
