import Mccfr.Normal.Reward.Solve
import Mccfr.Simplex.Uniform
namespace Normal.Reward

variable
  {Row : Type*}
  {Col : Type*}
  [Fintype Row]
  [Fintype Col]
  [Nonempty Row]
  [Nonempty Col]

/-- Self-play's average: draw one of the first `epochs` epochs uniformly, then play its strategies. -/
noncomputable def
  average
    (reward : Reward Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Row × Simplex Col
  :=
    (Simplex.uniform.bind fun t : Fin epochs => (reward.solve t).1,
     Simplex.uniform.bind fun t : Fin epochs => (reward.solve t).2)

/-- At either turn, the tree's average strategy is self-play's average. -/
theorem
  policy_average
    {X      : Type*}
    {turn   : Turn Row Col}
    (reward : Reward Row Col)
    (equiv  : X ≃ Menu turn)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Turn.policy equiv (reward.extensive.solve epochs).average =
    Simplex.uniform.bind fun t : Fin epochs => Turn.policy equiv (reward.extensive.played t)
  :=
    by
    refine Simplex.eq_of_density_eq (funext fun x => ?_)
    have scaled := (reward.extensive.weighted_solve epochs).average_density_mul_sum (fun _ => zero_le_one) turn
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
      Simplex.density_uniform_bind,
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
