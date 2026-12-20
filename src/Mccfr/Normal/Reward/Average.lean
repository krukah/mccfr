import Mccfr.Normal.Reward.SelfPlay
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
  averageStrategy
    (reward : Reward Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex Row × Simplex Col
  :=
    (Simplex.uniform.bind fun t : Fin epochs => (reward.selfPlay t).1,
     Simplex.uniform.bind fun t : Fin epochs => (reward.selfPlay t).2)

/-- At either turn, the tree's average strategy is self-play's average. -/
theorem
  policy_averageStrategy
    {X      : Type*}
    {turn   : Turn Row Col}
    (reward : Reward Row Col)
    (equiv  : X ≃ Menu turn)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Turn.policy equiv (reward.extensive.cfrVanilla epochs).averageStrategy =
    Simplex.uniform.bind fun t : Fin epochs => Turn.policy equiv (reward.extensive.played t)
  :=
    by
    refine Simplex.eq_of_density_eq (funext fun x => ?_)
    have scaled :=
      (reward.extensive.accumulates_cfrVanilla epochs).averageStrategy_density_mul_sum (fun _ => zero_le_one) turn
        (equiv x)
    rw [
      Simplex.density_uniform_bind,
      Finset.expect_eq_sum_div_card,
      Fin.sum_univ_eq_sum_range (fun t => (Turn.policy equiv (reward.extensive.played t)).density x)
    ]
    field_simp
    simpa [
      extensive,
      Strategy.reach_nil,
      Turn.policy,
      Simplex.density_map_equiv
    ] using scaled

end Normal.Reward
