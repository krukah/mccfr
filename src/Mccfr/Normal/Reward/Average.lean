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
    refine Convexity.StdSimplex.ext (Finsupp.ext fun x => ?_)
    have tree := reward.density_policy_average equiv epochs x
    have draw := Simplex.density_uniform_bind (fun t : Fin epochs => Turn.policy equiv (reward.extensive.played t)) x
    rw [
      Finset.expect_eq_sum_div_card,
      Finset.card_range
    ] at tree
    rw [
      Finset.expect_eq_sum_div_card,
      Fin.sum_univ_eq_sum_range (fun t => (Turn.policy equiv (reward.extensive.played t)).density x),
      Finset.card_univ,
      Fintype.card_fin
    ] at draw
    exact tree.trans draw.symm

end Normal.Reward
