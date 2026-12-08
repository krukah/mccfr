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
    Simplex.eq_of_density_eq (funext fun x =>
      (reward.density_policy_average equiv epochs x).trans (Simplex.density_uniform_bind _ x).symm)

end Normal.Reward
