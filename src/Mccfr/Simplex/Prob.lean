import Mccfr.Simplex.Support
namespace Simplex

variable
  {V : Type*}

/-- The probability that a draw satisfies `event`: the mean of its indicator. -/
noncomputable def
  prob
    (lottery : Simplex V)
    (event   : V → Prop)
  :
    ℝ
  :=
    lottery.mean ((Set.ofPred event).indicator 1)

/-- An event that implies another on every draw is no more probable. -/
theorem
  prob_mono
    (lottery : Simplex V)
    {former  : V → Prop}
    {latter  : V → Prop}
    (implies : ∀ v ∈ lottery.support, former v → latter v)
  :
    lottery.prob former ≤ lottery.prob latter
  :=
    by
    refine lottery.mean_mono fun v drawn => ?_
    by_cases first : former v
    · simp [
        first,
        implies v drawn first
      ]
    · by_cases second : latter v
      · simp [
          first,
          second
        ]
      · simp [
          first,
          second
        ]

/-- An event no draw satisfies has no probability. -/
theorem
  prob_nonpos
    (lottery : Simplex V)
    {event   : V → Prop}
    (never   : ∀ v ∈ lottery.support, ¬ event v)
  :
    lottery.prob event ≤ 0
  :=
    lottery.mean_le_of_forall_le fun v drawn => by simp [never v drawn]

/-- Markov's inequality: a nonnegative measure reaches `level` with probability at most its mean over `level`. -/
theorem
  mul_prob_le_mean
    (lottery : Simplex V)
    {measure : V → ℝ}
    (semipos : ∀ v, 0 ≤ measure v)
    (level   : ℝ)
  :
    level * lottery.prob (fun v => level ≤ measure v) ≤ lottery.mean measure
  :=
    by
    rw [
        prob,
      ← smul_eq_mul,
      ← map_smul
    ]
    refine lottery.mean_mono fun v _ => ?_
    by_cases reached : level ≤ measure v
    · simp [reached]
    · simp [
        reached,
        semipos v
      ]

end Simplex
