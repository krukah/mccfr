import Mccfr.Lottery.Map
namespace Lottery

variable
  {Value : Type*}
  {Other : Type*}

/-- Draw from `lottery`, then from what its value leads to. -/
noncomputable def
  bind
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
  :
    Lottery Other
  :=
    (lottery.map next).join

/-- What a bind weighs: each first value's weight times the second lottery's. -/
theorem
  weights_bind
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
  :
    (lottery.bind next).weights = lottery.weights.sum fun v r => r • (next v).weights
  :=
    by
    rw [
      bind,
      Convexity.StdSimplex.weights_join,
      map,
      Convexity.StdSimplex.weights_map
    ]
    exact Finsupp.sum_mapDomain_index (fun d => zero_smul ℝ d.weights) (fun d _ _ => add_smul _ _ d.weights)

theorem
  expect_bind
    [AddCommGroup Other]
    [Module ℝ Other]
    (lottery : Lottery Value)
    (next    : Value → Lottery Other)
  :
    (lottery.bind next).expect = lottery.weights.sum fun v r => r • (next v).expect
  :=
    by
    rw [
      expect,
      weights_bind,
      map_finsuppSum
    ]
    simp [expect]

end Lottery
