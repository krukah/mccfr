import Mccfr.Simplex.Map
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- Draw from `lottery`, then from what its value leads to. -/
noncomputable def
  bind
    (lottery : Simplex V)
    (next    : V → Simplex Other)
  :
    Simplex Other
  :=
    (lottery.map next).join

/-- What a bind weighs: each first value's weight times the second lottery's. -/
theorem
  weights_bind
    (lottery : Simplex V)
    (next    : V → Simplex Other)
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

end Simplex
