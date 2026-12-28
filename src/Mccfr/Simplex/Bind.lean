import Mccfr.Simplex.Map
import Mccfr.Simplex.Pure
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}
  {Third : Type*}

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
    (Convexity.StdSimplex.weights_join _).trans
      (Finsupp.sum_mapDomain_index (fun d => zero_smul ℝ d.weights) (fun d _ _ => add_smul _ _ d.weights))

/-- Drawing from a sure thing is the draw it leads to. -/
theorem
  pure_bind
    (value : V)
    (next  : V → Simplex Other)
  :
    (pure value).bind next = next value
  :=
    by
    refine Convexity.StdSimplex.weights_inj.mp ?_
    simp [
      weights_bind,
      pure,
      Convexity.StdSimplex.single
    ]

/-- Drawing and returning a sure thing of a function of the draw relabels the draw. -/
theorem
  bind_pure_comp
    (function : V → Other)
    (lottery  : Simplex V)
  :
    lottery.bind (fun v => pure (function v)) = lottery.map function
  :=
    by
    refine Convexity.StdSimplex.weights_inj.mp ?_
    simp [
      weights_bind,
      pure,
      map,
      Convexity.StdSimplex.single,
      Convexity.StdSimplex.map,
      Finsupp.mapDomain
    ]

/-- A sure thing, relabelled, is still sure. -/
theorem
  map_pure
    (function : V → Other)
    (value    : V)
  :
    (pure value).map function = pure (function value)
  :=
    (bind_pure_comp function (pure value)).symm.trans (pure_bind value fun v => pure (function v))

/-- Two draws in a row nest either way. -/
theorem
  bind_assoc
    (lottery : Simplex V)
    (next    : V → Simplex Other)
    (last    : Other → Simplex Third)
  :
    (lottery.bind next).bind last = lottery.bind fun v => (next v).bind last
  :=
    by
    refine Convexity.StdSimplex.weights_inj.mp ?_
    simp [
      weights_bind,
      Finsupp.sum_sum_index,
      add_smul,
      Finsupp.sum_smul_index',
      mul_smul,
      Finsupp.smul_sum
    ]

end Simplex
