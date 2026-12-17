import Mccfr.Simplex
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

/-- The same draw, its value transformed by `function`. -/
noncomputable def
  map
    (function : V → Other)
    (lottery  : Simplex V)
  :
    Simplex Other
  :=
    Convexity.StdSimplex.map function lottery

/-- Relabelling the values by an equivalence relabels the probabilities. -/
theorem
  density_map_equiv
    (equiv   : V ≃ Other)
    (lottery : Simplex V)
    (other   : Other)
  :
    (lottery.map equiv).density other = lottery.density (equiv.symm other)
  :=
    Finsupp.mapDomain_equiv_apply lottery.weights other

/-- Relabelling there and back changes nothing. -/
theorem
  map_symm_map
    (equiv   : V ≃ Other)
    (lottery : Simplex V)
  :
    (lottery.map equiv).map equiv.symm = lottery
  :=
    by
    calc (lottery.map equiv).map equiv.symm
      _ = lottery.map (equiv.symm ∘ equiv) := Convexity.StdSimplex.map_map _ _ _
      _ = lottery.map id                   := by rw [Equiv.symm_comp_self]
      _ = lottery                          := Convexity.StdSimplex.map_id lottery

end Simplex
