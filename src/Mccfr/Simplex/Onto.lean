import Mccfr.Simplex.Support
namespace Simplex

/-- A lottery that only draws values of a function is some lottery's draw through it. -/
theorem
  exists_map_eq
    {V        : Type*}
    {Other    : Type*}
    [Nonempty V]
    (function : V → Other)
    (lottery  : Simplex Other)
    (within   : ∀ other ∈ lottery.support, other ∈ Set.range function)
  :
    ∃ source : Simplex V, source.map function = lottery
  :=
    by
    refine ⟨lottery.map (Function.invFun function), Convexity.StdSimplex.weights_inj.mp ?_⟩
    calc ((lottery.map (Function.invFun function)).map function).weights
      _ = (lottery.map (function ∘ Function.invFun function)).weights :=
        congrArg _ (Convexity.StdSimplex.map_map _ _ _)
      _ = lottery.weights.mapDomain id                                :=
        Finsupp.mapDomain_congr fun other drawn => Function.invFun_eq (within other (Finsupp.mem_support_iff.mp drawn))
      _ = lottery.weights                                             := Finsupp.mapDomain_id

end Simplex
