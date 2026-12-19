import Bridge.Bridge.Step

namespace Bridge

variable
  [Info I E P]
  [DecidableEq E]

/-- A realized step from a chance node takes one of its edges. -/
theorem
  exists_cons_of_mem_support_step_roll
    (game     : Game I)
    {path     : List E}
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game path = Game.roll odds child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ e, target = e :: path
  :=
    by
    rw [
      step_roll game here,
      PMF.support_map
    ] at realized
    obtain ⟨e, _, extended⟩ := realized
    exact ⟨e, extended.symm⟩

/-- A realized step from a chance node takes an edge of positive odds. -/
theorem
  exists_drawn_of_mem_support_step_roll
    (game     : Game I)
    {path     : List E}
    {odds     : Simplex E}
    {child    : E → Game I}
    (here     : sub game path = Game.roll odds child)
    (joint    : { joint : P → Option E // (execution game).Legal path joint })
    {target   : List E}
    (realized : target ∈ ((execution game).step path joint).support)
  :
    ∃ e : { e : E // odds.density e ≠ 0 }, target = e.1 :: path
  :=
    by
    rw [
      step_roll game here,
      PMF.support_map
    ] at realized
    obtain ⟨e, drawn, extended⟩ := realized
    exact ⟨⟨e, (mem_support_pmf odds e).mp drawn⟩, extended.symm⟩

end Bridge
