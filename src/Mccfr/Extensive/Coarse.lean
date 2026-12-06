import Mccfr.Extensive.Weighted.Nash
import Mccfr.Simplex.Empirical
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A coarse correlated equilibrium up to `epsilon`: when a mediator draws the profile every player follows, no
player expects to gain more than `epsilon` by committing to one comparator before the draw. -/
def
  IsCoarse
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (profiles  : Simplex (Strategy I))
  :
    Prop
  :=
    ∀ comparator player, profiles.mean (extensive.gain comparator player) ≤ epsilon

/-- A mediator with one profile to draw is coarse exactly when no player gains more than `epsilon` from it. -/
theorem
  isCoarse_pure
    {extensive : Extensive I}
    {epsilon   : ℝ}
    {strategy  : Strategy I}
  :
    extensive.IsCoarse epsilon (Simplex.pure strategy) ↔
    ∀ comparator player, extensive.gain comparator player strategy ≤ epsilon
  :=
    by
    simp only [
      IsCoarse,
      Simplex.mean_pure
    ]

/-- A Nash strategy, drawn every time, is a coarse correlated equilibrium. -/
theorem
  isCoarse_pure_of_isNash
    {extensive : Extensive I}
    {epsilon   : ℝ}
    {strategy  : Strategy I}
    (nash      : extensive.IsNash epsilon strategy)
  :
    extensive.IsCoarse epsilon (Simplex.pure strategy)
  :=
    by
    refine isCoarse_pure.mpr fun comparator player => ?_
    have alone := nash (Function.update (fun _ => strategy) player comparator)
    rw [
      gains,
      Fintype.sum_eq_single player fun other distinct => by simp [Function.update_of_ne distinct],
      Function.update_self
    ] at alone
    exact alone

/-- A profile no player gains more than `epsilon` from is Nash up to `epsilon` per player. -/
theorem
  isNash_of_isCoarse_pure
    {extensive : Extensive I}
    {epsilon   : ℝ}
    {strategy  : Strategy I}
    (coarse    : extensive.IsCoarse epsilon (Simplex.pure strategy))
  :
    extensive.IsNash (Fintype.card P * epsilon) strategy
  :=
    by
    intro comparators
    calc extensive.gains comparators strategy
      _ ≤ ∑ _ : P, epsilon           :=
        Finset.sum_le_sum fun player _ => isCoarse_pure.mp coarse (comparators player) player
      _ = Fintype.card P * epsilon := by simp

/-- If no deviation gains a player more than `limit` over the epochs, the epochs' empirical distribution is a
coarse correlated equilibrium up to `limit` over `epochs`. -/
theorem
  isCoarse_empirical_of_le
    {extensive  : Extensive I}
    {strategies : ℕ → Strategy I}
    {epochs     : ℕ}
    [NeZero epochs]
    {limit      : ℝ}
    (limited    : ∀ comparator player,
      ∑ t ∈ Finset.range epochs, extensive.gain comparator player (strategies t) ≤ limit)
  :
    extensive.IsCoarse (limit / epochs) (Simplex.empirical strategies epochs)
  :=
    by
    intro comparator player
    rw [Simplex.mean_empirical]
    exact div_le_div_of_nonneg_right (limited comparator player) (Nat.cast_nonneg epochs)

end Extensive
