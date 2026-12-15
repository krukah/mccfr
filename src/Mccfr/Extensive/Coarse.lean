import Mccfr.Extensive.Nash
import Mccfr.Simplex.Empirical
namespace Extensive

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Info I E P]
  (extensive : Extensive I)
  {epsilon : ℝ}
  {strategy : Strategy I}

/-- A coarse correlated equilibrium up to `epsilon`: when a mediator draws the profile every player follows, no
player expects to gain more than `epsilon` by committing to one comparator before the draw. -/
def
  IsCoarse
    (epsilon  : ℝ)
    (profiles : Simplex (Strategy I))
  :
    Prop
  :=
    ∀ comparator player, profiles.mean (extensive.gain comparator player) ≤ epsilon

/-- A mediator with one profile to draw is coarse exactly when no player gains more than `epsilon` from it. -/
theorem
  isCoarse_pure
    {extensive : Extensive I}
  :
    extensive.IsCoarse epsilon (Simplex.pure strategy) ↔
    ∀ comparator player, extensive.gain comparator player strategy ≤ epsilon
  :=
    by
    simp only [
      IsCoarse,
      Simplex.mean_pure
    ]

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
