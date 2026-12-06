import Mccfr.Extensive.Scaled
namespace Extensive

/-- The first `epochs` linear weights total `epochs (epochs + 1) / 2`. -/
theorem
  sum_range_add_one
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) = epochs * (epochs + 1) / 2
  :=
    by
    induction epochs with
    | zero =>
      simp
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous
      ]
      push_cast
      ring

/-- The first `epochs` squared linear weights total `epochs (epochs + 1) (2 epochs + 1) / 6`. -/
theorem
  sum_range_add_one_sq
    (epochs : ℕ)
  :
    ∑ t ∈ Finset.range epochs, ((t : ℝ) + 1) ^ 2 = (epochs : ℝ) * (epochs + 1) * (2 * epochs + 1) / 6
  :=
    by
    induction epochs with
    | zero =>
      simp
    | succ epoch previous =>
      rw [
        Finset.sum_range_succ,
        previous
      ]
      push_cast
      ring

end Extensive
