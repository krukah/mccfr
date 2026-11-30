import Mccfr.State.Spec.CfrGame.Value
import Mccfr.Table
namespace CfrGame

variable
  {Info : Type*}
  {Edge : Type*}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]

/-- At `seat`'s infosets: each edge's value, weighted by the others' reach. Rust: `Flow::cfactual_value`. -/
noncomputable def
  cfactual
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (other    : ℝ)
    (game     : CfrGame Info)
  :
    Table Info
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).cfactual strategy seat (other * odds.density e)
    | choice info child =>
      if CfrInfo.seat info = seat
      then
        Pi.single info (fun a => other * (child a).value strategy seat) +
        ∑ a, (child a).cfactual strategy seat other
      else
        ∑ a, (child a).cfactual strategy seat (other * (strategy info).density a)

/-- Counterfactual values for `seat` stay empty at the other seat's infosets. -/
theorem
  cfactual_of_ne
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
    (info     : Info)
    (distinct : CfrInfo.seat info ≠ seat)
  :
    ∀ other, game.cfactual strategy seat other info = 0
  :=
    by
    induction game with
    | ending _ =>
      intro other
      rfl
    | chance odds child previous =>
      intro other
      simp only [
        cfactual,
        Finset.sum_apply,
        previous,
        Finset.sum_const_zero
      ]
    | choice node child previous =>
      intro other
      by_cases owned : CfrInfo.seat node = seat
      · have moved : info ≠ node := fun same => distinct (same ▸ owned)
        simp only [
          cfactual,
          owned,
          ↓reduceIte,
          Pi.add_apply,
          Pi.single_eq_of_ne moved,
          Finset.sum_apply,
          previous,
          Finset.sum_const_zero,
          add_zero
        ]
      · simp only [
          cfactual,
          owned,
          ↓reduceIte,
          Finset.sum_apply,
          previous,
          Finset.sum_const_zero
        ]

/-- Counterfactual values scale with the others' reach. -/
theorem
  cfactual_mul
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (scale    : ℝ)
    (game     : CfrGame Info)
  :
    ∀ other,
            game.cfactual strategy seat (other * scale) =
    scale • game.cfactual strategy seat other
  :=
    by
    induction game with
    | ending _ =>
      intro _
      simp [cfactual]
    | chance odds child previous =>
      intro other
      simp only [cfactual, Finset.smul_sum, ← previous, mul_right_comm]
    | choice info child previous =>
      intro other
      by_cases owned : CfrInfo.seat info = seat
      · simp only [cfactual, owned, ↓reduceIte, smul_add, Finset.smul_sum, previous, ← Pi.single_smul]
        congr 2
        funext a
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [cfactual, owned, ↓reduceIte, Finset.smul_sum, ← previous, mul_right_comm]

/-- Drawing a child by `weights` averages to weighting the children. -/
theorem
  sum_smul_cfactual
    {Index    : Type*}
    [Fintype Index]
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (weights  : Index → ℝ)
    (child    : Index → CfrGame Info)
  :
    ∑ i, weights i • ((child i).cfactual strategy seat 1, (child i).value strategy seat) =
    (∑ i, (child i).cfactual strategy seat (1 * weights i),
     ∑ i, weights i * (child i).value strategy seat)
  :=
    by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, cfactual_mul]
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]

end CfrGame
