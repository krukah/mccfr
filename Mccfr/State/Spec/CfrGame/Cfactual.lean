import Mccfr.State.Spec.CfrGame.Induction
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

/-- At a chance node, counterfactual values pass to the children, scaled by the odds. -/
theorem
  cfactual_chance
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (other    : ℝ)
    (info     : Info)
    (edge     : Menu info)
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
  :
    (chance odds child).cfactual strategy seat other info edge =
    ∑ e, (child e).cfactual strategy seat (other * odds.density e) info edge
  :=
    by
    simp [cfactual]

/-- At its own node, an edge's value: the others' reach times what the edge leads to, plus below. -/
theorem
  cfactual_self
    (strategy : Strategy Info)
    (other    : ℝ)
    (node     : Info)
    (edge     : Menu node)
    (child    : Menu node → CfrGame Info)
  :
    (choice node child).cfactual strategy (CfrInfo.seat node) other node edge =
    other * (child edge).value strategy (CfrInfo.seat node) +
    ∑ a, (child a).cfactual strategy (CfrInfo.seat node) other node edge
  :=
    by
    simp [cfactual]

/-- At a node the seat owns, another infoset's values are its children's. -/
theorem
  cfactual_owned
    (strategy : Strategy Info)
    (other    : ℝ)
    (info     : Info)
    (edge     : Menu info)
    {node     : Info}
    (child    : Menu node → CfrGame Info)
    (moved    : info ≠ node)
  :
    (choice node child).cfactual strategy (CfrInfo.seat node) other info edge =
    ∑ a, (child a).cfactual strategy (CfrInfo.seat node) other info edge
  :=
    by
    simp [
      cfactual,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the seat does not own, values pass to the children, scaled by the strategy. -/
theorem
  cfactual_other
    (strategy : Strategy Info)
    {seat     : Fin 2}
    (other    : ℝ)
    (info     : Info)
    (edge     : Menu info)
    {node     : Info}
    (child    : Menu node → CfrGame Info)
    (distinct : CfrInfo.seat node ≠ seat)
  :
    (choice node child).cfactual strategy seat other info edge =
    ∑ a, (child a).cfactual strategy seat (other * (strategy node).density a) info edge
  :=
    by
    simp [
      cfactual,
      distinct
    ]

/-- Below `game`, `seat`'s counterfactual values stay empty at `info`, another seat's infoset. -/
def
  Silent
    (strategy : Strategy Info)
    (info     : Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    Prop
  :=
    CfrInfo.seat info ≠ seat →
    ∀ other, game.cfactual strategy seat other info = 0

theorem
  silent_ending
    {strategy : Strategy Info}
    {info     : Info}
    {seat     : Fin 2}
    (payoff   : ℝ)
  :
    (ending payoff).Silent strategy info seat
  :=
    fun _ _ => rfl

theorem
  silent_chance
    {strategy : Strategy Info}
    {info     : Info}
    {seat     : Fin 2}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, (child e).Silent strategy info seat)
  :
    (chance odds child).Silent strategy info seat
  :=
    by
    intro distinct _
    simp [
      cfactual,
      fun e => previous e distinct
    ]

theorem
  silent_owned
    {strategy : Strategy Info}
    {info     : Info}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (previous : ∀ a, (child a).Silent strategy info (CfrInfo.seat node))
  :
    (choice node child).Silent strategy info (CfrInfo.seat node)
  :=
    by
    intro distinct _
    have moved : info ≠ node := fun same => distinct (same ▸ rfl)
    simp [
      cfactual,
      Pi.single_eq_of_ne moved,
      fun a => previous a distinct
    ]

theorem
  silent_other
    {strategy : Strategy Info}
    {info     : Info}
    {seat     : Fin 2}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (theirs   : CfrInfo.seat node ≠ seat)
    (previous : ∀ a, (child a).Silent strategy info seat)
  :
    (choice node child).Silent strategy info seat
  :=
    by
    intro distinct _
    simp [
      cfactual,
      theirs,
      fun a => previous a distinct
    ]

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
    seat_induction
      (motive := fun seat game => game.Silent strategy info seat)
      silent_ending
      silent_chance
      silent_owned
      silent_other
      seat
      game
      distinct

/-- Below `game`, counterfactual values scale with the others' reach. -/
def
  Scales
    (strategy : Strategy Info)
    (scale    : ℝ)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    Prop
  :=
    ∀ other,
            game.cfactual strategy seat (other * scale) =
    scale • game.cfactual strategy seat other

theorem
  scales_ending
    {strategy : Strategy Info}
    {scale    : ℝ}
    {seat     : Fin 2}
    (payoff   : ℝ)
  :
    (ending payoff).Scales strategy scale seat
  :=
    by
    intro _
    simp [cfactual]

theorem
  scales_chance
    {strategy : Strategy Info}
    {scale    : ℝ}
    {seat     : Fin 2}
    (odds     : Simplex Edge)
    (child    : Edge → CfrGame Info)
    (previous : ∀ e, (child e).Scales strategy scale seat)
  :
    (chance odds child).Scales strategy scale seat
  :=
    by
    unfold Scales at previous ⊢
    intro _
    simp only [
        cfactual,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

theorem
  scales_owned
    {strategy : Strategy Info}
    {scale    : ℝ}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (previous : ∀ a, (child a).Scales strategy scale (CfrInfo.seat node))
  :
    (choice node child).Scales strategy scale (CfrInfo.seat node)
  :=
    by
    unfold Scales at previous ⊢
    intro _
    simp only [
        cfactual,
        ↓reduceIte,
        smul_add,
        Finset.smul_sum,
        previous,
      ← Pi.single_smul
    ]
    congr 2
    funext a
    simp only [
      Pi.smul_apply,
      smul_eq_mul
    ]
    ring

theorem
  scales_other
    {strategy : Strategy Info}
    {scale    : ℝ}
    {seat     : Fin 2}
    (node     : Info)
    (child    : Menu node → CfrGame Info)
    (theirs   : CfrInfo.seat node ≠ seat)
    (previous : ∀ a, (child a).Scales strategy scale seat)
  :
    (choice node child).Scales strategy scale seat
  :=
    by
    unfold Scales at previous ⊢
    intro _
    simp only [
        cfactual,
        theirs,
        ↓reduceIte,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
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
    seat_induction
      (motive := fun seat game => game.Scales strategy scale seat)
      scales_ending
      scales_chance
      scales_owned
      scales_other
      seat
      game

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
    · simp only [
        Prod.fst_sum,
        Prod.smul_fst,
        cfactual_mul
      ]
    · simp only [
        Prod.snd_sum,
        Prod.smul_snd,
        smul_eq_mul
      ]

end CfrGame
