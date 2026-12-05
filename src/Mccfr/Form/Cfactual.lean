import Mccfr.Form.Induction
import Mccfr.Form.Value
import Mccfr.Table
namespace Form

variable
  {I : Type*}
  {E : Type*}
  [Fintype E]
  [Info I E]
  [DecidableEq I]

/-- At `seat`'s infosets: each edge's value, weighted by the others' reach. Rust: `Flow::cfactual_value`. -/
noncomputable def
  cfactual
    (strategy : Strategy I)
    (seat     : Fin 2)
    (other    : ℝ)
    (game     : Form I)
  :
    Table I
  :=
    match game with
    | ending _ =>
      0
    | chance odds child =>
      ∑ e, (child e).cfactual strategy seat (other * odds.density e)
    | choice info child =>
      if Info.seat info = seat
      then
        Pi.single info (fun a => other * (child a).value strategy seat) +
        ∑ a, (child a).cfactual strategy seat other
      else
        ∑ a, (child a).cfactual strategy seat (other * (strategy info).density a)

/-- At a chance node, counterfactual values pass to the children, scaled by the odds. -/
theorem
  cfactual_chance
    (strategy : Strategy I)
    (seat     : Fin 2)
    (other    : ℝ)
    (info     : I)
    (edge     : Menu info)
    (odds     : Simplex E)
    (child    : E → Form I)
  :
    (chance odds child).cfactual strategy seat other info edge =
    ∑ e, (child e).cfactual strategy seat (other * odds.density e) info edge
  :=
    by
    simp [cfactual]

/-- At its own node, an edge's value: the others' reach times what the edge leads to, plus below. -/
theorem
  cfactual_self
    (strategy : Strategy I)
    (other    : ℝ)
    (node     : I)
    (edge     : Menu node)
    (child    : Menu node → Form I)
  :
    (choice node child).cfactual strategy (Info.seat node) other node edge =
    other * (child edge).value strategy (Info.seat node) +
    ∑ a, (child a).cfactual strategy (Info.seat node) other node edge
  :=
    by
    simp [cfactual]

/-- At a node the seat owns, another infoset's values are its children's. -/
theorem
  cfactual_myturn
    (strategy : Strategy I)
    (other    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Form I)
    (moved    : info ≠ node)
  :
    (choice node child).cfactual strategy (Info.seat node) other info edge =
    ∑ a, (child a).cfactual strategy (Info.seat node) other info edge
  :=
    by
    simp [
      cfactual,
      Pi.single_eq_of_ne moved
    ]

/-- At a node the seat does not own, values pass to the children, scaled by the strategy. -/
theorem
  cfactual_urturn
    (strategy : Strategy I)
    {seat     : Fin 2}
    (other    : ℝ)
    (info     : I)
    (edge     : Menu info)
    {node     : I}
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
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
    (strategy : Strategy I)
    (info     : I)
    (seat     : Fin 2)
    (game     : Form I)
  :
    Prop
  :=
    Info.seat info ≠ seat →
    ∀ other, game.cfactual strategy seat other info = 0

theorem
  silent_ending
    {strategy : Strategy I}
    {info     : I}
    {seat     : Fin 2}
    (payoff   : ℝ)
  :
    (ending payoff).Silent strategy info seat
  :=
    fun _ _ => rfl

theorem
  silent_chance
    {strategy : Strategy I}
    {info     : I}
    {seat     : Fin 2}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Silent strategy info seat)
  :
    (chance odds child).Silent strategy info seat
  :=
    by
    intro apart _
    simp [
      cfactual,
      fun e => previous e apart
    ]

theorem
  silent_myturn
    {strategy : Strategy I}
    {info     : I}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Silent strategy info (Info.seat node))
  :
    (choice node child).Silent strategy info (Info.seat node)
  :=
    by
    intro apart _
    have moved : info ≠ node := fun same => apart (same ▸ rfl)
    simp [
      cfactual,
      Pi.single_eq_of_ne moved,
      fun a => previous a apart
    ]

theorem
  silent_urturn
    {strategy : Strategy I}
    {info     : I}
    {seat     : Fin 2}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Silent strategy info seat)
  :
    (choice node child).Silent strategy info seat
  :=
    by
    intro apart _
    simp [
      cfactual,
      distinct,
      fun a => previous a apart
    ]

/-- Counterfactual values for `seat` stay empty at the other seat's infosets. -/
theorem
  cfactual_eq_zero_of_ne
    (strategy : Strategy I)
    (seat     : Fin 2)
    (game     : Form I)
    (info     : I)
    (distinct : Info.seat info ≠ seat)
  :
    ∀ other, game.cfactual strategy seat other info = 0
  :=
    seat_induction
      (motive := fun seat game => game.Silent strategy info seat)
      silent_ending
      silent_chance
      silent_myturn
      silent_urturn
      seat
      game
      distinct

/-- Below `game`, counterfactual values scale with the others' reach. -/
def
  Scales
    (strategy : Strategy I)
    (scale    : ℝ)
    (seat     : Fin 2)
    (game     : Form I)
  :
    Prop
  :=
    ∀ other,
            game.cfactual strategy seat (other * scale) =
    scale • game.cfactual strategy seat other

theorem
  scales_ending
    {strategy : Strategy I}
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
    {strategy : Strategy I}
    {scale    : ℝ}
    {seat     : Fin 2}
    (odds     : Simplex E)
    (child    : E → Form I)
    (previous : ∀ e, (child e).Scales strategy scale seat)
  :
    (chance odds child).Scales strategy scale seat
  :=
    by
    simp only [Scales] at previous ⊢
    intro _
    simp only [
        cfactual,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

theorem
  scales_myturn
    {strategy : Strategy I}
    {scale    : ℝ}
    (node     : I)
    (child    : Menu node → Form I)
    (previous : ∀ a, (child a).Scales strategy scale (Info.seat node))
  :
    (choice node child).Scales strategy scale (Info.seat node)
  :=
    by
    simp only [Scales] at previous ⊢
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
  scales_urturn
    {strategy : Strategy I}
    {scale    : ℝ}
    {seat     : Fin 2}
    (node     : I)
    (child    : Menu node → Form I)
    (distinct : Info.seat node ≠ seat)
    (previous : ∀ a, (child a).Scales strategy scale seat)
  :
    (choice node child).Scales strategy scale seat
  :=
    by
    simp only [Scales] at previous ⊢
    intro _
    simp only [
        cfactual,
        distinct,
        ↓reduceIte,
        Finset.smul_sum,
      ← previous,
        mul_right_comm
    ]

/-- Counterfactual values scale with the others' reach. -/
theorem
  cfactual_mul
    (strategy : Strategy I)
    (seat     : Fin 2)
    (scale    : ℝ)
    (game     : Form I)
  :
    ∀ other,
            game.cfactual strategy seat (other * scale) =
    scale • game.cfactual strategy seat other
  :=
    seat_induction
      (motive := fun seat game => game.Scales strategy scale seat)
      scales_ending
      scales_chance
      scales_myturn
      scales_urturn
      seat
      game

/-- Drawing a child by `weights` averages to weighting the children. -/
theorem
  sum_smul_cfactual
    {Index    : Type*}
    [Fintype Index]
    (strategy : Strategy I)
    (seat     : Fin 2)
    (weights  : Index → ℝ)
    (child    : Index → Form I)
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

end Form
