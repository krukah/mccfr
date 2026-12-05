import Mccfr.Lottery.Draw
import Mccfr.Lottery.Total
import Mccfr.Form.Cfactual
namespace Form

universe u v

variable
  {I : Type u}
  {E : Type v}
  [Fintype E]
  [Info I E]
  [DecidableEq I]
  [DecidableEq E]

/-- Record one explored child: its edge's value at `info`, and its policy-weighted share of the node's value. -/
noncomputable def
  lift
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
    (sampled  : Table I × ℝ)
  :
    Table I × ℝ
  :=
    (sampled.1 + Pi.single info (Pi.single edge sampled.2),
     (strategy info).density edge * sampled.2)

theorem
  isLinearMap_lift
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
  :
    IsLinearMap ℝ (lift strategy info edge)
  :=
    by
    constructor
    · intro former latter
      simp only [
        lift,
        Prod.fst_add,
        Prod.snd_add,
        Pi.single_add,
        mul_add,
        Prod.mk_add_mk
      ]
      rw [add_add_add_comm]
    · intro scale sampled
      have inner := Pi.single_smul (f := fun _ : Menu info => ℝ) edge scale sampled.2
      rw [smul_eq_mul] at inner
      simp only [
        lift,
        Prod.smul_fst,
        Prod.smul_snd,
        smul_add,
        Prod.smul_mk,
        smul_eq_mul,
        inner,
        Pi.single_smul
      ]
      rw [mul_left_comm]

/-- External sampling for `seat`: explore its edges, draw chance by odds and the others by `strategy`.
Each draw yields counterfactual values and the node's value. Rust: `ExternalSampling`. -/
noncomputable def
  sample
    (strategy : Strategy I)
    (seat     : Fin 2)
    (game     : Form I)
  :
    Lottery (Table I × ℝ)
  :=
    match game with
    | ending payoff =>
      Lottery.pure (0, if seat = 0 then payoff else -payoff)
    | chance odds child =>
      (Lottery.draw odds).bind fun e => (child e).sample strategy seat
    | choice info child =>
      if Info.seat info = seat
      then Lottery.total fun a => ((child a).sample strategy seat).map (lift strategy info a)
      else (Lottery.draw (strategy info)).bind fun a => (child a).sample strategy seat

end Form
