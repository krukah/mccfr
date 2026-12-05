import Mccfr.Simplex.Draw
import Mccfr.Simplex.Total
import Mccfr.Form.Cfactual
namespace Form

variable
  {I : Type*}
  {E : Type*}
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
    refine ⟨fun former latter => ?_, fun scale sampled => ?_⟩
    · simp only [
        lift,
        Prod.fst_add,
        Prod.snd_add,
        Pi.single_add,
        mul_add,
        Prod.mk_add_mk
      ]
      rw [add_add_add_comm]
    · have inner := Pi.single_smul (f := fun _ : Menu info => ℝ) edge scale sampled.2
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
    Simplex (Table I × ℝ)
  :=
    match game with
    | ending payoff =>
      Simplex.pure (0, if seat = 0 then payoff else -payoff)
    | chance odds child =>
      (Simplex.draw odds).bind fun e => (child e).sample strategy seat
    | choice info child =>
      if Info.seat info = seat
      then Simplex.total fun a => ((child a).sample strategy seat).map (lift strategy info a)
      else (Simplex.draw (strategy info)).bind fun a => (child a).sample strategy seat

end Form
