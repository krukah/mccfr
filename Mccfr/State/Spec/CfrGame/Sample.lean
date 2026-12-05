import Mccfr.Lottery.Draw
import Mccfr.Lottery.Total
import Mccfr.State.Spec.CfrGame.Cfactual
namespace CfrGame

universe u v

variable
  {Info : Type u}
  {Edge : Type v}
  [Fintype Edge]
  [CfrInfo Info Edge]
  [DecidableEq Info]
  [DecidableEq Edge]

/-- Record one explored child: its edge's value at `info`, and its policy-weighted share of the node's value. -/
noncomputable def
  lift
    (strategy : Strategy Info)
    (info     : Info)
    (edge     : Menu info)
    (sampled  : Table Info × ℝ)
  :
    Table Info × ℝ
  :=
    (sampled.1 + Pi.single info (Pi.single edge sampled.2),
     (strategy info).density edge * sampled.2)

theorem
  isLinearMap_lift
    (strategy : Strategy Info)
    (info     : Info)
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
      abel_nf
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
      ring_nf

/-- External sampling for `seat`: explore its edges, draw chance by odds and the others by `strategy`.
Each draw yields counterfactual values and the node's value. Rust: `ExternalSampling`. -/
noncomputable def
  sample
    (strategy : Strategy Info)
    (seat     : Fin 2)
    (game     : CfrGame Info)
  :
    Lottery (Table Info × ℝ)
  :=
    match game with
    | ending payoff =>
      Lottery.pure (0, if seat = 0 then payoff else -payoff)
    | chance odds child =>
      (Lottery.draw odds).bind fun e => (child e).sample strategy seat
    | choice info child =>
      if CfrInfo.seat info = seat
      then Lottery.total fun a => ((child a).sample strategy seat).map (lift strategy info a)
      else (Lottery.draw (strategy info)).bind fun a => (child a).sample strategy seat

end CfrGame
