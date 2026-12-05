import Mccfr.Simplex.Mean
import Mccfr.Simplex.Total
import Mccfr.Form.Cfactual
namespace Form

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]

/-- Record one explored child: its edge's value at `info`, and its policy-weighted share of the node's value. Linear
in the child's draw. -/
noncomputable def
  lift
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
  :
    Table I × ℝ →ₗ[ℝ] Table I × ℝ
  where
    toFun sampled :=
      (sampled.1 + Pi.single info (Pi.single edge sampled.2),
       (strategy info).density edge * sampled.2)
    map_add' former latter := by
      simp only [
        Prod.fst_add,
        Prod.snd_add,
        Pi.single_add,
        mul_add,
        Prod.mk_add_mk
      ]
      rw [add_add_add_comm]
    map_smul' scale sampled := by
      have inner := Pi.single_smul (f := fun _ : Menu info => ℝ) edge scale sampled.2
      rw [smul_eq_mul] at inner
      simp only [
        Prod.smul_fst,
        Prod.smul_snd,
        smul_add,
        Prod.smul_mk,
        smul_eq_mul,
        inner,
        Pi.single_smul,
        RingHom.id_apply
      ]
      rw [mul_left_comm]

theorem
  lift_apply
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
    (sampled  : Table I × ℝ)
  :
    lift strategy info edge sampled =
    (sampled.1 + Pi.single info (Pi.single edge sampled.2),
     (strategy info).density edge * sampled.2)
  :=
    rfl

/-- External sampling for `player`: explore its edges, draw chance by odds and the others by `strategy`.
Each draw yields counterfactual values and the node's value. Rust: `ExternalSampling`. -/
noncomputable def
  sample
    (strategy : Strategy I)
    (player   : P)
    (game     : Form I)
  :
    Simplex (Table I × ℝ)
  :=
    match game with
    | ending payoff =>
      Simplex.pure (0, payoff player)
    | chance odds child =>
      odds.bind fun e => (child e).sample strategy player
    | choice info child =>
      if Info.player info = player
      then Simplex.total fun a => ((child a).sample strategy player).map (lift strategy info a)
      else (strategy info).bind fun a => (child a).sample strategy player

end Form
