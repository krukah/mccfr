import Mccfr.Draw
import Mccfr.Strategy
import Mccfr.Simplex.Density
namespace Draw

variable
  {I : Type*}
  {E : Type*}
  {P : Type*}
  [DecidableEq P]
  [DecidableEq I]
  [DecidableEq E]
  [Fintype E]
  [Fintype P]
  [Info I E P]

/-- Record one explored child: its edge's value at `info`, and its policy-weighted share of the node's value. Linear
in the child's draw. -/
noncomputable def
  single
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
  :
    Draw I →ₗ[ℝ] Draw I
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
      simp only [
        Prod.smul_fst,
        Prod.smul_snd,
        Pi.single_smul',
        Pi.single_smul,
        smul_add,
        mul_smul_comm,
        Prod.smul_mk,
        RingHom.id_apply
      ]

theorem
  single_apply
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
    (sampled  : Draw I)
  :
    single strategy info edge sampled =
    (sampled.1 + Pi.single info (Pi.single edge sampled.2),
    (strategy info).density edge * sampled.2)
  :=
    rfl

end Draw
