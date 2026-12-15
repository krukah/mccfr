import Mccfr.Simplex.Bind
import Mccfr.Simplex.Pure
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}
  {Third : Type*}

/-- Lotteries form a monad: `pure` is a sure thing, `>>=` draws and then draws again, so `do` reads as sampling. -/
noncomputable instance
  :
    Monad Simplex
  where
    pure  := pure
    bind  := bind
    map   := map

/-- A monadic draw is `bind`. -/
@[simp]
theorem
  monad_bind_eq_bind
    {Same    : Type _}
    (lottery : Simplex V)
    (next    : V → Simplex Same)
  :
    (lottery >>= next) = lottery.bind next
  :=
    rfl

/-- A monadic sure thing is `pure`. -/
@[simp]
theorem
  monad_pure_eq_pure
    (value : V)
  :
    (Pure.pure value : Simplex V) = pure value
  :=
    rfl

/-- Drawing from a sure thing is the draw it leads to. -/
theorem
  pure_bind
    (value : V)
    (next  : V → Simplex Other)
  :
    (pure value).bind next = next value
  :=
    Convexity.StdSimplex.weights_inj.mp (by
      simp [
        weights_bind,
        pure,
        Convexity.StdSimplex.single
      ])

/-- Drawing and returning a sure thing of a function of the draw relabels the draw. -/
theorem
  bind_pure_comp
    (function : V → Other)
    (lottery  : Simplex V)
  :
    lottery.bind (fun v => pure (function v)) = lottery.map function
  :=
    Convexity.StdSimplex.weights_inj.mp (by
      simp [
        weights_bind,
        pure,
        map,
        Convexity.StdSimplex.single,
        Convexity.StdSimplex.map,
        Finsupp.mapDomain
      ])

/-- Two draws in a row nest either way. -/
theorem
  bind_assoc
    (lottery : Simplex V)
    (next    : V → Simplex Other)
    (last    : Other → Simplex Third)
  :
    (lottery.bind next).bind last = lottery.bind fun v => (next v).bind last
  :=
    Convexity.StdSimplex.weights_inj.mp (by
      simp [
        weights_bind,
        Finsupp.sum_sum_index,
        add_smul,
        Finsupp.sum_smul_index',
        mul_smul,
        Finsupp.smul_sum
      ])

noncomputable instance
  :
    LawfulMonad Simplex
  :=
    LawfulMonad.mk'
      (id_map         := Convexity.StdSimplex.map_id)
      (pure_bind      := pure_bind)
      (bind_assoc     := bind_assoc)
      (bind_pure_comp := bind_pure_comp)

end Simplex
