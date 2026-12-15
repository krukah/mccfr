import Mccfr.Simplex.Bind
import Mccfr.Simplex.Pure
namespace Simplex

variable
  {V     : Type*}
  {Other : Type*}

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
