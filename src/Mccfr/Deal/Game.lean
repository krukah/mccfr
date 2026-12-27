import Mccfr.Deal.Past
import Mccfr.Deal.Strategy
import Mccfr.Game.Leaves
import Mccfr.Game.Recall
import Mccfr.Game.Value.Mean
namespace Deal

variable
  [Info I E P]
  {S : Type*}
  [Fintype S]

/-- The same game, after the deal: chance deals no state again. -/
noncomputable def
  after
    (game : Game I)
  :
    Game (Deal I S)
  :=
    match game with
    | .leaf reward     => .leaf reward
    | .roll odds child => .roll (Simplex.map Sum.inl odds) (Sum.elim (fun e => after (child e)) fun _ => .leaf 0)
    | .move info child => .move (play info) fun a => after (child (edges.symm a))

/-- After the deal a game is worth what it was. -/
theorem
  value_after
    (strategy : Strategy (Deal I S))
    (player   : P)
    (game     : Game I)
  :
    (after game).value strategy player = game.value (played strategy) player
  :=
    by
    induction game with
    | leaf _ =>
      rfl
    | roll odds child previous =>
      rw [
        after,
        Game.value_roll,
        Game.value_roll,
        Simplex.mean_map
      ]
      exact congrArg _ (funext previous)
    | move info child previous =>
      rw [
        after,
        Game.value_move,
        Game.value_move,
        played,
        Simplex.mean_map
      ]
      exact congrArg _ (funext fun a => previous (edges.symm a))

/-- After the deal a game's leaves pay what they did. -/
theorem
  leaves_after
    {pays   : (P → ℝ) → Prop}
    (zero   : pays 0)
    (game   : Game I)
    (leaves : game.Leaves pays)
  :
    (after game : Game (Deal I S)).Leaves pays
  :=
    by
    induction game with
    | leaf _ =>
      exact leaves
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (leaves e)) fun _ => zero
    | move _ _ previous =>
      exact fun a => previous _ (leaves _)

/-- After the deal a game's players recall what they did. -/
theorem
  recalls_after
    {past     : InfosetPast I}
    {seen     : P → History I}
    (game     : Game I)
    (recalled : game.Recalls past seen)
  :
    (after game : Game (Deal I S)).Recalls (Deal.past past) fun player => (seen player).map lift
  :=
    by
    induction game generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (recalled e)) fun _ => trivial
    | move info _ previous =>
      refine ⟨congrArg (List.map lift) recalled.1, fun a => ?_⟩
      have moved := Function.comp_update (List.map (lift (S := S))) seen (Info.player info)
        (⟨info, edges.symm a⟩ :: past info)
      rw [
        List.map_cons,
        lift,
        Equiv.apply_symm_apply
      ] at moved
      exact moved ▸ previous _ (recalled.2 _)

end Deal
