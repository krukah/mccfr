import Mccfr.Depth.Past
import Mccfr.Trunk.Limited
import Mccfr.Trunk.Recalls
namespace Trunk

variable
  [Info I E P]
  {S : Type*}
  {H : Type*}
  {D : ℕ}
  [DecidableEq H]
  [NeZero D]

/-- Cutting a game at a horizon whose labels recall keeps perfect recall, whatever the continuations. -/
theorem
  recalls_limited
    {past          : InfosetPast I}
    {known         : P → H → History I}
    {seen          : P → History I}
    (continuations : Fin D → Strategy I)
    (rest          : S → Game I)
    (label         : S → P → H)
    (trunk         : Trunk I S)
    (recalled      : trunk.Recalls past (fun state player => known player (label state player)) seen)
  :
    (trunk.limited continuations rest label).Recalls (Depth.past past known) fun player =>
      (seen player).map Depth.lift
  :=
    by
    induction trunk generalizing seen with
    | leaf _ =>
      exact trivial
    | roll _ _ previous =>
      exact Sum.rec (fun e => previous e (recalled e)) fun _ => trivial
    | move info _ previous =>
      refine ⟨congrArg (List.map Depth.lift) recalled.1, fun a => ?_⟩
      have moved := Function.comp_update (List.map (Depth.lift (H := H) (D := D))) seen (Info.player info)
        (⟨info, Depth.edges.symm a⟩ :: past info)
      rw [
        List.map_cons,
        Depth.lift,
        Equiv.apply_symm_apply
      ] at moved
      exact moved ▸ previous _ (recalled.2 _)
    | stop state =>
      exact Depth.recalls_choose (label state) _ _ (Finset.nodup_toList _) _ fun player _ =>
        congrArg (List.map Depth.lift) (congrFun recalled player)

end Trunk
