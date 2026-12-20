import Lean
import Style.Vocabulary

namespace Style

/-- Reject any syntax kind or token that is not on the allowlist in `Style.Vocabulary`. -/
register_option
  linter.allowlist : Bool := {
    defValue := true
    descr    := "reject syntax kinds and tokens outside the allowlist"
  }

/-- Kinds that only group other syntax, so they carry no style of their own. -/
def
  structural
    (kind : Lean.Name)
  :
    Bool
  :=
    kind == Lean.nullKind ||
    kind == Lean.groupKind ||
    kind == Lean.choiceKind

/-- Kinds whose tokens are free text or numerals, so only the kind itself is checked. -/
def
  literal
    (kind : Lean.Name)
  :
    Bool
  :=
    kind == Lean.numLitKind ||
    kind == Lean.strLitKind ||
    kind == Lean.scientificLitKind ||
    kind == Lean.charLitKind ||
    kind == Lean.fieldIdxKind ||
    kind == `Lean.Parser.Command.commentBody

/-- Every node and token below `stx` that the allowlist does not admit, with its label. -/
partial def
  rejected
    (stx : Lean.Syntax)
    (out : Array (Lean.Syntax × String))
  :
    Array (Lean.Syntax × String)
  :=
    match stx with
    | .node _ kind args =>
      let out :=
        if structural kind || Style.kinds.contains kind.toString
        then
          out
        else
          out.push (stx, s!"kind {kind}")
      if literal kind
      then
        out
      else
        args.foldl (fun acc arg => rejected arg acc) out
    | .atom _ token =>
      if Style.atoms.contains token
      then
        out
      else
        out.push (stx, s!"atom {token}")
    | _ =>
      out

/-- The allowlist linter: one warning per rejected kind or token per command. -/
def
  linter
  :
    Lean.Elab.Command.Linter
  where
    run :=
      Lean.withSetOptionIn fun stx => do
        unless Lean.Linter.getLinterValue linter.allowlist (← Lean.Linter.getLinterOptions) do
          return
        let mut seen : Std.HashSet String := {}
        for (node, label) in rejected stx #[] do
          unless seen.contains label do
            seen := seen.insert label
            let hint := ((Style.hints.get? label).map fun text => "; write " ++ text).getD ""
            Lean.Linter.logLint linter.allowlist node m!"allowlist: {label}{hint}"

initialize Lean.Elab.Command.addLinter linter

end Style
