import Style.Page

namespace Style

/-- A file stays short: past `limit` lines it is two modules, a definition and what builds on it. -/
register_option
  linter.length : Bool := {
    defValue := true
    descr    := "files past 150 lines, except the shrinking list `Style.long`"
  }

/-- The most lines a file holds. -/
def
  limit
  :
    Nat
  :=
    150

/-- Modules already past the limit. The list only shrinks: carve one, then take it off. -/
def
  long
  :
    List Lean.Name
  :=
    [
      `Compute.Leduc,
      `Mccfr.Compute.Leduc,
      `Mccfr.Compute.RockPaperScissors,
      `Mccfr.Compute.Walk,
      `Mccfr.Example.Kuhn.Nash,
      `Mccfr.Example.Leduc.Game,
      `Mccfr.Extensive.Credit,
      `Mccfr.Extensive.Prune.Regret,
      `Mccfr.Extensive.Scaled,
      `Mccfr.Extensive.Trace,
      `Mccfr.Extensive.Trace.Noise,
      `Mccfr.Extensive.Train.Stored,
      `Mccfr.Game.Gather,
      `Mccfr.Normal.Turn.Info,
      `Mccfr.Simplex.Mean,
      `Mccfr.Simplex.Support,
      `Mccfr.Statement,
      `Nlhe,
      `Nlhe.Betting.Edge,
      `Nlhe.Cards.Card.Of,
      `Nlhe.Cards.Gosper,
      `Nlhe.Cards.Hand.Min,
      `Nlhe.Cards.Hand.RanksOf,
      `Nlhe.Cards.Hand.Scan.Spec,
      `Nlhe.Cards.Hand.Size,
      `Nlhe.Cards.HandIterator,
      `Nlhe.Cards.HandIterator.Skips,
      `Nlhe.Cards.HandIterator.Yields,
      `Nlhe.Cards.HandSeq,
      `Nlhe.Cards.Hole,
      `Nlhe.Cards.Isomorphism,
      `Nlhe.Cards.Observation.Key,
      `Nlhe.Cards.Permutation,
      `Nlhe.Cards.Rank,
      `Nlhe.Cards.Street,
      `Nlhe.Evaluation.Equity,
      `Nlhe.Evaluation.Evaluator.KeyNat,
      `Nlhe.Evaluation.Evaluator.KeyWord,
      `Nlhe.Evaluation.Evaluator.KeyWord.Parts,
      `Nlhe.History.Recall,
      `Nlhe.Info.Abstraction,
      `Nlhe.Info.Field,
      `Nlhe.Info.Pack,
      `Nlhe.Info.Path,
      `Nlhe.Settle.Showdown,
      `Nlhe.Table.Abstraction,
      `Nlhe.Table.Act,
      `Nlhe.Table.Conservation,
      `Nlhe.Table.Game,
      `Nlhe.Table.Game.Options,
      `Nlhe.Table.Game.Seats.Next,
      `Nlhe.Table.Snap.Legal
    ]

/-- The finding for a module of `lines` lines, if any. -/
def
  lengthFinding
    (module : Lean.Name)
    (lines  : Nat)
  :
    Option String
  :=
    if long.contains module then
      if lines ≤ limit then some s!"length: {module} fits in {limit} lines; take it off `Style.long`" else none
    else if limit < lines then
      some s!"length: {lines} lines; past {limit}, carve what builds on the definition into `X/`"
    else
      none

/-- The length linter, run once per file, at its end. -/
def
  lengthLinter
  :
    Lean.Elab.Command.Linter
  where
    run :=
      Lean.withSetOptionIn fun stx => do
        unless Lean.Linter.getLinterValue linter.length (← Lean.Linter.getLinterOptions) do
          return
        unless stx.isOfKind ``Lean.Parser.Command.eoi do
          return
        let page ← page
        let lines := (page.lines.toList.reverse.dropWhile String.isEmpty).length
        if let some label := lengthFinding (← Lean.getMainModule) lines
        then
          Lean.Linter.logLint linter.length stx m!"{label}"

initialize Lean.Elab.Command.addLinter lengthLinter

end Style
