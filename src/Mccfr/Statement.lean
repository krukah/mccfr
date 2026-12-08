import Mccfr.Regret.Blackwell
import Mccfr.Normal.Reward.Convergence
import Mccfr.Game.Counterfactual.Decompose
import Mccfr.Extensive.Weighted.Nash
import Mccfr.Extensive.Trace.Converge
import Mccfr.Extensive.Plus.Nash
import Mccfr.Extensive.Linear.Nash
import Mccfr.Extensive.Solve.Regret
import Mccfr.Extensive.Prune.Regret
import Mccfr.Extensive.Trace.Azuma
import Mccfr.Extensive.Outcome.Converge
import Mccfr.Compute.Kuhn

namespace Statement

/-- A policy's probabilities are non-negative and sum to one: `Simplex E` is Mathlib's `Convexity.StdSimplex ℝ E`. -/
theorem
  Simplex.sum_density
    {E       : Type*}
    [Fintype E]
    (simplex : Simplex E)
  :
    ∑ e, simplex.density e = 1
  :=
    simplex.sum_density

/-- The mean of a `measure` under a lottery: each value's weight times its measure, summed. -/
theorem
  Simplex.mean_eq_sum
    {V       : Type*}
    {W       : Type*}
    [AddCommGroup W]
    [Module ℝ W]
    (lottery : Simplex V)
    (measure : V → W)
  :
    lottery.mean measure = lottery.weights.sum fun v r => r • measure v
  :=
    lottery.mean_eq_sum measure

/-- An edge's gain: its value over the policy's expected value. -/
theorem
  Regret.gain_apply
    {E              : Type*}
    [Fintype E]
    (policy         : Simplex E)
    (counterfactual : Weights E)
    (edge           : E)
  :
    Regret.gain policy counterfactual edge = counterfactual edge - policy.density ⬝ᵥ counterfactual
  :=
    rfl

/-- Cumulative regret: the gains of the first `epochs` policies, summed. -/
theorem
  Regret.cumRegret_eq
    {E              : Type*}
    [Fintype E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (epochs         : ℕ)
  :
    Regret.cumRegret policies counterfactual epochs =
    ∑ t ∈ Finset.range epochs, Regret.gain (policies t) (counterfactual t)
  :=
    rfl

/-- Regret matching: in proportion to positive regret, or uniform when there is none. -/
theorem
  Regret.current_eq
    {E      : Type*}
    [Fintype E]
    [Nonempty E]
    (regret : Weights E)
  :
    Regret.current regret =
    if nonzero : regret⁺ ≠ 0
    then Simplex.normalize regret⁺ ((posPart_nonneg regret).lt_of_ne (Ne.symm nonzero))
    else Simplex.uniform
  :=
    rfl

/-- Normalizing divides each weight by the total. -/
theorem
  Simplex.density_normalize
    {E        : Type*}
    [Fintype E]
    (weights  : Weights E)
    (positive : 0 < weights)
    (edge     : E)
  :
    (Simplex.normalize weights positive).density edge = (∑ e, weights e)⁻¹ * weights edge
  :=
    congrFun (Simplex.density_mk _ _ _) edge

/-- Every policy is regret matching on the regret accumulated before it. -/
theorem
  Regret.matched_iff
    {E              : Type*}
    [Fintype E]
    [Nonempty E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
  :
    Regret.Matched policies counterfactual ↔
    ∀ t, policies t = Regret.current (Regret.cumRegret policies counterfactual t)
  :=
    Iff.rfl

/-- The regret bound: `range √(|E| epochs)`. -/
theorem
  Regret.blackwell_eq
    {E      : Type*}
    [Fintype E]
    (range  : ℝ)
    (epochs : ℕ)
  :
    Regret.blackwell E range epochs = range * √(Fintype.card E * epochs)
  :=
    rfl

/-- **Headline 1** [Hart & Mas-Colell 2000] [Blackwell 1956]. Against any values that spread within `range` at every
epoch, regret matching keeps every edge's cumulative regret below `range √(|E| epochs)`. -/
theorem
  Regret.cumRegret_le
    {E              : Type*}
    [Fintype E]
    [Nonempty E]
    (policies       : ℕ → Simplex E)
    (counterfactual : ℕ → Weights E)
    (matched        : Regret.Matched policies counterfactual)
    {range          : ℝ}
    (bounded        : ∀ t, Metric.diam (Set.range (counterfactual t)) ≤ range)
    (epochs         : ℕ)
    (edge           : E)
  :
    Regret.cumRegret policies counterfactual epochs edge ≤
    Regret.blackwell E range epochs
  :=
    _root_.Regret.cumRegret_le policies counterfactual matched bounded epochs edge

/-- A matrix game pays the row player `reward`; mixed strategies are paid in expectation. -/
theorem
  Normal.Reward.expected_eq
    {Row    : Type*}
    {Col    : Type*}
    [Fintype Row]
    [Fintype Col]
    (reward : Normal.Reward Row Col)
    (row    : Simplex Row)
    (col    : Simplex Col)
  :
    reward.expected row col = row.density ⬝ᵥ Matrix.mulVec reward col.density
  :=
    rfl

/-- The column player is paid the negated transpose: the game is zero-sum by construction. -/
theorem
  Normal.Reward.flip_eq
    {Row    : Type*}
    {Col    : Type*}
    (reward : Normal.Reward Row Col)
  :
    reward.flip = -reward.transpose
  :=
    rfl

/-- Nash up to `epsilon`: the two players' best deviations together gain at most `epsilon`. -/
theorem
  Normal.Reward.isNash_iff
    {Row     : Type*}
    {Col     : Type*}
    [Fintype Row]
    [Fintype Col]
    (reward  : Normal.Reward Row Col)
    (epsilon : ℝ)
    (row     : Simplex Row)
    (col     : Simplex Col)
  :
    reward.IsNash epsilon row col ↔
    ∀ row' col', reward.expected row' col + reward.flip.expected col' row ≤ epsilon
  :=
    Iff.rfl

/-- Every reward lies within `bound` of zero. -/
theorem
  Normal.Reward.bounded_iff
    {Row    : Type*}
    {Col    : Type*}
    (reward : Normal.Reward Row Col)
    (bound  : ℝ)
  :
    reward.Bounded bound ↔ ∀ row col, |reward row col| ≤ bound
  :=
    Iff.rfl

/-- Self-play: at each epoch, what vanilla CFR plays on the matrix game's two-level tree, where the row player
moves and the column player answers without seeing the row. -/
theorem
  Normal.Reward.solve_eq
    {Row    : Type*}
    {Col    : Type*}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward : Normal.Reward Row Col)
    (epoch  : ℕ)
  :
    reward.solve epoch =
    (Normal.Turn.policy Normal.Turn.rows (reward.extensive.played epoch),
     Normal.Turn.policy Normal.Turn.cols (reward.extensive.played epoch))
  :=
    rfl

/-- Self-play's average: draw one of the first `epochs` epochs uniformly, then play its strategies. -/
theorem
  Normal.Reward.average_eq
    {Row    : Type*}
    {Col    : Type*}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward : Normal.Reward Row Col)
    (epochs : ℕ)
    [NeZero epochs]
  :
    reward.average epochs =
    (Simplex.uniform.bind fun t : Fin epochs => (reward.solve t).1,
     Simplex.uniform.bind fun t : Fin epochs => (reward.solve t).2)
  :=
    rfl

/-- **Headline 2** [Freund & Schapire 1999]. In a matrix game with rewards within `bound`, the average of
regret-matching self-play is Nash up to the two players' regret bounds over `epochs`: `O(1 / √epochs)`. -/
theorem
  Normal.Reward.isNash_solve
    {Row     : Type*}
    {Col     : Type*}
    [Fintype Row]
    [Fintype Col]
    [Nonempty Row]
    [Nonempty Col]
    (reward  : Normal.Reward Row Col)
    {bound   : ℝ}
    (bounded : reward.Bounded bound)
    (epochs  : ℕ)
    [NeZero epochs]
  :
    reward.IsNash
      ((Regret.blackwell Row (2 * bound) epochs +
        Regret.blackwell Col (2 * bound) epochs) / epochs)
      (reward.average epochs).1
      (reward.average epochs).2
  :=
    _root_.Normal.Reward.isNash_solve reward bounded epochs

/-- A game is a finite tree: `leaf` pays every player, `roll` is a chance node over the edges, `move` is a choice
at an infoset among its menu. A leaf's value is its reward. -/
theorem
  Game.value_leaf
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (strategy : Strategy I)
    (player   : P)
    (reward   : P → ℝ)
  :
    (Game.leaf reward : Game I).value strategy player = reward player
  :=
    rfl

/-- A chance node's value: its children's, weighted by the odds. -/
theorem
  Game.value_roll
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (strategy : Strategy I)
    (player   : P)
    (odds     : Simplex E)
    (child    : E → Game I)
  :
    (Game.roll odds child).value strategy player =
    ∑ e, odds.density e * (child e).value strategy player
  :=
    rfl

/-- A choice's value: its children's, weighted by the strategy at its infoset. -/
theorem
  Game.value_move
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (strategy : Strategy I)
    (player   : P)
    (info     : I)
    (child    : Menu info → Game I)
  :
    (Game.move info child).value strategy player =
    ∑ a, (strategy info).density a * (child a).value strategy player
  :=
    rfl

/-- A claim about every leaf, at a leaf. -/
theorem
  Game.leaves_leaf
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (pays   : (P → ℝ) → Prop)
    (reward : P → ℝ)
  :
    (Game.leaf reward : Game I).Leaves pays ↔ pays reward
  :=
    Iff.rfl

/-- A claim about every leaf, below a chance node. -/
theorem
  Game.leaves_roll
    {I     : Type*}
    {E     : Type*}
    {P     : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (pays  : (P → ℝ) → Prop)
    (odds  : Simplex E)
    (child : E → Game I)
  :
    (Game.roll odds child).Leaves pays ↔ ∀ e, (child e).Leaves pays
  :=
    Iff.rfl

/-- A claim about every leaf, below a choice. -/
theorem
  Game.leaves_move
    {I     : Type*}
    {E     : Type*}
    {P     : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (pays  : (P → ℝ) → Prop)
    (info  : I)
    (child : Menu info → Game I)
  :
    (Game.move info child).Leaves pays ↔ ∀ a, (child a).Leaves pays
  :=
    Iff.rfl

/-- Zero-sum: every leaf's rewards sum to zero across the players. -/
theorem
  Game.zerosum_iff
    {I    : Type*}
    {E    : Type*}
    {P    : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (game : Game I)
  :
    game.Zerosum ↔ game.Leaves fun reward => ∑ player, reward player = 0
  :=
    Iff.rfl

/-- Bounded: every leaf pays every player within `bound` of zero. -/
theorem
  Game.bounded_iff
    {I     : Type*}
    {E     : Type*}
    {P     : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (bound : ℝ)
    (game  : Game I)
  :
    game.Bounded bound ↔ game.Leaves fun reward => ∀ player, |reward player| ≤ bound
  :=
    Iff.rfl

/-- Exactly two players. -/
theorem
  headsUp_iff
    (P : Type*)
    [Fintype P]
  :
    HeadsUp P ↔ Fintype.card P = 2
  :=
    Iff.rfl

/-- Perfect recall, at a leaf: nothing to recall. -/
theorem
  Game.recalls_leaf
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (past   : Past I)
    (seen   : P → List (Choice I))
    (reward : P → ℝ)
  :
    (Game.leaf reward : Game I).Recalls past seen ↔ True
  :=
    Iff.rfl

/-- Perfect recall, below a chance node: chance tells no player anything it must remember. -/
theorem
  Game.recalls_roll
    {I     : Type*}
    {E     : Type*}
    {P     : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (past  : Past I)
    (seen  : P → List (Choice I))
    (odds  : Simplex E)
    (child : E → Game I)
  :
    (Game.roll odds child).Recalls past seen ↔ ∀ e, (child e).Recalls past seen
  :=
    Iff.rfl

/-- Perfect recall, at a choice: the player to move has `seen` exactly the choices in its infoset's `past`, and
below each edge it has seen that choice too. So an infoset determines its player's whole history of choices. -/
theorem
  Game.recalls_move
    {I     : Type*}
    {E     : Type*}
    {P     : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (past  : Past I)
    (seen  : P → List (Choice I))
    (info  : I)
    (child : Menu info → Game I)
  :
    (Game.move info child).Recalls past seen ↔
    seen (Info.player info) = past info ∧
    ∀ a, (child a).Recalls past (Function.update seen (Info.player info) (⟨info, a⟩ :: past info))
  :=
    Iff.rfl

/-- A deviation: `comparator` at the infosets of `player`, `strategy` at the rest. -/
theorem
  Strategy.splice_apply
    {I          : Type*}
    {E          : Type*}
    {P          : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (info       : I)
  :
    comparator.splice strategy player info =
    if Info.player info = player
    then comparator info
    else strategy info
  :=
    rfl

/-- The probability that `strategy` makes every choice in a history. -/
theorem
  Strategy.reach_eq
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (strategy : Strategy I)
    (choices  : List (Choice I))
  :
    strategy.reach choices = (choices.map fun c => (strategy c.1).density c.2).prod
  :=
    rfl

/-- A comparator's advantage on a table of values: at each infoset, its policy's value over the strategy's,
weighted by the comparator's own reach. -/
theorem
  Strategy.advantage_apply
    {I          : Type*}
    {E          : Type*}
    {P          : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (past       : Past I)
    (infos      : Finset I)
    (table      : Table I)
  :
    comparator.advantage strategy past infos table =
    ∑ info ∈ infos,
    comparator.reach (past info) *
    ((comparator info).density - (strategy info).density) ⬝ᵥ
    table info
  :=
    rfl

/-- Counterfactual values, at a leaf: none. -/
theorem
  Game.counterfactual_leaf
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (reward   : P → ℝ)
  :
    (Game.leaf reward : Game I).counterfactual strategy player reach = 0
  :=
    rfl

/-- Counterfactual values, at a chance node: the children's, their reach scaled by the odds. -/
theorem
  Game.counterfactual_roll
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (odds     : Simplex E)
    (child    : E → Game I)
  :
    (Game.roll odds child).counterfactual strategy player reach =
    ∑ e, (child e).counterfactual strategy player (reach * odds.density e)
  :=
    rfl

/-- Counterfactual values, at a choice. At the player's own infoset each edge is credited the others' reach times
the value it leads to; at another player's, the children's reach is scaled by that player's policy. -/
theorem
  Game.counterfactual_move
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (strategy : Strategy I)
    (player   : P)
    (reach    : ℝ)
    (info     : I)
    (child    : Menu info → Game I)
  :
    (Game.move info child).counterfactual strategy player reach =
    if Info.player info = player
    then
      Pi.single info (fun a => reach * (child a).value strategy player) +
      ∑ a, (child a).counterfactual strategy player reach
    else
      ∑ a, (child a).counterfactual strategy player (reach * (strategy info).density a)
  :=
    rfl

/-- The decomposition claim below a node reached with the others' probability `reach`, where the players have
`seen` their choices so far. -/
theorem
  Game.decomposes_iff
    {I          : Type*}
    {E          : Type*}
    {P          : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : Past I)
    (game       : Game I)
  :
    Game.Decomposes comparator strategy player past game ↔
    ∀ seen reach,
    game.Recalls past seen →
    comparator.advantage strategy past Finset.univ (game.counterfactual strategy player reach) =
    reach * comparator.reach (seen player) *
    (game.value (comparator.splice strategy player) player -
     game.value strategy player)
  :=
    Iff.rfl

/-- **Headline 3** [Zinkevich et al. 2007], Theorem 3, as an equality. Under perfect recall, what a player gains by
deviating to any comparator is the comparator's advantage on the counterfactual values, infoset by infoset. -/
theorem
  Game.decomposes
    {I          : Type*}
    {E          : Type*}
    {P          : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (comparator : Strategy I)
    (strategy   : Strategy I)
    (player     : P)
    (past       : Past I)
    (game       : Game I)
  :
    Game.Decomposes comparator strategy player past game
  :=
    _root_.Game.decomposes comparator strategy player past game

/-- A game with perfect recall: a tree, each infoset's past, and the proof that the tree recalls it from the root. -/
theorem
  Extensive.recalled
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive : Extensive I)
  :
    extensive.game.Recalls extensive.past (fun _ => [])
  :=
    extensive.recalled

/-- What `player` gains by deviating from `strategy` to `comparator`. -/
theorem
  Extensive.gain_eq
    {I          : Type*}
    {E          : Type*}
    {P          : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive  : Extensive I)
    (comparator : Strategy I)
    (player     : P)
    (strategy   : Strategy I)
  :
    extensive.gain comparator player strategy =
    extensive.game.value (comparator.splice strategy player) player -
    extensive.game.value strategy player
  :=
    rfl

/-- Nash up to `epsilon`: one deviation per player gains the players at most `epsilon` in total. -/
theorem
  Extensive.isNash_iff
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (strategy  : Strategy I)
  :
    extensive.IsNash epsilon strategy ↔
    ∀ comparators : P → Strategy I, ∑ player, extensive.gain (comparators player) player strategy ≤ epsilon
  :=
    Iff.rfl

/-- Exploitability: the most one deviation per player gains the players in total. -/
theorem
  Extensive.exploit_eq
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    extensive.exploit strategy =
    ⨆ comparators : P → Strategy I, ∑ player, extensive.gain (comparators player) player strategy
  :=
    rfl

/-- The values CFR feeds each infoset: its counterfactual values for the player who acts there, from the root. -/
theorem
  Extensive.flow_apply
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (extensive : Extensive I)
    (strategy  : Strategy I)
    (info      : I)
  :
    extensive.flow strategy info = extensive.game.counterfactual strategy (Info.player info) 1 info
  :=
    rfl

/-- The strategy CFR plays: regret matching on the regret at every infoset. -/
theorem
  Memory.current_apply
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (info   : I)
  :
    memory.current info = Regret.current (memory.regret info)
  :=
    rfl

/-- The average strategy: the accumulated weight at every infoset, normalized. -/
theorem
  Memory.average_apply
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (info   : I)
  :
    memory.average info = Regret.current (memory.weight info)
  :=
    rfl

/-- One update adds each infoset's gain to its regret. -/
theorem
  Memory.regret_update
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (info   : I)
  :
    (memory.update flow past).regret info =
    memory.regret info + Regret.gain (memory.current info) (flow info)
  :=
    rfl

/-- One update adds each infoset's policy to its weight, scaled by the player's own reach of that infoset. -/
theorem
  Memory.weight_update
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (info   : I)
  :
    (memory.update flow past).weight info =
    memory.weight info + memory.current.reach (past info) • (memory.current info).density
  :=
    rfl

/-- Vanilla CFR starts from nothing. -/
theorem
  Extensive.solve_zero
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (extensive : Extensive I)
  :
    extensive.solve 0 = 0
  :=
    rfl

/-- One epoch of vanilla CFR: walk the whole tree under the current strategy, then update every infoset. -/
theorem
  Extensive.solve_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (extensive : Extensive I)
    (epoch     : ℕ)
  :
    extensive.solve (epoch + 1) =
    (extensive.solve epoch).update (extensive.flow (extensive.solve epoch).current) extensive.past
  :=
    rfl

/-- A player's regret bound: Blackwell's, summed over its infosets, for values that spread within `2 bound`. -/
theorem
  Extensive.blackwell_eq
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    Extensive.blackwell I bound epochs player =
    ∑ info ∈ Finset.univ.filter (fun info : I => Info.player info = player),
    Regret.blackwell (Menu info) (2 * bound) epochs
  :=
    rfl

/-- **Headline 4** [Zinkevich et al. 2007], Theorems 2 to 4. In a two-player zero-sum game with perfect recall and
rewards within `bound`, the average strategy of vanilla CFR is Nash up to the players' regret bounds over
`epochs`: `O(1 / √epochs)`. As an audit of these definitions against an independently built library, the package in
`bridge/` compiles every `Game` to an extensive-form game of elazarg/GameTheory, proves that value, exact Nash,
exploitability and counterfactual regret agree there, and restates this theorem and Headline 5 over GameTheory's
objects; `bridge/FINDINGS.md` records where the two libraries' definitions differ. -/
theorem
  Extensive.isNash_average
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      ((∑ player, Extensive.blackwell I bound epochs player) / epochs)
      (extensive.solve epochs).average
  :=
    _root_.Extensive.isNash_average extensive heads zerosum bounded epochs

/-- External sampling for `player`, at a leaf: the reward, and no counterfactual values. -/
theorem
  Game.sample_leaf
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (strategy : Strategy I)
    (player   : P)
    (reward   : P → ℝ)
  :
    (Game.leaf reward : Game I).sample strategy player = Simplex.pure (0, reward player)
  :=
    rfl

/-- External sampling, at a chance node: draw one edge by the odds. -/
theorem
  Game.sample_roll
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (strategy : Strategy I)
    (player   : P)
    (odds     : Simplex E)
    (child    : E → Game I)
  :
    (Game.roll odds child).sample strategy player =
    odds.bind fun e => (child e).sample strategy player
  :=
    rfl

/-- External sampling, at a choice: explore every edge at the player's own infosets, recording each edge's value;
draw one edge by the strategy at another player's. -/
theorem
  Game.sample_move
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (strategy : Strategy I)
    (player   : P)
    (info     : I)
    (child    : Menu info → Game I)
  :
    (Game.move info child).sample strategy player =
    if Info.player info = player
    then Simplex.total fun a => ((child a).sample strategy player).map (Draw.single strategy info a)
    else (strategy info).bind fun a => (child a).sample strategy player
  :=
    rfl

/-- What exploring one edge records: the child's value at that edge, and the child's share of the node's value. -/
theorem
  Draw.single_apply
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (strategy : Strategy I)
    (info     : I)
    (edge     : Menu info)
    (sampled  : Draw I)
  :
    Draw.single strategy info edge sampled =
    (sampled.1 + Pi.single info (Pi.single edge sampled.2),
    (strategy info).density edge * sampled.2)
  :=
    rfl

/-- One MCCFR sample: an externally sampled walk for each player, their counterfactual values combined. -/
theorem
  Extensive.sample_eq
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (strategy  : Strategy I)
  :
    extensive.sample strategy =
    Simplex.total fun player => (extensive.game.sample strategy player).map Prod.fst
  :=
    rfl

/-- MCCFR starts from nothing. -/
theorem
  Extensive.train_zero
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
  :
    extensive.train 0 = Simplex.pure 0
  :=
    rfl

/-- One epoch of MCCFR: sample under the current strategy, then update every infoset with the sample. -/
theorem
  Extensive.train_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (epoch     : ℕ)
  :
    extensive.train (epoch + 1) =
    (extensive.train epoch).bind fun memory =>
    (extensive.sample memory.current).map fun flow => memory.update flow extensive.past
  :=
    rfl

/-- A player's rate: its regret bound, plus `4 bound √epochs` of sampling noise for every edge of its infosets. -/
theorem
  Extensive.rate_eq
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    (bound  : ℝ)
    (epochs : ℕ)
    (player : P)
  :
    Extensive.rate I bound epochs player =
    Extensive.blackwell I bound epochs player +
    ∑ info ∈ Finset.univ.filter (fun info : I => Info.player info = player),
    Fintype.card (Menu info) * (4 * bound * √epochs)
  :=
    rfl

/-- **Headline 5** [Lanctot et al. 2009]. In a two-player zero-sum game with perfect recall and rewards within
`bound`, the average strategy of MCCFR with external sampling has expected exploitability at most the players'
rates over `epochs`: `O(1 / √epochs)`. The bound is in expectation over the sampling, not with high probability. -/
theorem
  Extensive.mean_exploit_le
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.train epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, Extensive.rate I bound epochs player) / epochs
  :=
    _root_.Extensive.mean_exploit_le extensive heads zerosum bounded epochs

/-- CFR+'s update: regret is floored at zero after each gain, and the epoch's policy enters the average with weight
`scale`. -/
theorem
  Memory.regret_plus
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
    (info   : I)
  :
    (memory.plus flow past scale).regret info =
    (memory.regret info + Regret.gain (memory.current info) (flow info))⁺
  :=
    rfl

/-- CFR+'s update of the average: the policy, scaled by the epoch's weight and the player's own reach. -/
theorem
  Memory.weight_plus
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
    (info   : I)
  :
    (memory.plus flow past scale).weight info =
    memory.weight info + (scale * memory.current.reach (past info)) • (memory.current info).density
  :=
    rfl

/-- One epoch of CFR+, epoch `epoch` weighted `weights epoch` in the average. -/
theorem
  Extensive.plus_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epoch     : ℕ)
  :
    extensive.plus weights (epoch + 1) =
    (extensive.plus weights epoch).plus
      (extensive.flow (extensive.plus weights epoch).current) extensive.past (weights epoch)
  :=
    rfl

/-- **Headline 6** [Tammelin et al. 2015], Theorems 1 and 3; [Brown & Sandholm 2019a], Theorem 1. CFR+ converges
under any non-decreasing positive weights on the average: the weighted average strategy is Nash up to the last
weight times the players' regret bounds, over the total weight. Weights `t + 1` give the linear average. -/
theorem
  Extensive.isNash_average_plus
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (monotone  : Monotone weights)
    (positive  : 0 < weights 0)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsNash
      (weights (epochs - 1) * (∑ player, Extensive.blackwell I bound epochs player) /
       ∑ t ∈ Finset.range epochs, weights t)
      (extensive.plus weights epochs).average
  :=
    _root_.Extensive.isNash_average_plus extensive heads zerosum bounded monotone positive epochs

/-- Linear CFR's update: the epoch's values enter the regret, and its policy the average, scaled by `scale`. -/
theorem
  Memory.regret_linear
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (memory : Memory I)
    (flow   : Table I)
    (past   : Past I)
    (scale  : ℝ)
    (info   : I)
  :
    (memory.linear flow past scale).regret info =
    memory.regret info + Regret.gain (memory.current info) (scale • flow info)
  :=
    rfl

/-- One epoch of Linear CFR, epoch `epoch` weighted `weights epoch` in regret and average. -/
theorem
  Extensive.linear_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    (extensive : Extensive I)
    (weights   : ℕ → ℝ)
    (epoch     : ℕ)
  :
    extensive.linear weights (epoch + 1) =
    (extensive.linear weights epoch).linear
      (extensive.flow (extensive.linear weights epoch).current) extensive.past (weights epoch)
  :=
    rfl

/-- **Headline 7** [Brown & Sandholm 2019a]. Linear CFR converges under any non-negative weights of positive total:
the weighted average strategy is Nash up to the root of the squared weights times the players' one-epoch regret
bounds, over the total weight. At weights `t + 1` the bound is `2 / √3` times vanilla CFR's in the limit. -/
theorem
  Extensive.isNash_average_linear
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    (bounded   : extensive.game.Bounded bound)
    {weights   : ℕ → ℝ}
    (semipos   : 0 ≤ weights)
    (epochs    : ℕ)
    (positive  : 0 < ∑ t ∈ Finset.range epochs, weights t)
  :
    extensive.IsNash
      (√(∑ t ∈ Finset.range epochs, weights t ^ 2) * (∑ player, Extensive.blackwell I bound 1 player) /
       ∑ t ∈ Finset.range epochs, weights t)
      (extensive.linear weights epochs).average
  :=
    _root_.Extensive.isNash_average_linear extensive heads zerosum bounded semipos epochs positive

/-- A coarse correlated equilibrium up to `epsilon`: a mediator draws a profile, and no player gains more than
`epsilon` in expectation by committing to one fixed comparator instead. -/
theorem
  Extensive.isCoarse_iff
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive : Extensive I)
    (epsilon   : ℝ)
    (profiles  : Simplex (Strategy I))
  :
    extensive.IsCoarse epsilon profiles ↔
    ∀ comparator player, profiles.mean (extensive.gain comparator player) ≤ epsilon
  :=
    Iff.rfl

/-- The empirical distribution of a sequence: one of its first `epochs` values, drawn uniformly. -/
theorem
  Simplex.empirical_eq
    {V      : Type*}
    (values : ℕ → V)
    (epochs : ℕ)
    [NeZero epochs]
  :
    Simplex.empirical values epochs = Simplex.uniform.map fun t : Fin epochs => values t
  :=
    rfl

/-- **Headline 8** [Hart & Mas-Colell 2001], [Hart & Mas-Colell 2003]. Among any finite number of players, with no
zero-sum hypothesis, the strategies vanilla CFR played are a coarse correlated equilibrium up to the largest
player's regret bound over `epochs`. -/
theorem
  Extensive.isCoarse_empirical
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    (extensive : Extensive I)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
  :
    extensive.IsCoarse
      ((⨆ player, Extensive.blackwell I bound epochs player) / epochs)
      (Simplex.empirical extensive.played epochs)
  :=
    _root_.Extensive.isCoarse_empirical extensive bounded epochs

/-- An infoset is below a choice when its player's past extends that choice. -/
theorem
  Choice.below_iff
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (choice : Choice I)
    (past   : Past I)
    (info   : I)
  :
    choice.Below past info ↔ (choice :: past choice.1) <:+ past info
  :=
    Iff.rfl

/-- Grafting: `inside` at the infosets below `choice`, `strategy` at the rest. -/
theorem
  Strategy.graft_apply
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (inside   : Strategy I)
    (strategy : Strategy I)
    (past     : Past I)
    (choice   : Choice I)
    (info     : I)
  :
    inside.graft strategy past choice info =
    if choice.Below past info
    then inside info
    else strategy info
  :=
    rfl

/-- Pruned CFR starts from vanilla CFR's memory after `start` epochs. -/
theorem
  Extensive.prune_zero
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (choice    : Choice I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
  :
    extensive.prune choice inside start 0 = extensive.solve start
  :=
    rfl

/-- One pruned epoch: the walk plays an arbitrary `inside` below `choice` and the current strategy elsewhere. -/
theorem
  Extensive.prune_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (choice    : Choice I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    (epoch     : ℕ)
  :
    extensive.prune choice inside start (epoch + 1) =
    (extensive.prune choice inside start epoch).update
      (extensive.flow ((inside epoch).graft (extensive.prune choice inside start epoch).current extensive.past choice))
      extensive.past
  :=
    rfl

/-- **Headline 9** [Brown & Sandholm 2015], Theorem 1. If an edge's regret is so negative that `span` epochs of
gains within `upper - lower` cannot make it positive, and regret matching has some positive regret to follow at
its infoset, then for `span` epochs whatever is played below the edge leaves positive regret at every infoset
outside its subtree as vanilla CFR has it. -/
theorem
  Extensive.posPart_regret_prune
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    {choice    : Choice I}
    {upper     : ℝ}
    {lower     : ℝ}
    (extensive : Extensive I)
    (inside    : ℕ → Strategy I)
    (start     : ℕ)
    {span      : ℕ}
    (above     : ∀ strategy, extensive.flow strategy choice.1 choice.2 ≤ upper)
    (below     : ∀ strategy, lower ≤ (strategy choice.1).density ⬝ᵥ extensive.flow strategy choice.1)
    (spread    : lower ≤ upper)
    (slack     : (extensive.solve start).regret choice.1 choice.2 + span * (upper - lower) ≤ 0)
    (live      : ∀ t, t < span → ∃ e, 0 < (extensive.solve (start + t)).regret choice.1 e)
    (epochs    : ℕ)
    (within    : epochs ≤ span)
    (info      : I)
    (outside   : ¬ choice.Below extensive.past info)
  :
    ((extensive.prune choice inside start epochs).regret info)⁺ =
    ((extensive.solve (start + epochs)).regret info)⁺
  :=
    _root_.Extensive.posPart_regret_prune extensive inside start above below spread slack live epochs within info
      outside

/-- The probability of an event under a lottery: the mean of its indicator. -/
theorem
  Simplex.prob_eq
    {V       : Type*}
    (lottery : Simplex V)
    (event   : V → Prop)
  :
    lottery.prob event = lottery.mean ((Set.ofPred event).indicator 1)
  :=
    rfl

/-- A player's confidence bound at `risk`: its regret bound, plus for every edge of its infosets a sampling
deviation of `4 bound √(2 epochs log (2 |choices| / risk))`. -/
theorem
  Extensive.confidence_eq
    {I      : Type*}
    {E      : Type*}
    {P      : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    (bound  : ℝ)
    (epochs : ℕ)
    (risk   : ℝ)
    (player : P)
  :
    Extensive.confidence I bound epochs risk player =
    Extensive.blackwell I bound epochs player +
    ∑ info ∈ Finset.univ.filter (fun info : I => Info.player info = player),
    Fintype.card (Menu info) * (4 * bound * √(2 * epochs * Real.log (2 * Fintype.card (Choice I) / risk)))
  :=
    rfl

/-- **Headline 10** [Farina et al. 2020], Propositions 1 and 2, by Azuma and Hoeffding. With probability at least
`1 - risk` over the sampling, the average strategy of MCCFR with external sampling is exploitable by at most the
players' confidence bounds over `epochs`: `O(√(log (1 / risk) / epochs))`. -/
theorem
  Extensive.prob_lt_exploit_le
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    (epochs    : ℕ)
    [NeZero epochs]
    {risk      : ℝ}
    (risky     : 0 < risk)
    (unit      : risk ≤ 1)
  :
    (extensive.train epochs).prob
      (fun memory =>
        (∑ player, Extensive.confidence I bound epochs risk player) / epochs < extensive.exploit memory.average) ≤
    risk
  :=
    _root_.Extensive.prob_lt_exploit_le extensive heads zerosum bounded epochs risky unit

/-- Outcome sampling for `player`, at a leaf: the reward, and no counterfactual values. -/
theorem
  Game.outcome_leaf
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (reward   : P → ℝ)
  :
    (Game.leaf reward : Game I).outcome explore strategy player = Simplex.pure (0, reward player)
  :=
    rfl

/-- Outcome sampling, at a chance node: draw one edge by the odds. -/
theorem
  Game.outcome_roll
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (odds     : Simplex E)
    (child    : E → Game I)
  :
    (Game.roll odds child).outcome explore strategy player =
    odds.bind fun e => (child e).outcome explore strategy player
  :=
    rfl

/-- Outcome sampling, at a choice: one edge is drawn everywhere. At the player's own infosets it is drawn by
`explore`, and what it records is weighted by the inverse of its probability; at another player's, by `strategy`. -/
theorem
  Game.outcome_move
    {I        : Type*}
    {E        : Type*}
    {P        : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (explore  : Strategy I)
    (strategy : Strategy I)
    (player   : P)
    (info     : I)
    (child    : Menu info → Game I)
  :
    (Game.move info child).outcome explore strategy player =
    if Info.player info = player
    then (explore info).bind fun a => ((child a).outcome explore strategy player).map fun draw =>
      ((explore info).density a)⁻¹ • Draw.single strategy info a draw
    else (strategy info).bind fun a => (child a).outcome explore strategy player
  :=
    rfl

/-- One outcome sample: a sampled path for each player, exploring by `explore` of the strategy being played. -/
theorem
  Extensive.outcome_apply
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (explore   : Strategy I → Strategy I)
    (strategy  : Strategy I)
  :
    extensive.outcome explore strategy =
    Simplex.total fun player => (extensive.game.outcome (explore strategy) strategy player).map Prod.fst
  :=
    rfl

/-- One epoch of MCCFR under any sampler: sample under the current strategy, then update with the sample. -/
theorem
  Extensive.learn_succ
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    (extensive : Extensive I)
    (sampler   : Sampler I)
    (epoch     : ℕ)
  :
    extensive.learn sampler (epoch + 1) =
    (extensive.learn sampler epoch).bind fun memory =>
    (sampler memory.current).map fun flow => memory.update flow extensive.past
  :=
    rfl

/-- **Headline 11** [Lanctot et al. 2009], Theorem 5, in expectation. If the exploration reaches every one of a
player's own histories with probability at least `floor`, the average strategy of MCCFR with outcome sampling has
expected exploitability at most external sampling's bound over `floor`. -/
theorem
  Extensive.mean_exploit_outcome_le
    {I         : Type*}
    {E         : Type*}
    {P         : Type*}
    [Fintype E]
    [Fintype P]
    [DecidableEq P]
    [Info I E P]
    [Fintype I]
    [DecidableEq I]
    [DecidableEq E]
    (extensive : Extensive I)
    (heads     : HeadsUp P)
    (zerosum   : extensive.game.Zerosum)
    {bound     : ℝ}
    (bounded   : extensive.game.Bounded bound)
    {explore   : Strategy I → Strategy I}
    {floor     : ℝ}
    (positive  : 0 < floor)
    (unit      : floor ≤ 1)
    (explores  : ∀ strategy info a, floor ≤ (explore strategy).reach (⟨info, a⟩ :: extensive.past info))
    (epochs    : ℕ)
    [NeZero epochs]
  :
    (extensive.learn (extensive.outcome explore) epochs).mean (fun memory => extensive.exploit memory.average) ≤
    (∑ player, Extensive.rate I bound epochs player) / epochs / floor
  :=
    _root_.Extensive.mean_exploit_outcome_le extensive heads zerosum bounded positive unit explores epochs

/-- **Headline 12**. What `lake exe kuhn` computes is the library's CFR [Zinkevich et al. 2007] on Kuhn poker
[Kuhn 1950]: the rational memory after any number of epochs, cast to the reals, is
`Example.Kuhn.extensive.solve`, in regret and in weight, at every action of every infoset. `Compute.solve` is a
program over `Rat` with no Mathlib in it; `Example.Kuhn.extensive` is Kuhn poker as the library's `Extensive`. -/
theorem
  Compute.Kuhn.cast_solve
    (epochs : ℕ)
    (spot   : Example.Kuhn.Spot)
    (edge   : Menu spot)
  :
    (((Compute.solve Compute.Kuhn.rules Compute.Kuhn.tree epochs).regret.get spot edge.1 : Rat) : ℝ) =
    (Example.Kuhn.extensive.solve epochs).regret spot edge ∧
    (((Compute.solve Compute.Kuhn.rules Compute.Kuhn.tree epochs).weight.get spot edge.1 : Rat) : ℝ) =
    (Example.Kuhn.extensive.solve epochs).weight spot edge
  :=
    _root_.Compute.Kuhn.cast_solve epochs spot edge

end Statement
