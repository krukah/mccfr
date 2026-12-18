# AGENTS.md

A Lean 4 + Mathlib proof that Monte Carlo CFR converges to Nash in finite two-player zero-sum games with perfect
recall. It stands on its own as mathematics: names and docstrings come from the literature (`docs/references.md`)
and Mathlib, never from an implementation. Headlines: `src/Check/Axioms.lean`, which pins their axioms.

**Done** means `lake build --wfail` passes: the `Style/` linters run on every file and each warning names what to
write instead. One file: `lake build Mccfr.Regret.Blackwell --wfail`. `scripts/shape.py FILE...` makes every
`shape:` fix but the tactic budget, and restores a file the edits would break.

## Legible

The reader has the page and no goal view. A proof can pass every linter and still be unreadable; where short and
clear disagree, write the clear one.

- **A chain of relations is a `calc`**: a step per line, relations and `:=` in a column, every intermediate
  expression on the page. One `.trans` is fine; two is a `calc`. Model: `Weights.abs_sum_le_mul_sum`.
- **A `have` states its claim** (`have deeper : ∀ a, … = 0 :=`) unless the lemma it applies already says it. A
  proof passed as an argument becomes a `have` once it is more than one closing tactic (`by ring`).
- **Three `_` in a row hide the step.** Mid-proof, rewrite by the bare name (`rw [gather_roll]`) or name the one
  argument that matters (`(x := 0)`). In our own lemmas, make what a hypothesis or the goal determines implicit,
  so the call is `gather_mine moved`.
- **A term is one application.** A body nesting three deep, or holding a `by`, is a tactic block with its facts
  named. Past the tactic budget a lemma is missing; never pack tactics into a term to fit.
- **A `refine` splits one level**, so each bullet's goal is plain without counting `?_`.
- **A statement breaks at its relation**, then at its outermost operators, each ending its line. A `have` whose
  claim is long puts it on its own line, the relation leading the next (the linter says where).
- **A tactic list past four entries goes one per line** (`rw [`, `simp only [`). Past about eight, it is a `calc`.
- **Name a shape that recurs.** An expression written out three times in one proof is an `abbrev` (`run`, `block`).
- **Grid parity.** Pad parallel lines so shared parts share a column and only the varying part moves.
- **Names read their statement in Mathlib's words**, or the mathematics': `abs_x_le`, `x_nonneg`, `counterfactual`.
  A claim is an adjective, verb or `Is` + noun; its theorem is its lowerCamel. Hypotheses say what they assert
  (`semipos`, `moved`); siblings share a length (`rows`/`cols`); equations point simple-ward; an index keeps its
  letter (`t` an epoch, `a` a move, `e` an edge).
- **A docstring says the mathematics** in one sentence, citing a known result. A lemma whose name is its
  statement (`blackwell_nonneg`) needs none.

## Judgment

- **Define only what Mathlib cannot know**: the game, CFR's state, folds over the tree, claims. Everything else is
  an `abbrev` of Mathlib under our name. Search Mathlib first (`exact?`, grep `.lake/packages/mathlib`).
- **Preconditions are Mathlib's order and instances** (`0 < weights`, `[NeZero epochs]`). A structure carries data
  that travels together, never an invariant; prefer one that cannot fail (`flip := -transpose`).
- **A long proof is a missing lemma**: a Mathlib lemma, an equation per shape of a fold, a fact named on a
  hypothesis, one lemma per structure field, or `linarith` over named bounds.
- **Files.** Types sit at `Mccfr/`'s root; `X/` beside `X.lean` holds what builds on it. One definition and its
  theorems per file; split a folder past about ten files. No dead code.
- **`[Info I E P]` binds its own types**: single letters auto-bind, so write `{E : Type*}` only where instance
  search needs the universe fixed (`Weights (Menu info)⁺`).
- **To add a syntax form**, show nothing in `Style/Allowed.lean` says the same, then add its kind and token there.

## Theorems over the tree

Name the claim as a `Prop` and prove it with `Game.player_induction` or `Game.info_induction`: one argument per
shape, by name (`(leaf := …)`, `(roll := …)`, `(mine := …)`, `(them := …)`; `(self := …)` for a claim about one
infoset), and no case analysis of its own. A case too long for a lambda becomes a lemma with that suffix
(`_mine`). A fold gets one equation per shape, so the cases rewrite and never unfold.
Model: `src/Mccfr/Game/Gather.lean`.
