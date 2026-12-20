# Contributing

The build is the reviewer. `lake build --wfail` runs the style linters on every file, tests the linters, and pins
the axioms of the headline theorems; a change is ready when it passes. No human needs to argue about layout: each
linter warning names what to write instead.

```bash
lake build --wfail                               # everything
lake build Mccfr.Regret.Blackwell --wfail        # one file and its imports
scripts/check.sh                                 # the extra checks (bridge, references, executables)
scripts/shape.py FILE...                         # makes every `shape:` fix but the tactic budget
```

## The house style, in human terms

The style is deliberately not Mathlib's. It is built for reading a proof top to bottom on the page: the goal view
confirms a step, and is never needed to follow one.

- **One idea per line.** A declaration is laid out vertically: the keyword, the name, one binder per line, `:`,
  the statement, `:=`, the body, each in its own column. A tactic block has one tactic per line. A list is on one
  line or has one entry per line.
- **Columns carry meaning.** Parallel lines are padded so that what they share sits in one column and only the
  difference moves. The linter checks the binders' colons; the rest is judgment.
- **A small vocabulary.** [src/Style/Vocabulary.lean](src/Style/Vocabulary.lean) lists every syntax form and token the
  library uses. Anything else is rejected with a hint: `obtain` for `rcases`, `refine ⟨?_, ?_⟩` for `constructor`,
  `fun x =>` for `fun x ↦`, `≤` for `≥`, a named monotonicity lemma for `gcongr`. To add a form, show that nothing
  allowed says the same, then add its kind and token there.
- **Clear before short.** A chain of relations is a `calc` with every intermediate expression on the page, not
  nested `.trans`. A `have` states its claim. A lemma that needs three `_` in a row is a `rw` by its bare name, or has binders that should be implicit. A
  term is one application; anything deeper is a tactic block with its facts named.
- **Short proofs.** Past fourteen tactics a lemma is missing: look for a Mathlib lemma, an equation per shape of a
  fold, or `linarith` over named bounds. Packing tactics into a term to fit the budget is worse than going over it.
- **Names say what they assert.** Theorems read their statement in Mathlib's words (`abs_value_le`,
  `mean_le_of_forall_le`); hypotheses are named for what they say (`bounded`, `semipos`), never `h`. Types and
  claims are `UpperCamel`; everything else is `lowerCamel`.
- **Files follow the names.** A file's namespace is its path. `X/` beside `X.lean` holds what builds on `X`. One
  definition and its theorems per file. No comments but docstrings.
- **No `sorry`, no new axioms.** `sorry` is admitted only as an exercise, under a one-line `-- Exercise:` hint.

### What the linters cannot check: legibility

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

### Judgment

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
- **To add a syntax form**, show nothing in `Style/Vocabulary.lean` says the same, then add its kind and token there.

### Theorems over the tree

Name the claim as a `Prop` and prove it with `Game.player_induction` or `Game.info_induction`: one argument per
shape, by name (`(leaf := …)`, `(roll := …)`, `(mine := …)`, `(them := …)`; `(self := …)` for a claim about one
infoset), and no case analysis of its own. A case too long for a lambda becomes a lemma with that suffix
(`_mine`). A fold gets one equation per shape, so the cases rewrite and never unfold.
Model: `src/Mccfr/Game/Gather.lean`.

## Adding a theorem

1. Read [docs/review.md](docs/review.md) to find where it belongs.
2. Cite the result it formalizes by key, `[Author Year]`, and add the source to
   [docs/references.md](docs/references.md) with a `checked:` line naming the theorem or page you read. Cite
   nothing from memory.
3. A new headline is pinned in [src/Check/Axioms.lean](src/Check/Axioms.lean) and listed in
   the table in `README.md`; changing the statement or hypotheses of an existing one is recorded in
   `docs/statements.md` with the reason.

Code meant for Mathlib is rewritten in Mathlib's style before it goes upstream; the house style stays here.
