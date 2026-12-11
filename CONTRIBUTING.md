# Contributing

The build is the reviewer. `lake build --wfail` runs the style linters on every file, tests the linters, and pins
the axioms of the headline theorems; a change is ready when it passes. No human needs to argue about layout: each
linter warning names what to write instead.

```bash
lake build --wfail                               # everything
lake env lean src/Mccfr/Regret/Blackwell.lean    # one file, once its imports are built
scripts/check.sh                                  # the roadmap's checks
```

## The house style, in human terms

The style is deliberately not Mathlib's. It is built for reading a proof top to bottom with the goal view open.

- **One idea per line.** A declaration is laid out vertically: the keyword, the name, one binder per line, `:`,
  the statement, `:=`, the body, each in its own column. A tactic block has one tactic per line. A list is on one
  line or has one entry per line.
- **Columns carry meaning.** Parallel lines are padded so that what they share sits in one column and only the
  difference moves. The linter checks the binders' colons; the rest is judgment.
- **A small vocabulary.** [src/Style/Allowed.lean](src/Style/Allowed.lean) lists every syntax form and token the
  library uses. Anything else is rejected with a hint: `obtain` for `rcases`, `refine ⟨?_, ?_⟩` for `constructor`,
  `fun x =>` for `fun x ↦`, `≤` for `≥`, a named monotonicity lemma for `gcongr`. To add a form, show that nothing
  allowed says the same, then add its kind and token there.
- **Short proofs.** Past fourteen tactics a lemma is missing. Before a long proof, look for a Mathlib lemma, an
  equation per shape of a fold, or `linarith` over named bounds.
- **Names say what they assert.** Theorems read their statement in Mathlib's words (`abs_value_le`,
  `mean_le_of_forall_le`); hypotheses are named for what they say (`bounded`, `semipos`), never `h`. Types and
  claims are `UpperCamel`; everything else is `lowerCamel`.
- **Files follow the names.** A file's namespace is its path. `X/` beside `X.lean` holds what builds on `X`. One
  definition and its theorems per file. No comments but docstrings.
- **No `sorry`, no new axioms.** `sorry` is admitted only as an exercise, under a one-line `-- Exercise:` hint.

What the linters cannot check is in [AGENTS.md](AGENTS.md): define only what Mathlib cannot know, state
preconditions as Mathlib's order and instances, keep no dead code, and prove a claim about the tree by one lemma
per shape (`_leaf`, `_roll`, `_mine`, `_them`) combined by `Game.player_induction`.

## Adding a theorem

1. Read [docs/review.md](docs/review.md) to find where it belongs.
2. Cite the result it formalizes by key, `[Author Year]`, and add the source to
   [docs/references.md](docs/references.md) with a `checked:` line naming the theorem or page you read. Cite
   nothing from memory.
3. A new headline is pinned in [src/Check/Axioms.lean](src/Check/Axioms.lean) and listed in
   [docs/roadmap.md](docs/roadmap.md); changing the statement or hypotheses of an existing one is recorded in
   `docs/statements.md` with the reason.

Code meant for Mathlib is rewritten in Mathlib's style before it goes upstream; the house style stays here.
