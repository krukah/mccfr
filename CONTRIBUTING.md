# Contributing

A change is ready when `lake build --wfail` passes: it runs the style linters on every file, tests them, and pins
the headline theorems' axioms. Each linter warning names what to write instead. All of them are on for `Mccfr`; where
one is off for the checks, `linter.waived` in [lakefile.toml](lakefile.toml) says why.

```bash
lake build --wfail                               # everything
lake build Mccfr.Regret.Blackwell --wfail        # one file and its imports
scripts/check.sh                                 # bridge and references
python3 .lake/packages/style/lean/shape.py FILE... # every `shape:` fix but the tactic budget
```

## Style

Not Mathlib's: a proof reads top to bottom on the page, with no goal view. Where short and clear disagree, write the
clear one.

- **One idea per line.** Keyword, name, one binder per line, `:`, statement, `:=`, body. One tactic per line. A
  tactic list past four entries goes one per line; past about eight, it is a `calc`.
- **Columns carry meaning.** Pad parallel lines so what they share sits in one column and only the difference moves.
- **A small vocabulary.** [Style/Vocabulary.lean](https://github.com/krukah/lint/blob/main/lean/Style/Vocabulary.lean) (in the shared `style` package, github:krukah/lint) lists every allowed syntax form and
  token; anything else is rejected with a hint. To add one, show nothing allowed says the same.
- **A chain of relations is a `calc`**, every intermediate expression on the page. One `.trans` is fine; two is a
  `calc`. Model: `Weights.abs_sum_le_mul_sum`.
- **A `have` states its claim** unless the lemma it applies says it. A proof passed as an argument is a `have` once
  it is more than one closing tactic.
- **No three `_` in a row.** Rewrite by the bare name or name the argument that matters; make what a hypothesis or
  the goal determines implicit.
- **A term is one application.** Deeper, or holding a `by`, it is a tactic block with its facts named.
- **A `refine` splits one level.**
- **A statement breaks at its relation**, then at its outermost operators.
- **Name a shape that recurs**: an expression written three times in one proof is an `abbrev`.
- **Past fourteen tactics a lemma is missing**: a Mathlib lemma, an equation per shape of a fold, a fact named on a
  hypothesis, or `linarith` over named bounds. Never pack tactics into a term to fit.

## Names and files

- Theorems read their statement in Mathlib's words (`abs_value_le`, `mean_le_of_forall_le`). A claim is an
  adjective, verb or `Is` + noun. Hypotheses say what they assert (`bounded`, `semipos`), never `h`; siblings share
  a length (`rows`/`cols`); an index keeps its letter (`t` an epoch, `a` a move, `e` an edge).
- A docstring says the mathematics in one sentence, citing a known result; a lemma whose name is its statement
  needs none. No other comments.
- A file's namespace is its path. Types sit at `Mccfr/`'s root; `X/` beside `X.lean` holds what builds on `X`. One
  definition and its theorems per file; split a folder past about ten files. No dead code.
- Define only what Mathlib cannot know; everything else is an `abbrev` of Mathlib under our name. Preconditions are
  Mathlib's order and instances (`0 < weights`, `[NeZero epochs]`). A structure carries data, never an invariant.
- `[Info I E P]` binds its own types; write `{E : Type*}` only where instance search needs the universe fixed.
- No `sorry` but an exercise, under a one-line `-- Exercise:` hint. No new axioms.

## Theorems over the tree

Name the claim as a `Prop` and prove it with `Game.player_induction` or `Game.info_induction`: one named argument
per shape (`(leaf := …)`, `(roll := …)`, `(mine := …)`, `(them := …)`; `(self := …)` for one infoset), no case
analysis of its own. A case too long for a lambda is a lemma with that suffix (`_mine`). A fold gets one equation per
shape. Model: `src/Mccfr/Game/Gather.lean`.

## Adding a theorem

1. Find where it belongs in [docs/review.md](docs/review.md).
2. Cite it by key, `[Author Year]`, with its source in [docs/references.md](docs/references.md) and a `checked:`
   line naming what you read.
3. A headline is pinned in [src/Check/Axioms.lean](src/Check/Axioms.lean) and listed in `README.md`; a change to an
   existing one's statement is recorded in `docs/statements.md` with the reason.
