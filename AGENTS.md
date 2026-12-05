# AGENTS.md

A Lean 4 + Mathlib proof that Monte Carlo CFR converges to Nash in finite two-player zero-sum games with perfect
recall, mirroring the Rust crate `mccfr` (`noether-labs/crates/mccfr`) over `ℝ`. Players are any finite type `P`;
only the Nash results assume `HeadsUp P` and `Form.Zerosum`. Headlines: `src/Check/Axioms.lean`.

**Done** means `lake build --wfail` passes: the `Style/` linters run on every file and each warning names what to
write instead; `src/Check/` pins the headlines' axioms and tests the linters. One file:
`lake env lean src/Mccfr/Regret/Blackwell.lean`.

## Judgment

The linters check form. These they cannot:

- **Define only what Mathlib cannot know**: the game, CFR's state, folds over the tree, claims. Everything else is
  an `abbrev` of Mathlib under our name. Search Mathlib first (`exact?`, grep `.lake/packages/mathlib`).
- **Preconditions are Mathlib's order and instances** (`0 < weights`, `[NeZero epochs]`). A structure carries data
  that travels together, never an invariant; prefer one that cannot fail (`flip := -transpose`).
- **No dead code.**
- **Files.** Types sit at `Mccfr/`'s root; `X/` beside `X.lean` holds what builds on it. One definition and its
  theorems per file, split a folder past about ten files.
- **Shallow proofs.** Before a long proof, reach for a Mathlib lemma, an equation per shape of a fold, a fact named
  on a hypothesis, one lemma per structure field, or `linarith` over named bounds.
- **Names read their statement in Mathlib's words**: `abs_x_le`, `x_nonneg`, `mean_le_of_forall_le`. A claim is an
  adjective, verb or `Is` + noun; its theorem is its lowerCamel. Hypotheses say what they assert (`semipos`,
  `moved`); siblings share a length (`rows`/`cols`); equations point simple-ward.
- **Grid parity.** Pad parallel lines so shared parts share a column and only the varying part moves.
- **To add a syntax form**, show nothing in `Style/Allowed.lean` says the same, then add its kind and token there.

## Theorems over the tree

Name the claim as a `Prop`, prove it closed under each shape with lemmas suffixed `_ending`, `_chance`, `_myturn`,
`_urturn` (and `_self` for a claim about one infoset), then combine them with `Form.player_induction` or
`Form.info_induction` and no case analysis of its own. A fold gets one equation per shape, so closure lemmas rewrite
and never unfold. Model: `src/Mccfr/Form/Cfactual/Mass.lean`.
