# feat(Analysis/Convex): the von Neumann minimax theorem for matrix games

Status: prepared, not submitted. Branch `B-minimax`, based on Mathlib tag `v4.36.0`.

## Description

`Mathlib/Topology/Sion.lean` proves Sion's minimax theorem and lists "Spell out the particular case
of von Neumann theorem" as a TODO. This PR does so for matrix games, in a new file
`Mathlib/Analysis/Convex/Minimax.lean`, and removes the TODO.

For a real matrix `A : Matrix m n ℝ` over finite nonempty types, with mixed strategies
`x : Convexity.StdSimplex ℝ m` and `y : Convexity.StdSimplex ℝ n` and payoff
`x.weights ⬝ᵥ A *ᵥ y.weights` to the row player:

* `Matrix.exists_isSaddlePointOn_stdSimplex`: there are `y₀` and `x₀` with
  `IsSaddlePointOn univ univ (fun y x ↦ x.weights ⬝ᵥ A *ᵥ y.weights) y₀ x₀`, that is
  `x.weights ⬝ᵥ A *ᵥ y₀.weights ≤ x₀.weights ⬝ᵥ A *ᵥ y.weights` for all `x`, `y`: a Nash
  equilibrium in mixed strategies.
* `Matrix.iSup_iInf_dotProduct_mulVec_eq_iInf_iSup`:
  `⨆ x, ⨅ y, x.weights ⬝ᵥ A *ᵥ y.weights = ⨅ y, ⨆ x, x.weights ⬝ᵥ A *ᵥ y.weights`.

Supporting lemma:

* `Convexity.StdSimplex.convex_range_weights`: the weight vectors of the points of
  `StdSimplex R ι` form a convex subset of `ι → R`, for an ordered semiring `R` and finite `ι`.

## Design choices

* Mixed strategies are `Convexity.StdSimplex ℝ m`, not the set `stdSimplex ℝ m`, which is
  deprecated at this tag in favour of the former. Sion's theorem is about subsets of topological
  vector spaces, so it is applied to the ranges of `StdSimplex.weights`, compact by
  `StdSimplex.compactSpace` and `StdSimplex.isEmbedding_toFun_comp_weights`.
* The suprema and infima range over the types of mixed strategies, so no `⨆ x ∈ s` in the
  conditionally complete lattice `ℝ` is needed. Boundedness comes from compactness.
* `IsSaddlePointOn X Y f a b` has `a` minimising and `b` maximising, so the saddle point is stated
  with the column player's strategy first.
* The value equality is derived from the saddle point, not from `Sion.minimax'`, which is stated
  for complete linear orders.
* Location: the statement is about `Matrix` and `StdSimplex`, so it does not fit in
  `Mathlib/Topology/` beside `Sion.lean`; `Mathlib/Analysis/Convex/` is where `Quasiconvex.lean`,
  which `Sion.lean` imports, lives. Reviewers may prefer `Mathlib/Analysis/Matrix/` or a
  game-theory folder (see overlap below).
* Not included, as natural follow-ups: the pure-strategy forms
  `⨆ x, ⨅ j, (x.weights ᵥ* A) j = ⨅ y, ⨆ i, (A *ᵥ y.weights) i`, the general statement for a
  continuous bilinear map on compact convex sets, and a definition of the value of a matrix game.

## Overlap and dependencies

* **Mathlib PR #39393** (von Neumann minimax for matrix games, in
  `Mathlib/GameTheory/MatrixGame.lean`) is open with merge conflicts at the time of preparation.
  The two must not both go in: before submitting, read its current state and either offer this
  proof there, or submit this one referring to it. This branch differs in deriving the theorem
  from `Sion.lean` and in using `Convexity.StdSimplex`.
* **elazarg/GameTheory** proves a minimax theorem by existence of a value
  (`GameTheory/Analysis/Minimax.lean`, `exists_value`). The roadmap this branch comes from intends
  Tier B to be submitted jointly with that library's author, so that Mathlib gets one version.
* Independent of the other prepared branches (no shared file apart from one line of `Mathlib.lean`).
  The regret-matching branch gives a second, quantitative route to the same theorem; it does not
  depend on this one.

## Before submitting

- [ ] Fill in the copyright header of `Minimax.lean`. It contains two visible placeholders:
      `Copyright (c) 2026 <owner>. All rights reserved.` and
      `Authors: <to be filled by the owner>`. Mathlib's header linter accepts them syntactically,
      so nothing will flag them for you.
- [ ] Reset the commit author: the patch carries a placeholder author
      (`noreply@example.com`). Use `git commit --amend --reset-author` under your own identity.
- [ ] Check Mathlib's current policy on AI-assisted contributions and disclose accordingly in the
      PR description: this branch was prepared with the help of an AI assistant.
- [ ] Re-read Mathlib PR #39393 and coordinate with its author.
- [ ] Contact the author of elazarg/GameTheory about co-authoring; add them to `Authors:` and as
      `Co-authored-by:` if they agree.
- [ ] Rebase onto current `master` (regenerate `Mathlib.lean` with `lake exe mk_all`) and re-run
      the commands of `VERIFIED.md`.
