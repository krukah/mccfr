# feat(Geometry/Convex/ConvexSpace): support of `map`, `join` and convex combinations in `StdSimplex`

Status: prepared, not submitted. Branch `A-support`, based on Mathlib tag `v4.36.0`.

## Description

The support of a point `w : Convexity.StdSimplex R X` is spelled `w.weights.support`. For general
finitely supported functions, `Finsupp.mapDomain_support` and friends only give an inclusion, because
weights may cancel. In the standard simplex weights are nonnegative, so nothing cancels and the
supports are exactly what one expects. This PR records those equalities.

All additions are in `Mathlib/Geometry/Convex/ConvexSpace/Defs.lean`, for an ordered semiring `R`
(`[PartialOrder R] [Semiring R] [IsStrictOrderedRing R]`), the generality of the surrounding file.

New lemmas, in `Convexity.StdSimplex`:

* `weights_apply_pos_iff : 0 < w.weights x ↔ w.weights x ≠ 0`
* `support_weights_single : (single x).weights.support = {x}`
* `weights_map_apply_ne_zero_iff`, `support_weights_map :
  (w.map g).weights.support = w.weights.support.image g`
* `weights_join_apply_ne_zero_iff`, `support_weights_join :
  f.join.weights.support = f.weights.support.biUnion fun w ↦ w.weights.support`
* `support_weights_duple` (for positive coefficients)
* `weights_sConvexComb_apply_ne_zero_iff`, `support_weights_sConvexComb`
* `weights_iConvexComb_apply_ne_zero_iff`, `support_weights_iConvexComb :
  (w.iConvexComb f).weights.support = w.weights.support.biUnion fun i ↦ (f i).weights.support`
* `support_weights_convexCombPair` (for positive coefficients)

Changed lemma:

* `weights_iConvexComb` was stated for `f : I → StdSimplex R I`, with the same index type on both
  sides. It is now stated for `f : I → StdSimplex R J`. The proof is unchanged. No use in Mathlib
  needed adapting (the other modules of `Mathlib/Geometry/Convex/ConvexSpace/` were rebuilt).

## Design choices

* Each `Finset` equality comes with an unbundled `… ≠ 0 ↔ ∃ …` form, which needs no `DecidableEq`
  and is the form the hypothesis of `iConvexComb_congr` uses.
* The `Finset` equalities take `[DecidableEq _]` as an argument rather than using `classical` in
  the statement.
* None of the new lemmas is tagged `@[simp]`: `support_weights_single` is already proved by `simp`
  through `support_weights_eq_singleton`, and the others would compete with `weights_map`,
  `weights_join`, `weights_iConvexComb`, which are `simp` lemmas unfolding the weights.

## Overlap and dependencies

* No overlap found at `v4.36.0`: `grep` for `support_weights` finds only
  `support_weights_nonempty`, `support_weights_eq_singleton` and `support_weights_restrict`.
* Independent of the other prepared branches. A sibling branch adds lemmas to
  `Mathlib/Geometry/Convex/ConvexSpace/Module.lean` and another adds
  `Mathlib/Geometry/Convex/ConvexSpace/Order.lean`; none of them touches the same file.

## Before submitting

- [ ] Reset the commit author: the patch carries a placeholder author
      (`noreply@example.com`). Use `git commit --amend --reset-author` under your own identity.
- [ ] No new file is added, so no copyright header needs filling in on this branch. Decide whether
      to add yourself to the `Authors:` line of `Defs.lean` (Mathlib practice: only for substantial
      contributions to a file; probably not here).
- [ ] Check Mathlib's current policy on AI-assisted contributions and disclose accordingly in the
      PR description: this branch was prepared with the help of an AI assistant.
- [ ] Rebase onto current `master`: `Defs.lean` is under active development.
- [ ] Re-run `lake build Mathlib.Geometry.Convex.ConvexSpace.Defs`, `lake exe lint-style` and
      `lake exe runLinter` after rebasing (see `VERIFIED.md` for the commands).
