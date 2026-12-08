# feat(Geometry/Convex/ConvexSpace): `iConvexComb` in a module is linear in the points

Status: prepared, not submitted. Branch `A-mean`, based on Mathlib tag `v4.36.0`.

## Description

For `w : Convexity.StdSimplex R I` and a family `f : I → M` of points of an `R`-module `M`, the
convex combination `w.iConvexComb f` is the expectation of `f` under the finitely supported
probability distribution `w`. Mathlib already has its monadic laws (`iConvexComb_single`,
`iConvexComb_map`, `iConvexComb_assoc`, `iConvexComb_const`) and its expression as a sum
(`iConvexComb_eq_sum`). This PR adds that it is linear in `f`.

All additions are in `Mathlib/Geometry/Convex/ConvexSpace/Module.lean`, under the file's standing
assumptions (`[Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommMonoid M] [Module R M]
[ConvexSpace R M] [IsModuleConvexSpace R M]`):

* `iConvexComb_eq_sum_of_fintype : w.iConvexComb f = ∑ i, w.weights i • f i`
* `iConvexComb_add : w.iConvexComb (f + g) = w.iConvexComb f + w.iConvexComb g`
* `iConvexComb_const_smul : w.iConvexComb (c • f) = c • w.iConvexComb f`, for any
  `[DistribSMul S M] [SMulCommClass S R M]` (the assumptions of `isAffineMap_const_smul`)
* `iConvexComb_finsetSum`
* `StdSimplex.iConvexCombₗ S w : (I → M) →ₗ[S] M`, the bundled linear map, and
  `StdSimplex.iConvexCombₗ_apply`
* `iConvexComb_neg`, `iConvexComb_sub` (for `[AddCommGroup M]`)

Each unbundled lemma is tagged `@[to_fun]`, generating the `fun i ↦ f i + g i` forms
(`fun_iConvexComb_add`, …).

## Design choices

* No new definition of "expectation" is introduced: `iConvexComb` already is one, and
  `iConvexComb_assoc`, `iConvexComb_map`, `iConvexComb_single`, `iConvexComb_const` already are the
  laws one would state for it. A linear map `f` commuting with expectation is
  `(IsAffineMap.linearMap f).map_iConvexComb`.
* The lemmas are not `@[simp]`: `iConvexComb_eq_sum` is a `simp` lemma, so the `simp` normal form of
  these expressions is a `Finsupp.sum`, and the `simpNF` linter rejects `simp` on them.
* `iConvexComb_zero` is omitted: `simp` proves it from `iConvexComb_const`.
* `iConvexComb_eq_sum_of_fintype` has the same content as the existing
  `StdSimplex.affineMapMk_apply_eq_sum_of_fintype`, stated for `iConvexComb` itself. The existing
  lemma could be reproved from it; this PR leaves it alone.

## Overlap and dependencies

* No overlap found at `v4.36.0` (`grep` for `iConvexComb_add`, `iConvexComb_smul`,
  `iConvexComb_neg`, `iConvexComb_sub` in `Mathlib/` is empty).
* Independent of the other prepared branches.

## Before submitting

- [ ] Reset the commit author: the patch carries a placeholder author
      (`noreply@example.com`). Use `git commit --amend --reset-author` under your own identity.
- [ ] No new file is added, so no copyright header needs filling in on this branch.
- [ ] Check Mathlib's current policy on AI-assisted contributions and disclose accordingly in the
      PR description: this branch was prepared with the help of an AI assistant.
- [ ] Reviewers may prefer another name for `StdSimplex.iConvexCombₗ` (for instance
      `iConvexCombLinearMap`); it is used only by `iConvexComb_neg` and `iConvexComb_sub`.
- [ ] Rebase onto current `master` and re-run the commands of `VERIFIED.md`.
