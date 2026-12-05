# AGENTS.md

A Lean 4 + Mathlib proof that Monte Carlo CFR converges to Nash in finite two-player zero-sum games with perfect
recall. Games have any finite type of players `P`; regret bounds hold for any number, and only the Nash results
assume `HeadsUp P` and `Form.Zerosum`. It mirrors the Rust crate `mccfr` (`noether-labs/crates/mccfr`) over `ℝ`: no
`f32`, concurrency or trait plumbing. Every milestone is proved without `sorry`; [docs/review.md](docs/review.md)
maps the files.

| Milestone | Headline |
|---|---|
| Regret matching (Blackwell) | `Regret.cumRegret_le` |
| Folk theorem + self-play, matrix games | `Normal.Game.isNash_solve` |
| Regret decomposition | `Form.decomposes` |
| Vanilla CFR → Nash | `Extensive.isNash_average` |
| MCCFR → Nash | `Extensive.mean_exploit_le` |

**Done** means `lake build` is green with no warnings, and `#print axioms` on each headline shows only `propext`,
`Classical.choice` and `Quot.sound`. For one file: `lake env lean src/Mccfr/Regret/Blackwell.lean`.

## Principles

Deep compositions of shallow Mathlib logic. We define only what Mathlib cannot know: the game (`Info`, `Form`,
`Recalls`, `Extensive`), CFR's state (`Memory`, `Trace`), folds over the tree (`value`, `cfactual`, `mass`,
`sample`), and claims. Everything else is a Mathlib `abbrev` under our name:

| Ours | Mathlib |
|---|---|
| `Weights E` | `E → ℝ` |
| `HeadsUp P` | `Fintype.card P = 2`, assumed only where two-player zero-sum needs it |
| `Simplex E` | `Convexity.StdSimplex ℝ E`; `pure` is `single`, `bind` is `join` after `map` |
| `mean`; `support` | `Finsupp.linearCombination` of the weights; `Function.support` of the weights |
| `Game` | `Matrix Row Col ℝ`; `cfactual` is `mulVec`, `flip` the negated transpose |
| `Menu info`; `Choice`, `Strategy`, `Table` | a subtype of `Info.menu info`; a `Σ` and two `∀` over infosets |

- **Search Mathlib first** (`exact?`, `#check`, grep `.lake/packages/mathlib`); alias what exists, never a
  deprecated name. An alias adds readable accessors (`Simplex.density`, `sum_density`), no mathematics.
- **Preconditions are Mathlib's order and instances** (`0 < weights`, `[NeZero epochs]`). A structure is for data
  that travels together, never an invariant; prefer one that cannot fail (`flip := -transpose` makes zero-sum a
  theorem).
- **No dead code.** Rust parity lives in names and docstrings.
- **Shallow proofs.** Past about ten tactics a lemma is missing. Reach for, in order: a Mathlib lemma, an equation
  per shape of a fold, a fact named on a hypothesis (`Weighted.sum_weight`), one lemma per structure field,
  `linarith` over named bounds.

### Theorems over the tree

Name the claim as a `Prop` (`Decomposes`, `Capped`, `Unseen`), quantifying what flows down inside it. Prove it
closed under each shape, then apply `Form.player_induction` to the four lemmas with no case analysis of its own:

| Shape | Suffix | Arguments |
|---|---|---|
| ending | `_ending` | `payoff` |
| chance | `_chance` | `odds child previous` |
| the player's own choice | `_myturn` | `node child previous` |
| another player's choice | `_urturn` | `node child distinct previous` |

For a claim about one infoset, the player's own choice splits into `_self` (at `info`) and `_myturn` (elsewhere),
and `Form.info_induction` takes all five. A fold gets one equation per shape (`mass_chance`, `mass_self`,
`mass_myturn`, `mass_urturn`), so closure lemmas rewrite and never unfold.

## One form per idea

`Style/Allowlist.lean` is a syntax linter that runs in every file: any syntax kind or token missing from
`Style/Allowed.lean` is a warning, so the build fails. The list holds exactly what the library uses. To add a
form, show nothing on the list says the same thing, then add its kind and token in the same change.

| Idea | Write | Never |
|---|---|---|
| destructure, substitute | `obtain ⟨a, b⟩ :=`, `obtain a \| b :=`, `obtain rfl :=` | `rcases`, `rintro`, `subst` |
| use a lemma | `exact`, or `refine` with `?_` | `apply`, `constructor` |
| a proof that only applies lemmas | a term | `by exact` |
| rewrite, then close | `rw [ … ]` then `exact`; `simpa … using` | `rwa` |
| unfold a definition | `rw [name]`, `simp only [name]` | `unfold`, `dsimp`, `delta` |
| rearrange terms | a named lemma (`mul_left_comm`), else `ring`, `abel` | `ring_nf`, `abel_nf` |
| monotonicity | the named lemma (`add_le_add`, `Finset.sum_le_sum`) | `gcongr` |
| contradiction | the contrapositive lemma (`mul_ne_zero`) | `by_contra` |
| a function | `fun x => …` | `λ`, `↦`, `(· + x)` |
| a bounded quantifier | `∀ x ∈ s, …` | `∀ x, x ∈ s → …` |
| order, inequality | `≤`, `<`, `≠` | `≥`, `>`, `¬ (a = b)` |
| type parameters | `{I : Type*}` | `universe`, `Type u` |
| a theorem | `theorem`, public | `lemma`, `private`, `example` |
| several tactics | one per line | `;`, `<;>` |

## Naming

- **Layout of files.** All Lean sits under `src/` (Lake's `srcDir`), beside `atlas/`, `docs/` and `.github/`; paths
  here are relative to it. The first folder is the namespace (`Mccfr/Regret/Gain.lean` is `namespace Regret`); types
  sit at the root, as Rust re-exports them. `X/` beside `X.lean` holds what builds on it, in the same namespace
  (`Extensive/Trace/Variance.lean` is `namespace Extensive`); split any folder past about ten files. One
  definition and its theorems per file.
- **Every folder has its file.** No `X/` without `X.lean` (`Style/Layout.lean` warns). A folder with no root
  definition gets an umbrella `X.lean` that only imports its leaves, as `Mccfr.lean` and `Style.lean` do
  (`Mccfr/Regret.lean`, `Mccfr/Normal.lean`).
- **Rust parity.** `fn cum_regret` → `cumRegret`; traits drop `Cfr` (`CfrInfo` → `Info`, `CfrGame` → `Form`).
  Lean-only concepts get one word (`potential`).
- **Casing.** Types and claims `UpperCamel`, other definitions `lowerCamel`, theorems `snake_case` keeping each
  definition's casing (`cumRegret_succ`, `isNash_average`). Type parameters are one capital: `I`, `E`, `V`.
- **Public names read their statement left to right, in Mathlib's words.** `|x| ≤ b` is `abs_x_le`; `0 ≤ x` is
  `x_nonneg`; a hidden hypothesis is `_of_` it (`mean_le_of_forall_le`); a non-obvious right side is named
  (`sum_gain_eq_sum_cumRegret`). Support facts pair up: `mem_support_bind_of_mem` builds a draw,
  `exists_of_mem_support_bind` takes one apart. A claim is an adjective, verb or `Is` + noun, and its theorem is
  its lowerCamel form (`capped`, `averages_myturn`).
- **Local names are words, aligned by length.** Hypotheses say what they assert, never `h`: `semipos` (`0 ≤ x`),
  `semineg`, `bounded`, `moved` (`info ≠ node`), `distinct` (another player). Siblings share a length
  (`rows`/`cols`, `myturn`/`urturn`, `current`/`average`). Variables bound in one expression get one letter (`∑ e`).
- **Explicit.** Never `open`; equations point simple-ward (`∑ e, d e = 1`).
- **Clashes.** `Tree`, `Perfect`, `Random` are taken at the root; `Simplex.total` hides `StdSimplex.total`;
  `recall` is a command.

## Layout

Write vertically, one idea per line, within 120 columns.

- **Declarations:** keyword alone; name at 2; binders at 4; `:` at 2; statement at 4; `:=` at 2; body at 4.
  `by` alone, one tactic per line, no blank lines; a one-tactic `have` stays on one line. A proof that only
  applies lemmas is a term, one argument per line.
- **Header:** imports, `namespace`, blank line, `variable` with one binder per line (`{Row : Type*}` and
  `{Col : Type*}`, never grouped).
- **Lists and chains:** one `rw`/`simp` lemma per line, `]` alone; with a `← ` entry, indent the rest 2 more.
  `calc lhs` then one `_ ≤ rhs := by` per step.
- **Breaks:** past about 80 columns, break after the top-level operator, which trails its line; applications
  break one argument per line.

**Grid parity.** Parallel things form a grid, so only the varying column moves. Align `:` in binders and fields,
`:=` in `where` blocks and in runs of one keyword (`have`, `obtain`), `=>` in one-line `match` arms. Pad inside
parallel lines so shared parts share a column, leaving gaps for missing arguments, as `gain` does under
`(comparator.splice`. Sibling declarations share one layout, binder for binder.

```lean
rw [
  cfactual_myturn strategy reach info edge child moved,
  mass_myturn     strategy reach info      child moved
]
```

## Comments

None by default. A docstring is one short line ending in ``Rust: `Name` `` when there is one. No banners or
`TODO`. Only an exercise may hold `sorry`, under a one-line `-- Exercise:` hint.

Reference files: `Mccfr/Simplex.lean` (an alias), `Mccfr/Simplex/Normalize.lean` (a definition and its
theorems), `Mccfr/Form/Cfactual/Mass.lean` (a fold, its shape equations, two tree theorems).
