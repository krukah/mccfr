# AGENTS.md

Guidance for coding agents working in this repository.

## Project Overview

A Lean 4 + Mathlib formalization of the convergence of Monte Carlo CFR to Nash equilibrium. It
mirrors the game-agnostic Rust crate `mccfr` in robopoker (`noether-labs/crates/mccfr`). We prove
the algorithm over `ℝ`, not the Rust code: no `f32`, no concurrency, no trait plumbing.

Scope: finite two-player zero-sum games with perfect recall.

```mermaid
flowchart LR
  M[Regret matching bound] --> F[Folk theorem, matrix games]
  M --> C[Vanilla CFR → Nash]
  G[Game tree + perfect recall] --> D[Regret decomposition]
  D --> C
  F --> C
  C --> S[MCCFR → Nash, any unbiased scheme]
```

## Status

Every milestone is proved, with no `sorry`.

| Milestone | Directory | Headline |
|---|---|---|
| Regret matching bound (Blackwell) | `Mccfr/Simplex/`, `Mccfr/Regret/` | `Regret.cumRegret_le` |
| Folk theorem + self-play, matrix games | `Mccfr/Normal/` | `Normal.Game.isNash_solve` |
| Game tree, perfect recall, reach | `Mccfr/Form/`, `Mccfr/Choice/`, `Mccfr/Strategy/` | |
| Regret decomposition | `Mccfr/Form/`, `Mccfr/Extensive/` | `Form.decomposes` |
| Vanilla CFR → Nash | `Mccfr/Memory/`, `Mccfr/Extensive/` | `Extensive.isNash_average` |
| MCCFR → Nash | `Mccfr/Lottery/`, `Mccfr/Extensive/` | `Extensive.mean_exploit_le` |

## Build

```bash
lake build                                     # whole library; the only gate
lake env lean Mccfr/Regret/Blackwell.lean      # one file, fastest signal (build its imports first)
```

Done means: `lake build` green with no warnings, and `#print axioms` on each headline shows only `propext`,
`Classical.choice` and `Quot.sound` (a `sorry` shows up as `sorryAx`).

## Principles

The repository is **deep compositions of shallow Mathlib logic**. Mathlib supplies the mathematics; this repo
supplies names for the concepts CFR builds on, and the few definitions only CFR has.

### What we define, and what we alias

We define only what Mathlib cannot know:

- **The game:** `Info` (an infoset's menu and seat), `Form` (the extensive form: the rules as a tree), `Recalls`
  and `Extensive` (perfect recall).
- **CFR's state:** `Memory`, `Trace`.
- **Folds over the tree:** `value`, `cfactual`, `mass`, `sample`.
- **Claims:** a `Prop` that names what a theorem says (see below).

Everything else is Mathlib under this repo's name, an `abbrev` (or a one-line `def`) whose docstring says what it
is:

| Concept | Is |
|---|---|
| `Weights E` | `E → ℝ` |
| `Simplex E` | `Convexity.StdSimplex ℝ E`: weights `0 ≤`, `≤ 1`, summing to one; `map`, `join`, compactness |
| `Lottery V` | `Convexity.StdSimplex ℝ V`: `pure` is `single`, `bind` is `join` after `map` |
| `expect`, `mean` | `Finsupp.linearCombination` over a lottery's weights |
| `support` | `Function.support` of the weights: a `Set`, so `v ∈ lottery.support` |
| `View`, `Game` | `Matrix Row Col ℝ`; `cfactual` is `Matrix.mulVec`, `Game.flip` is the negated transpose |
| `Menu info` | the subtype of `Info.menu info : Finset E` |
| `Choice`, `Strategy`, `Table` | a `Σ` and two `∀` over infosets |
| edges | `[Fintype E]`, no class of our own |

Rules that follow:

- **Before defining, search Mathlib.** Look for a type, an operation and its lemmas (`exact?`, `#check`, grep
  `.lake/packages/mathlib`). If it exists, alias it. If it is deprecated, use its replacement (`stdSimplex` →
  `Convexity.StdSimplex`).
- **Local vocabulary is thin.** An alias may add accessors that read better than Mathlib's (`Simplex.density`,
  `density_nonneg`, `sum_density`, `Simplex.mk`) and a few `@[simp]` bridges (`Simplex.density_mk`). It adds no new
  mathematics.
- **Preconditions are Mathlib's order and instances,** not new structures: `normalize` takes `0 < weights`
  (pointwise: non-negative, not all zero); a side condition callers would thread everywhere is an instance
  (`[NeZero epochs]`). A structure is for data that travels together (`Extensive`, `Memory`, `Play`), never for
  an invariant Mathlib can state.
- **Invariants by construction.** Prefer a representation where the invariant cannot fail over a field that
  proves it: `Game.flip := -game.transpose` makes zero-sum a theorem, not an obligation.
- **No dead code.** Delete what no proof uses. Rust parity lives in names and docstrings, not in unused
  definitions.

### Shallow proofs

A proof is a few rewrites and applications of named lemmas. Past about ten tactics it is missing a lemma. Split
it, in this order of preference:

1. **A Mathlib lemma** that already says it (`Fintype.sum_pos`, `Matrix.mulVec_transpose`, `map_finsuppSum`).
2. **An equation lemma per shape** of a fold, so no proof unfolds a definition by hand (below).
3. **A fact about a hypothesis,** named on it: `Weighted.weight_nonneg`, `Weighted.sum_weight`.
4. **One lemma per field** when the goal is a structure: `sampled_sum_entry` proves `Sampled.entry`.
5. **`linarith` over named bounds** instead of a `calc` that restates them.

### Theorems over the tree

The tree has four shapes from one seat's side: an ending, a chance node, the seat's own choice, another seat's
choice. Every theorem over the tree is written the same way:

1. **Name the claim** as a `Prop` over the tree: `Decomposes`, `Draws`, `Unbiased`, `Unseen`, `Capped`,
   `Weighed`. What flows down (`seen`, `other`, `bounded`) is quantified inside it.
2. **Prove it closed under each shape,** one lemma per shape, suffixed for the shape, arguments in the
   principle's order:

   | Shape | Suffix | Arguments |
   |---|---|---|
   | ending | `_ending` | `payoff` |
   | chance | `_chance` | `odds child previous` |
   | the seat's own choice | `_owned` | `node child previous` |
   | another seat's choice | `_other` | `node child distinct previous` |

   When the claim is about one infoset `info`, the seat's own choice splits further: `_self` at `info` itself,
   `_owned` at any other infoset, and `_mine` combines the two for the principle.
3. **Apply `Form.seat_induction`** to the four lemmas. The theorem has no case analysis of its own:

   ```lean
   :=
     seat_induction
       weighed_ending
       weighed_chance
       weighed_mine
       weighed_other
       seat
       game
   ```

A fold gets the same treatment as a lemma family: one equation per shape (`mass_chance`, `mass_self`,
`mass_owned`, `mass_other`, and likewise for `cfactual`), so the closure lemmas rewrite by shape and never unfold
the fold.

## Naming

- **Path = namespace.** The first folder names the namespace: `Mccfr/Regret/Gain.lean` declares in
  `namespace Regret`, the Lean form of "no free functions". Types sit at the root like Rust's re-exports
  (`use crate::*`), whatever their Rust module path (`state/spec/game.rs` → `Mccfr/Form.lean`). One definition and
  its theorems per file; a headline result (`Blackwell`) gets its own.
- **A folder holds a file's dependents.** `X/` sits beside `X.lean` and holds what builds on it, keeping the
  namespace: `Mccfr/Extensive/Trace/Variance.lean` builds on `Extensive/Trace.lean` and declares in
  `namespace Extensive`, so dot notation (`extensive.noise`) still works. Split a folder past about ten files
  this way, so the tree stays narrow and deep.
- **Rust parity.** Rust names translate mechanically: `fn cum_regret` → `cumRegret`. Traits drop the `Cfr` prefix,
  since everything here is CFR: `trait CfrInfo` → `Info`, and `trait CfrGame` is `Form`, the extensive form. Files
  take the name in UpperCamel. Lean-only concepts get one word (`potential`).
- **Lean's casing, exactly.** Types, structures and `Prop`-valued definitions (claims) are `UpperCamel`; other
  definitions are `lowerCamel` (a `Set` is not a `Prop`: `support`); theorems and proof fields are `snake_case`
  statements that keep each definition's own casing: `cumRegret_succ`, `potential_cumRegret_le`, `mass_owned`.
- **Public names speak Mathlib; local names speak ours.** A theorem, claim or field that other files cite uses
  Mathlib's vocabulary, so it reads and searches like Mathlib: named for its conclusion (`density_nonneg`,
  `sum_density`, `abs_value_le`, `other_eq_zero`), `0 ≤ x` over `x ≥ 0`, `nonneg`/`pos`/`le`/`eq`/`mem` for the
  shape. A claim is an adjective (`Bounded`, `Unseen`), a verb (`Recalls`, `Scales`, `Decomposes`), or `Is` plus
  a noun (`IsNash`), and its theorems take its lowerCamel form (`isNash_average`). Hypotheses, `let`s and binders
  are local, and keep the aligned words below (`semipos`, `unitary`, `moved`).
- **Names read the statement left to right.** `|x| ≤ b` is `abs_x_le`, not `x_abs_le`; a hypothesis the name cannot
  show is `_of_` it (`expect_map_of_isLinearMap`, `mean_le_of_forall_le`, `exploit_le_of_isNash`); an equation to
  a non-obvious right side names it (`regret_eq_sum_cumRegret`). Support facts come in pairs: `mem_support_bind_of_mem`
  builds a draw, `exists_of_mem_support_bind` takes one apart. A tree claim's closure lemmas are named for the claim
  (`averaged_owned`), and the theorem is the claim itself (`capped`, `unseen`).
- **Aligned lengths.** Sibling local names share a character count so paired lines align: `density`/`semipos`/`unitary`,
  `Row`/`Col`, `rows`/`cols`, `keep`/`flip`, `current`/`average`, `cfactual`/`expected`. Prefer one such word to a
  multi-word Rust name, and keep the Rust name in the docstring: `current` is ``Rust: `Profile::iterated_strategy` ``.
- **Words for named things, letters for bound ones.** Arguments, hypotheses, `let`s and `intro`s get words
  (`regret`, `cfactual`, `epoch`). Hypotheses say what they assert, never `h`: `bounded`, `positive`, `semipos`
  (`0 ≤ x`), `semineg` (`x ≤ 0`), `moved` (`info ≠ node`), `distinct` (another seat). Variables bound inside one
  expression get one letter, like a Rust closure: `∑ e`, `∀ t e e'`. `UpperCamel` is for types and claims.
- **Type parameters are one capital,** like Rust generics: `I` for infosets, `E` for edges, `V` for values
  (`{E : Type*}`, `[Info I E]`, `Form I`), which leaves the words for the classes. `Row`/`Col` stay words, aligned
  with `rows`/`cols`.
- **Explicit expressions.** Never `open`; qualify (`Fintype.card`). No coercions or `CoeFun`: write
  `policy.density e`. Reuse Mathlib notation: `R⁺`, `⬝ᵥ`, `∑`.
- **Equations point simple-ward.** `∑ e, density e = 1`, not `1 = …`, so `rw` and `simp` simplify.
- **Mathlib clashes.** `Tree`, `Perfect` and `Random` are taken at the root, a local `Lottery.total` hides
  Mathlib's `StdSimplex.total` (write `Convexity.StdSimplex.total lottery`), and `recall` is a command, so it
  cannot name a hypothesis or field.

## Layout

No autoformatter exists; write vertically, one idea per line, so a declaration reads like a Rust method chain.
120 columns, matching robopoker's `rustfmt.toml`.

- **Declarations:** keyword alone; name at 2; each binder at 4; `:` at 2; statement at 4; `:=` at 2; body at 4.
- **Tactic bodies:** `by` alone at 4, one tactic per line at the same indent. No blank lines inside. A field,
  `have` or `calc` step proved by a single tactic stays on one line: `semipos _ := by positivity`.
- **Term bodies:** a proof that only applies lemmas is a term, one argument per line (`seat_induction` above).
- **Structures:** `where` / `extends` at 2, fields at 4.
- **Header:** imports, then `namespace` directly below, a blank line, and a `variable` block with one binder per
  line at 2. Split grouped binders: `{Row : Type*}` and `{Col : Type*}`, not `{Row Col : Type*}`.
- **Lists:** a multi-entry `rw`/`simp` puts one lemma per line and `]` alone at the tactic's indent. When an entry
  starts with `← `, indent the others 2 more so lemma names align.
- **Chains:** `calc lhs` then one `_ ≤ rhs := by` per step; `then`, `else`, and each `match` arm on their own lines.
- **Long statements:** past about 80 columns, break after the top-level operator, which trails its line; each side
  starts at the statement's indent (`lhs =` then `rhs`). Applications break one argument per line.
- **Products:** a long product breaks one factor per line, operator trailing: `reach *`, then `policy ⬝ᵥ`, then the
  table. A sum of two named terms breaks after `+`, so `budget … 0 +` sits over `budget … 1`. A pair breaks after
  its comma, its second component one column in.

### Grid parity

Parallel things are laid out as a grid, so the eye reads the column that varies and nothing else. Look for parity
everywhere and make it visible.

- **Separators:** in every vertical run, pad names so the separators line up. Binders in a signature or `variable`
  block align their `:`; structure fields align their `:`; fields in a `where` block align their `:=`.
- **Runs:** consecutive `have`, `obtain` or `let` lines at one indent align their `:=`, one run per keyword, so a
  `have` never pads to an `obtain`. One-line `match` arms align their `=>`: `| 0     =>` over `| t + 1 =>`.
- **Parallel lines:** when adjacent lines say the same thing to different arguments, pad *inside* the expression so
  shared parts start in one column and only the varying part moves. A missing argument leaves a gap:

  ```lean
  rw [
    cfactual_owned strategy other info edge child moved,
    mass_owned     strategy other info      child moved
  ]
  ```

  Pad arguments of unequal length (`first  0 1` over `second 1 0`), trailing operators
  (`value (comparator.splice strategy seat) seat -` over `value                    strategy seat       =`), and
  prefixes that play the same role (`epochs *` padded to the width of `∑ t ∈ Finset.range epochs,`).
- **Signs:** pad the unsigned sibling one space so `payoff` sits under `-payoff`, and stack a law's two sides:
  ` play.flip.value epochs =` over `-play.keep.value epochs`.
- **Families:** sibling declarations (one lemma per shape, `keep`/`flip`, `rows`/`cols`) share one layout, binder
  for binder, and take the same arguments explicitly, so the family reads as a table down the file and its uses
  line up (`mass_owned` and `mass_other` both take `strategy other info child`).

## Comments

Default to none. A docstring is one short line saying what a thing means, ending in ``Rust: `Name` `` when it has a
counterpart. Never a banner or `TODO`. The one exception: an exercise is a `sorry` under a one-line `-- Exercise:`
hint; nothing else may contain `sorry`.

Reference files: `Mccfr/Simplex.lean` (an alias onto Mathlib), `Mccfr/Simplex/Normalize.lean` (a definition and
its theorems), `Mccfr/Form/Cfactual/Mass.lean` (a fold, its shape equations, and two tree theorems).
