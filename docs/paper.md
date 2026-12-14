# Draft: Monte Carlo Counterfactual Regret Minimization Converges, Formally

*A draft write-up for CPP or ITP, or an arXiv note. Authors, affiliations and acknowledgements are the owner's to
fill. Every citation key is an entry of [references.md](references.md), checked against its source.*

## Abstract

Counterfactual regret minimization (CFR) and its sampled variant, Monte Carlo CFR, are the algorithms behind a
decade of superhuman poker programs: the solution of heads-up limit hold'em [Bowling et al. 2015], Libratus
[Brown & Sandholm 2018] and Pluribus [Brown & Sandholm 2019b]. Their guarantee is one theorem: in a finite
two-player zero-sum game with perfect recall, the average strategy approaches a Nash equilibrium at rate
`O(1/√T)`. We present a proof of that theorem checked by Lean 4 with Mathlib, for vanilla CFR and for Monte Carlo
CFR with external and outcome sampling, in expectation and with high probability, together with CFR+, Linear CFR,
a coarse-correlated-equilibrium statement for any number of players, and regret-based pruning. To our knowledge it
is the first machine-checked convergence proof for Monte Carlo CFR. The statements can be audited on one page, are
tested on Kuhn poker, are executed over the rationals, and are connected by proof to an independently developed
Lean library of game theory.

## 1. Introduction

A proof assistant checks proofs; it cannot check that a definition says what its author meant. The CFR literature
makes that gap wide. The original paper states its regret decomposition and its regret-matching bound with proofs
deferred to a technical report, and states the step from regret to equilibrium as well known, without proof
[Zinkevich et al. 2007]. The Monte Carlo paper states its bounds with high probability and proves them in a
supplement [Lanctot et al. 2009]. The note introducing CFR+ contains no theorem at all [Tammelin 2014]. Our
contribution is therefore two things: the proofs, and a set of devices that make the *statements* trustworthy.

Contributions:

1. **CFR converges** (`Extensive.isNash_average`): for every finite two-player zero-sum game with perfect recall
   and rewards within `B`, the average strategy after `T` epochs is Nash up to `Σ_infosets 2B√(|A|T) / T`.
2. **Monte Carlo CFR converges**: in expectation (`Extensive.mean_exploit_le`), with probability `1 − risk` by an
   Azuma–Hoeffding argument (`Extensive.prob_lt_exploit_le`), and under outcome sampling
   (`Extensive.mean_exploit_outcome_le`).
3. **Variants**: CFR+ under any non-decreasing weights on the average (`Extensive.isNash_average_plus`), Linear
   CFR (`Extensive.isNash_average_linear`), a coarse correlated equilibrium for any finite set of players with no
   zero-sum hypothesis (`Extensive.isCoarse_empirical`), and regret-based pruning of one edge
   (`Extensive.posPart_regret_prune`).
4. **Trust in the statements**: a one-page restatement that cannot drift; concrete games; an executable instance
   proved equal to the definitions; and agreement theorems with an independent library, which found two real
   differences of definition.

## 2. The mathematics

**Regret matching.** At one decision with actions `E`, play in proportion to positive cumulative regret. The
squared positive regret is a potential that grows by at most `|E| range²` per round, because regret matching makes
the gain orthogonal to the positive regret: Blackwell's condition [Blackwell 1956] for the nonpositive orthant.
Hence `Regret.cumRegret_le`, the bound `range √(|E| T)` of [Hart & Mas-Colell 2000], whose proof that paper omits
and [Hart & Mas-Colell 2001] gives.

**Games.** A game is an inductive tree with three shapes: a leaf paying every player, a chance node, and a choice
at an information set among its menu. Perfect recall (`Game.Recalls`) is a fold from the root: at every choice,
the player to move has seen exactly the choices its information set remembers [Kuhn 1953].

**Decomposition.** `Game.decomposes` is Theorem 3 of [Zinkevich et al. 2007], proved as an equality rather than an
inequality: what a player gains by deviating to any comparator is the comparator's advantage on the counterfactual
values, information set by information set, each weighted by the comparator's own reach. Perfect recall is used in
exactly two places: here, and in `Game.capped`, which bounds an information set's reach by one.

**From regret to Nash.** In a two-player zero-sum game the two players' regrets against the average strategy sum
to the exploitability; the step that [Zinkevich et al. 2007] call well known needs the average strategy's value to
be the reach-weighted average of the epochs' values, which is again a fold over the tree.

**Sampling.** External sampling explores every action of one player and samples everyone else. It is unbiased
(`Game.sample_unbiased`, Lemma 1 of [Lanctot et al. 2009]) and, under perfect recall, bounded. The sampled regret
differs from the exact regret by a martingale whose mean square grows linearly, which gives the bound in
expectation; Mathlib's Azuma–Hoeffding inequality, applied to the per-epoch moves of the noise, gives the high-probability
bound in the form of [Farina et al. 2020]. The argument is stated once for any sampler that estimates the counterfactual values, and
outcome sampling is a second instance of it. Both samplings are one fold, `Game.walk`, that differ only at the
player's own nodes, so unbiasedness (`Game.unbiased`) and the bound on every draw (`Game.draws`) are proved once.

## 3. The formalization

**Folds, one equation per shape.** Every quantity on the tree is a structural fold, and every theorem about the
tree is a claim proved closed under each shape and combined by `Game.player_induction`, which splits a choice into
the player's own and another's. No proof does case analysis of its own.

**Probability with measure theory only at the tail.** A distribution is a point of Mathlib's
`Convexity.StdSimplex`, used as a finite-support monad; `Simplex.mean` is linear in the measured function, like an
integral. A run of MCCFR is a distribution over memories built by `bind`. Only the high-probability tail crosses
into measure theory: a lottery's finitely many draws form a standard Borel space, its law is Mathlib's `PMF` on
them (`Simplex.law`), and Mathlib's Azuma–Hoeffding applies to a run read epoch by epoch.

**A deliberately small language.** The library is written in a restricted, vertically laid-out style enforced by
its own linters: an allowlist of syntax, one tactic per line, a budget of fourteen tactics per proof. The
restriction is what kept some fifteen thousand lines uniform; the price is that code offered to Mathlib must be
rewritten.

## 4. Trusting the statements

**One page.** `Statement.lean` restates each headline with its full type, proved by the headline itself; a script
checks the types are identical. The definitions those types name sit one per file, and the atlas lists each
headline's.

**Concrete games.** Kuhn poker [Kuhn 1950] is defined as a game of the library, shown to have perfect recall, and
shown to be worth `−1/18` at an exact equilibrium (`Example.Kuhn.value_nash`, `Example.Kuhn.isNash_nash`), the
value reported by [Hoehn et al. 2005]. Uniform play is shown exploitable. On every matrix game's two-level tree,
extensive-form and normal-form Nash coincide (`Normal.Reward.isNash_extensive_iff`).

**Execution.** A Mathlib-free program runs CFR over the rationals; `Compute.casts_solve` proves its iterates,
cast to the reals, are the library's, on any game. We report its limits honestly: exact arithmetic doubles the size of the
regrets every few epochs, so the run reaches only `T = 32`, where the proved bound is not yet informative.

**An independent library.** We compile every game to an extensive-form game of GameTheory and prove that expected
utility, exact Nash, exploitability and counterfactual regret agree (`Bridge.eu_compile`,
`Bridge.isNash_compile_iff`, `Bridge.exploit_compile`, `Bridge.counterfactualRegret_compile`,
`Bridge.decomposes_compile`), then restate convergence over its objects (`Bridge.isNash_cfr`,
`Bridge.mean_exploit_mccfr`). The exercise found two differences, each with a counterexample. Our ε-Nash bounds
the players' gains summed, theirs each player's; they agree at `ε = 0` and differ by a factor of the number of
players otherwise. Our perfect recall constrains chance edges of probability zero, theirs does not; pruning those
edges changes no value, and the transferred theorems hold under their weaker hypothesis.

## 5. Where the formal statements differ from the papers

- The bound of [Lanctot et al. 2009] holds with probability `1 − p` with a `1/√p` factor; ours are an expectation
  bound, a Markov tail, and an Azuma tail whose logarithm counts the choices, because it is uniform over
  deviations.
- For outcome sampling the floor bounds the exploration's reach of a player's own histories, not the probability
  of whole terminal histories.
- CFR+ and Linear CFR update the players simultaneously; the papers alternate. Discounted CFR proper, Theorem 2 of
  [Brown & Sandholm 2019a], is not formalized.
- Pruning needs a hypothesis the paper leaves implicit: that some action at the information set has positive
  regret. Without it regret matching plays uniformly and the pruned action is taken.
- The coarse-correlated statement is finite-time and in the extensive form; the literature's
  [Hart & Mas-Colell 2003] is asymptotic and in the strategic form.

## 6. Related work

Verified no-regret learning begins with multiplicative weights in Coq [Merten et al. 2018]. In Lean, GameTheory
has regret matching, minimax, extensive-form games with Kuhn's theorem, and counterfactual-regret lemmas with
local regret matching at one information site; a separate development proves regret matching and matrix self-play
with an executable; Nash existence has been formalized through Scarf and Brouwer [Lyu & Li 2026]. Mathlib has
Sion's minimax theorem [Sion 1958]. We found no formalization of sampled CFR, and none of CFR's convergence for
every perfect-recall game; our search and its limits are recorded in [prior-work.md](prior-work.md).

## 7. Conclusion

The theorem that poker programs have relied on since 2007 is now checked by a machine, with its sampled form.
The more durable result may be the method: stating each headline on one page, testing its definitions on a solved game, running
them, and proving them equal to someone else's.
