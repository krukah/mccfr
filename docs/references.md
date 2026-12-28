# References

Each entry is cited from a docstring or a document by its key, `[Author Year]`. Every entry was checked against the
source on 2026-12-05, or on the date its `checked:` line gives; that line says what was opened and what was read there. Where only a metadata record
could be opened, the entry says so and no theorem or page is cited from it.

Conventions: a "Crossref record" is the publisher-deposited metadata at `https://api.crossref.org/works/<DOI>`: it
confirms what the DOI points to, not the text. "pdf p. N" is page N of the file opened; printed page numbers are
given only where they were seen on the page. Statements are paraphrased from the text read.

### [Zinkevich et al. 2007]
- Martin Zinkevich, Michael Johanson, Michael Bowling, Carmelo Piccione. "Regret Minimization in Games with Incomplete Information." Advances in Neural Information Processing Systems 20 (NIPS 2007), eds. J. Platt, D. Koller, Y. Singer, S. Roweis. Curran Associates. Year on the NeurIPS site: 2007.
- Stable URL: https://proceedings.neurips.cc/paper/2007/hash/08d98638c6fcd194a4b1e6992063e944-Abstract.html (PDF: https://proceedings.neurips.cc/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf). No DOI.
- Long version: Technical Report TR07-14, Dept. of Computing Science, University of Alberta, 2007. DOI 10.7939/R3Q23R282 (repository record: https://ualberta.scholaris.ca/items/9c3e6cf0-6671-453f-8a95-bf30c9db6daa ; the old ERA URL https://era.library.ualberta.ca/items/ab35cb77-3d90-47ce-9f4a-22b9b20f58b9 redirects there). 14-page PDF.
- checked: NeurIPS abstract page, NeurIPS BibTeX file, the NeurIPS PDF (8 pages), and the TR07-14 PDF downloaded from the Alberta repository.
  - **Theorem 2** (NIPS pdf p. 3, Section 2): "In a zero-sum game at time T, if both player's average overall regret is less than ε, then σ̄^T is a 2ε equilibrium." Introduced as "a well-known connection"; no proof in either version.
  - **Theorem 3** (NIPS pdf p. 4, Section 3): R_i^T ≤ Σ_{I∈𝓘_i} R^{T,+}_{i,imm}(I) — overall regret is bounded by the sum of positive immediate counterfactual regrets. NIPS text: "The proof is in the full version."
  - **Theorem 4** (NIPS pdf p. 4, Section 3): if player i selects actions by Equation 8 (regret matching) then R^T_{i,imm}(I) ≤ Δ_{u,i} √|A_i| / √T, and consequently R_i^T ≤ Δ_{u,i} |𝓘_i| √|A_i| / √T, with |A_i| = max_{h:P(h)=i} |A(h)|. NIPS text: "The proof is in the full version." (R here is already the average regret, as defined in the paper.)
  - TR07-14: same theorem numbers 2, 3, 4 on pdf pp. 3–4, with "The proof is in the appendix." Appendix A.1 "Proof of Theorem 3" (pdf pp. 9–10; Lemma 5, Corollary 6, Lemma 7), A.2 "Regret Matching" (Theorem 8: regret matching has max_a R^T(a) ≤ |u| √|A| / √T; "For a proof, see [5]" = G. Gordon, "No-regret algorithms for online convex programs", NIPS 19), A.3 "Proof of Theorem 4" (pdf p. 10; applies Theorem 8 per infoset and sums).
- note: the long version TR07-14 proves Theorems 3 and 4; Theorem 2 is stated as well known and proved in neither, and the per-infoset bound (TR Theorem 8) is cited onward. No page range is given: the proceedings record has none, and citing papers disagree (905–912, 1729–1736).
- formalized: Theorem 3 as `Game.decomposes` (an equality, for any comparator); Theorems 2–4 together as `Extensive.isNash_averageStrategy`.

### [Hart & Mas-Colell 2000]
- Sergiu Hart, Andreu Mas-Colell. "A Simple Adaptive Procedure Leading to Correlated Equilibrium." Econometrica 68(5), September 2000, pp. 1127–1150.
- DOI 10.1111/1468-0262.00153 (Crossref record matches authors, title, vol. 68, issue 5, pp. 1127-1150, 2000-09). Author PDF: https://math.huji.ac.il/~hart/papers/adapt.pdf
- checked: the author-hosted PDF, which is the journal typesetting (header "Econometrica, Vol. 68, No. 5 (September, 2000), 1127–1150"), plus the Crossref record.
  - "Regret-matching" is named in the abstract and Introduction (p. 1128) for the **conditional** procedure of Section 2, eq. (2.2), with inertia. The **Main Theorem** (Section 2): if every player plays (2.2), the empirical distributions of play converge a.s. to the set of correlated equilibria.
  - Section 3: Theorem A (a Blackwell-approachability procedure makes all conditional regrets vanish), a Proposition (all conditional regrets ≤ ε ⇒ empirical distribution is a correlated ε-equilibrium) and a Corollary (if every player uses a Theorem-A procedure, empirical distributions converge a.s. to the correlated equilibria).
  - **Unconditional regret matching** is Section 4(c) "Universal Consistency", p. 1139, eqs. (4.2a)–(4.2b): D_t^i(k) = (1/t) Σ_τ [u^i(k, s_τ^{-i}) − u^i(s_τ)], and p_{t+1}^i(k) = [D_t^i(k)]^+ / Σ_{k'} [D_t^i(k')]^+ (arbitrary if the denominator is zero). **Theorem B** (p. 1139): "The adaptive procedure (4.2) is universally consistent for player i." The paper states: "The proof of Theorem B is similar to the proof of Theorem A in Section 3 and is omitted."
- note: Theorem B states the bound for unconditional regret matching with its proof omitted; the proved version is [Hart & Mas-Colell 2001], Theorem 3.3.
- formalized: procedure (4.2) as `Regret.matching`; its finite-time bound as `Regret.cumulativeRegret_le`.

### [Hart & Mas-Colell 2001]
- Sergiu Hart, Andreu Mas-Colell. "A General Class of Adaptive Strategies." Journal of Economic Theory 98(1), 2001, pp. 26–54.
- DOI 10.1006/jeth.2000.2746 (printed on the first page of the PDF; Crossref record matches, issued 2001-05). Author PDF: https://math.huji.ac.il/~hart/papers/genadapt.pdf
- checked: the author-hosted PDF (journal typesetting).
  - Introduction (p. 27): calls the strategy of "Hart and Mas-Colell [16, Section 4(c)]" "regret-matching" and defines Hannan-consistency (all unconditional regrets nonpositive in the limit).
  - **Theorem 2.1** (p. 32): general approachability result for Λ-strategies with a potential P.
  - **Theorem 3.3** (p. 44, proof p. 45): a stationary regret-based strategy satisfying (R1) (σ^i(x) proportional to ∇P(x) for a C¹ potential P) and (R2) (σ^i(x)·x > 0 outside the nonpositive orthant) "is Hannan-consistent for any (finite) N-person game."
  - p. 45, special case 1 (l₂-potential): yields σ_t^i(k) = [D_{t−1}^i(k)]^+ / Σ_{k'} [D_{t−1}^i(k')]^+, "the Hannan-consistent strategy introduced in Hart and Mas-Colell [16, Theorem B]". Special case 2 is the l_p-potential.
  - **Corollary 4.4** (p. 51): under "better play" (R1)–(R3), the maximal regret converges to 0 a.s. **Corollary 4.5** (p. 51): in any finite two-person zero-sum game, if both players use better-play strategies, (i) each player's empirical distribution of play converges to the set of optimal actions and (ii) the average payoff converges to the value.

### [Hart & Mas-Colell 2003]
- Sergiu Hart, Andreu Mas-Colell. "Regret-based continuous-time dynamics." Games and Economic Behavior 45 (2003), pp. 375–394.
- DOI 10.1016/S0899-8256(03)00178-7. Author PDF: https://math.huji.ac.il/~hart/papers/regret.pdf
- checked: the author-hosted PDF, printed pp. 375–380 only.
  - §3.1 (pp. 377–378) defines the Hannan set H: the joint distributions z ∈ Δ(S) with u^i(z) ≥ max_k u^i(k, z^{-i}) for all i, "the Hannan (1957) condition". H is a convex polytope containing the correlated equilibria; an independent z is in H iff it is a Nash equilibrium. Footnote 7 (p. 378): allowing only constant deviations from a recommendation "yields the Hannan set".
  - **Theorem 3.1** (p. 379): for the continuous-time dynamics with a regret-based strategy, limsup D^i_k(z(t)) ≤ 0 for every k; it names [Hart & Mas-Colell 2001], Theorem 3.3, as the discrete-time analogue.
  - **Corollary 3.2** (p. 380): "If all players play regret-based strategies, then z(t) converges as t → ∞ to the Hannan set H."
- note: these results are in continuous time, for joint distributions of pure actions in the strategic form; the words "coarse correlated equilibrium" do not occur in the pages read.
- formalized: the Hannan condition for behavioural profiles as `Extensive.IsCoarse`; the finite-time, discrete-time statement for CFR as `Extensive.isCoarse_empirical`.

### [Blackwell 1956]
- David Blackwell. "An analog of the minimax theorem for vector payoffs." Pacific Journal of Mathematics 6(1), 1956, pp. 1–8.
- DOI 10.2140/pjm.1956.6.1 (Crossref record matches). Stable URL: https://msp.org/pjm/1956/6-1/p01.xhtml ; PDF https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-s.pdf
- checked: MSP landing page metadata (vol. 6, issue 1, pp. 1–8) and the MSP PDF (scan with OCR).
  - Approachability is defined in Section 1 (printed p. 2).
  - **Theorem 1** (printed p. 3, Section 2): for a closed set S, if for every x ∉ S there is a p(x) ∈ P such that the hyperplane through y (the closest point of S to x) perpendicular to the segment xy separates x from R(p), then S is approachable with the strategy f_n = p(x̄_n) when x̄_n ∉ S (arbitrary otherwise). This is the sufficient condition usually called Blackwell's approachability theorem.
  - **Theorem 3** (Section 3 "The case of convex S", pdf p. 7): a closed convex set S is approachable iff it intersects every set T(q); otherwise it is excludable. **Corollary 2**: a closed convex S is approachable iff for every vector u, v(u) ≥ min_{s∈S} (u, s).
  - Theorem 2 is a law-of-large-numbers-type lemma; Theorem 4 treats N = 1.
- formalized: the potential step of `Regret.cumulativeRegret_le` is Theorem 1's condition for the nonpositive orthant.

### [Cesa-Bianchi & Lugosi 2006]
- Nicolò Cesa-Bianchi, Gábor Lugosi. "Prediction, Learning, and Games." Cambridge University Press, 2006. xii + 394 pp.
- ISBN 978-0-521-84108-5 (hardback), 978-0-511-54692-1 (online). DOI 10.1017/CBO9780511546921 (Crossref record: monograph, CUP, 2006-03-13).
- checked: Cambridge Core book page (chapter list with page ranges) and the publisher's table-of-contents PDF https://assets.cambridge.org/97805218/41085/toc/9780521841085_toc.pdf. Section titles and start pages read there:
  - Ch. 2 "Prediction with Expert Advice" pp. 7–39: 2.1 "Weighted Average Prediction" (p. 9), 2.2 "An Optimal Bound" (15), 2.10 "Minimax Regret" (30), 2.11 "Discounted Regret" (32).
  - Ch. 4 "Randomized Prediction" pp. 67–98: 4.2 "Weighted Average Forecasters" (71), 4.4 "Internal Regret" (79).
  - Ch. 6: 6.6 "Hannan Consistency and Partial Monitoring" (153).
  - Ch. 7 "Prediction and Playing Games" pp. 180–232: 7.1 "Games and Equilibria" (180), 7.2 "Minimax Theorems" (185), 7.3 "Repeated Two-Player Zero-Sum Games" (187), 7.4 "Correlated Equilibrium and Internal Regret" (190), 7.7 "Blackwell's Approachability Theorem" (197), 7.8 "Potential-based Approachability" (202), 7.9 "Convergence to Nash Equilibria" (205).
- not opened: the book text itself was not opened. I therefore cannot confirm that the polynomial potential, the "Blackwell condition", or regret matching are treated in Section 2.1 (or 4.2), nor any theorem/lemma numbers. Only the section titles above are confirmed.

### [Freund & Schapire 1999]
- Yoav Freund, Robert E. Schapire. "Adaptive Game Playing Using Multiplicative Weights." Games and Economic Behavior 29(1–2), October 1999, pp. 79–103.
- DOI 10.1006/game.1999.0738 (Crossref record matches, issue "1-2"). Author preprint: https://cseweb.ucsd.edu/~yfreund/papers/games_long.pdf
- checked: the author preprint (header "Games and Economic Behavior, 29:79-103, 1999", dated April 30, 1999); pages 5 and 10 read as rendered images. Page numbers below are the preprint's, not the journal's. The journal PDF was not opened.
  - **Corollary 4** (Section 3, preprint p. 5): with β = 1/(1 + √(2 ln n / T)), the learner's average per-trial loss is at most min_P (1/T) Σ_t M(P, Q_t) + Δ_{T,n}, where Δ_{T,n} = √(2 ln n / T) + (ln n)/T.
  - **Corollary 5** (preprint p. 5): under the same conditions, (1/T) Σ_t M(P_t, Q_t) ≤ v + Δ_{T,n}, v the value of the game.
  - **Section 6.1 "Using the average of the row distributions"** (preprint p. 10), an unnumbered derivation: max_Q M(P̄, Q) ≤ v + Δ_{T,n}, so the average row strategy P̄ is an approximate minmax strategy; likewise min_P M(P, Q̄) ≥ v − Δ_{T,n}, so Q̄ is an approximate maxmin strategy.
  - Section 5 is "Proof of the minmax theorem"; Section 6 is "Approximately solving a game".
- note: read in the author preprint; section and corollary numbers were not compared with the journal PDF.
- formalized: the argument of Section 6.1, with regret matching in place of multiplicative weights, as `Normal.Reward.isNash_selfPlay`.

### [Hannan 1957]
- James Hannan. "Approximation to Bayes Risk in Repeated Play." In M. Dresher, A. W. Tucker, P. Wolfe (eds.), Contributions to the Theory of Games, Volume III, Annals of Mathematics Studies 39, Princeton University Press, 1957.
- DOI 10.1515/9781400882151-006 (https://doi.org/10.1515/9781400882151-006).
- checked: the Crossref record only: author James Hannan, chapter "4. APPROXIMATION TO RAYES RISK IN REPEATED PLAY" [sic, typo in the deposited title], container "Contributions to the Theory of Games (AM-39), Volume III", pages **97-140**, Princeton University Press. Editors, series number and the 1957 year were read in the reference lists of Hart & Mas-Colell 2000 and 2001, which both give "pp. 97–139 ... 1957".
- not opened: the De Gruyter landing page returned an empty response and the chapter itself was not opened.

### [von Neumann 1928]
- J. v. Neumann. "Zur Theorie der Gesellschaftsspiele." Mathematische Annalen 100(1), December 1928, pp. 295–320.
- DOI 10.1007/BF01448847.
- checked: the Crossref record only (author "J. v. Neumann", title, Mathematische Annalen, vol. 100, issue 1, pp. 295-320, 1928-12, Springer).
- not opened: the Springer landing page returned a bot challenge; the article was not opened.

### [Kuhn 1953]
- H. W. Kuhn. "Extensive Games and the Problem of Information." In H. W. Kuhn, A. W. Tucker (eds.), Contributions to the Theory of Games, Volume II, Annals of Mathematics Studies 28, Princeton University Press, 1953, pp. 193–216.
- DOI 10.1515/9781400881970-012.
- checked: the Crossref record only (H. W. Kuhn, "11. Extensive Games and the Problem of Information", "Contributions to the Theory of Games (AM-28), Volume II", pp. 193-216, Princeton University Press).
- not opened: where perfect recall is defined. The De Gruyter page refused access (HTTP 405 / empty) and no open copy of the chapter was found. The only thing read is a secondary quotation in arXiv:2104.05249 ("Kuhn's Equivalence Theorem ..."), which says Kuhn's definition of perfect recall "obviates the use of agents"; it gives no definition number or page. Do not cite a definition number or page for perfect recall from this entry.
- note: cited for the name "perfect recall" only; no definition number or page is cited from it.

### [Kuhn 1950]
- H. W. Kuhn. "A Simplified Two-Person Poker." In H. W. Kuhn, A. W. Tucker (eds.), Contributions to the Theory of Games, Volume I, Annals of Mathematics Studies 24, Princeton University Press, 1950.
- DOI 10.1515/9781400881727-010.
- checked: the Crossref record only (H. W. Kuhn, "9. A SIMPLIFIED TWO-PERSON POKER", "Contributions to the Theory of Games (AM-24), Volume I", pages **97-104**). Citing papers that were opened give "pages 97–103, Princeton University Press, 1950" (Tammelin et al. IJCAI 2015) and "Contributions to the Theory of Games 1:97–103" (Hoehn et al. 2005).
- not opened: the chapter itself (De Gruyter refused access). The value and equilibria below are therefore taken from Hoehn et al., not from Kuhn.
- note: cited as the origin of Kuhn poker only; the value and equilibria are taken from [Hoehn et al. 2005].

### [Hoehn et al. 2005]  (source for the Kuhn poker value and equilibria)
- Bret Hoehn, Finnegan Southey, Robert C. Holte, Valeriy Bulitko. "Effective Short-Term Opponent Exploitation in Simplified Poker." Proceedings of AAAI-05, pp. 783–788, 2005.
- Stable URL: https://cdn.aaai.org/AAAI/2005/AAAI05-123.pdf (no DOI found).
- checked: the AAAI PDF (page footers "AAAI-05 / 783" … "AAAI-05 / 788"). Section "Kuhn Poker", p. 784, right column, read as text and as a rendered page image:
  - Quote: "Kuhn determined that the set of equilibrium strategies for P1 has the form (α, β, γ) = (γ/3, (1 + γ)/3, γ) for 0 ≤ γ ≤ 1. Thus, there is a continuum of Nash strategies for P1 governed by a single parameter. There is only one Nash strategy for P2, η = 1/3 and ξ = 1/3; all other P2 strategies can be exploited by P1. If either player plays an equilibrium strategy (and neither play dominated strategies), then P1 expects to lose at a rate of −1/18 per hand."
  - Parameter meanings are given only in Figure 1 (game tree, p. 784), read from a rendered image: α = P1 bets holding J; γ = P1 bets holding K; β = P1 bets (calls) holding Q after pass–bet; η = P2 bets (calls) holding Q facing a bet; ξ = P2 bets holding J after P1 passes. Dominated strategies are removed from the tree.
  - Also p. 785: "the Nash strategies for P1 in Kuhn poker guarantee a value of −1/18".

### [Southey et al. 2005]  (origin of Leduc hold'em)
- Finnegan Southey, Michael Bowling, Bryce Larson, Carmelo Piccione, Neil Burch, Darse Billings, Chris Rayner. "Bayes' Bluff: Opponent Modelling in Poker." Proceedings of the Twenty-First Conference on Uncertainty in Artificial Intelligence (UAI 2005), pp. 550–558.
- arXiv:1207.1411.
- checked: the arXiv abstract page (title, authors, "UAI2005 ... pages 550-558") and the arXiv PDF (9 pages), read as text; the PDF re-read on 2026-12-08. Section 2, "Poker", pdf p. 2, right column, paragraph "Leduc Hold 'Em": a deck of two suits with three cards in each; two rounds; one private card to each player in the first, one board card revealed in the second; "a two-bet maximum, with raise amounts of 2 and 4 in the first and second round, respectively"; both players start with 1 in the pot. Section 2, pdf p. 2, left column: each decision is to fold, call or raise; a raise matches the other player's total and adds the fixed amount; a call that is not the round's first action closes it; folding with equal money in the pot is left out as dominated; Figure 1 draws one round under a two-bet maximum.
- variant: `Example.Leduc.game` is this game, with at most two bets a round, a bet then one raise. The earlier port capped a round at one raise, after robopoker; that variant is gone.
- not found: who acts first in each round, and how a showdown is decided beyond "the strongest poker hand". Both are taken from [Waugh et al. 2015] and the OpenSpiel source below: player 0 opens both rounds, a hole card that pairs the board wins, else the higher rank, and equal ranks split.
- note: no value of the game is cited from it.

### [Waugh et al. 2015]  (Leduc hold'em's rules and value)
- Kevin Waugh, Dustin Morrill, J. Andrew Bagnell, Michael Bowling. "Solving Games with Functional Regret Estimation." AAAI 2015. arXiv:1411.7974.
- checked: the arXiv abstract page and the arXiv PDF, read as text, on 2026-12-08. The paragraph on Leduc Hold'em in the experiments: the first player checks or bets; facing a bet a player raises, calls or folds; "a maximum of two wagers per round"; a player whose card pairs the public card has the best hand, else the higher rank wins, and a tie splits the pot; wagers are two chips in the first round and four in the second. The same paragraph counts 672 sequences and says that at equilibrium the first player loses about 0.08 chips a hand (80 mb/h).
- note: the 672 sequences are the 288 suit-free infosets' actions, 96 × 3 + 192 × 2, which the independent model in the cross-check reproduces. The value is stated to two places only, so `Compute.Leduc` keeps `worth := none`.

### [OpenSpiel leduc_poker]  (a reference implementation)
- `open_spiel/games/leduc_poker/leduc_poker.h` and `leduc_poker.cc`, https://github.com/google-deepmind/open_spiel (master), read on 2026-12-08.
- checked: the header comment quotes the rules of [Southey et al. 2005]; constants `kNumSuits = 2`, `kFirstRaiseAmount = 2`, `kSecondRaiseAmount = 4`, `kMaxRaises = 2`, and an ante of 1. In `LegalActions`, a fold is offered only when the player is behind, a call (or check) always, and a raise while fewer than two raises are in; the starting player opens each round; a hand that pairs the public card outranks every unpaired hand, otherwise the card's value decides, and winners split the pot.
- note: its information states distinguish the six cards, so its game has 936: 6 × 6 first-round states and 5 × 6 × 30 second-round ones (five ways the first round continues, six betting spots, thirty hole and board pairs). Merging suits gives the 288 infosets of `Example.Leduc.Spot`.

### [Ganzfried & Sandholm 2015]  (an infoset count)
- Sam Ganzfried, Tuomas Sandholm. "Endgame Solving in Large Imperfect-Information Games." AAMAS 2015. PDF: https://aamas.csc.liv.ac.uk/Proceedings/aamas2015/aamas/p37.pdf
- checked: that PDF, read as text, on 2026-12-08: the introduction calls limit Leduc Hold'em a game with "936 information sets in its game tree".
- note: that count distinguishes suits, as OpenSpiel's does; see [OpenSpiel leduc_poker].

### [Lanctot et al. 2009]
- Marc Lanctot, Kevin Waugh, Martin Zinkevich, Michael Bowling. "Monte Carlo Sampling for Regret Minimization in Extensive Games." Advances in Neural Information Processing Systems 22 (NIPS 2009), eds. Y. Bengio, D. Schuurmans, J. Lafferty, C. Williams, A. Culotta. Curran Associates, 2009.
- Stable URL: https://proceedings.neurips.cc/paper/2009/hash/00411460f7c92d2124a67ea0f4cb5f85-Abstract.html (PDF: .../file/00411460f7c92d2124a67ea0f4cb5f85-Paper.pdf). No DOI. Companion report: TR09-15, University of Alberta, DOI 10.7939/R3319S48Q (repository record seen; report PDF not opened).
- checked: NeurIPS abstract page, BibTeX, and the 9-page NeurIPS PDF.
  - **Theorem 1** (pdf p. 3): in a zero-sum game, if R_i^T ≤ ε for i ∈ {1,2} then σ̄^T is a 2ε equilibrium.
  - **Theorem 2 "[1, Theorem 3]"** (pdf p. 4): R_i^T ≤ Σ_{I∈𝓘_i} R^{T,+}_{i,imm}(I), cited to Zinkevich et al.
  - **Lemma 1** (pdf p. 5, Section 3): E_{j∼q_j}[ṽ_i(σ, I | j)] = v_i(σ, I) — the sampled counterfactual value is unbiased. Proof given in the paper.
  - Section 4 (pdf p. 6) defines M_i = Σ_{a⃗_i} √|𝓘_i(a⃗_i)|, with √|𝓘_i| ≤ M_i ≤ |𝓘_i|.
  - **Theorem 3** (pdf p. 6): vanilla CFR, R_i^T ≤ Δ_{u,i} M_i √|A_i| / √T.
  - **Theorem 4** (pdf p. 6): "For any p ∈ (0, 1], when using external-sampling MCCFR, with probability at least 1 − p, average overall regret is bounded by R_i^T ≤ (1 + √2/√p) Δ_{u,i} M_i √|A_i| / √T."
  - **Theorem 5** (pdf p. 6): "For any p ∈ (0, 1], when using outcome-sampling MCCFR where ∀z ∈ Z either π^σ_{−i}(z) = 0 or q(z) ≥ δ > 0 at every timestep, with probability 1 − p, average overall regret is bounded by R_i^T ≤ (1 + √2/√p)(1/δ) Δ_{u,i} M_i √|A_i| / √T."
  - "The proofs for the theorems in this section can be found in the paper's supplemental material and as an appendix of the associated technical report [10]" (TR09-15).
- note: Theorems 4 and 5 hold with probability at least `1 − p`; ours are stated in expectation, with separate tail theorems. The proceedings record has no page range.
- formalized: Lemma 1 as `Game.unbiased` for any sampled walk, read as `Game.externalSampling_unbiased` (external sampling) and `Game.outcomeSampling_unbiased` (outcome sampling); Theorem 4 in expectation as `Extensive.mean_exploit_le`, with the polynomial tail `Extensive.prob_le_exploit_le`; Theorem 5 in expectation as `Extensive.mean_exploit_outcomeSampling_le`. Lemma 1's correction, for another player's edges drawn by any proposal, as `Game.importanceSampling_unbiased`, and its convergence as `Extensive.mean_exploit_importanceSampling_le`; the paper states neither for such a proposal.

### [Lanctot 2013]
- Marc Lanctot. "Monte Carlo Sampling and Regret Minimization for Equilibrium Computation and Decision-Making in Large Extensive Form Games." PhD thesis, Department of Computing Science, University of Alberta, Spring 2013 (repository issue date 2013-06).
- DOI 10.7939/R3K085 (University of Alberta repository, handle 123456789/58404, item https://ualberta.scholaris.ca/items/e98e4f6e-ddd9-4adc-be3f-0ec419ad36c0). Author copy: https://mlanctot.info/files/papers/PhD_Thesis_MarcLanctot.pdf
- checked: the author-hosted PDF (title page "Spring 2013, Edmonton, Alberta") and the repository's metadata record (title, author, DOI, date). The repository's own PDF was not downloaded.
  - Chapter 4 "Monte Carlo Counterfactual Regret Minimization"; Section 4.5 "Regret Bounds and Convergence Rates" (printed pp. 51–60).
  - Theorem 1 (Section 2.2, "Theorem 4 of [124]"): vanilla CFR, R̄_i^T ≤ Δ_{u,i} |𝓘_i| √|A_i| / √T.
  - Lemma 1 (Section 4.1): E[ṽ_i(σ, I | j)] = v_i(σ, I).
  - Theorem 2 and Corollary 1 (Section 4.5): regret-matching bounds.
  - **Theorem 3** (the "general MCCFR theorem", printed p. 54): for any p ∈ (0,1], for any MCCFR algorithm such that for all Q ∈ 𝒬 and B ∈ 𝓑_i, Σ_{I∈B} (Σ_{z∈Q∩Z_I} π^σ(z[I],z) π^σ_{−i}(z[I]) / q(z))² ≤ 1/δ² with δ ≤ 1, with probability at least 1 − p, R̄_i^T ≤ (M_i + √(2|𝓘_i||𝓑_i|)/√p)(1/δ) Δ_{u,i} √|A_i| / √T.
  - **Theorem 4** (Section 4.5.1 "Outcome Sampling Bound", printed p. 58): with probability 1 − p, R̄_i^T ≤ (√(2|𝓘_i||𝓑_i|)/√p + M_i)(1/δ) Δ_{u,i} √|A_i| / √T.
  - **Theorem 5** (external sampling, printed p. 58, eq. (4.35)): with probability at least 1 − p, R̄_i^T ≤ (√(2|𝓘_i||𝓑_i|)/√p + M_i) Δ_{u,i} √|A_i| / √T.

### [Gibson et al. 2012]
- Richard Gibson, Marc Lanctot, Neil Burch, Duane Szafron, Michael Bowling. "Generalized Sampling and Variance in Counterfactual Regret Minimization." Proceedings of the Twenty-Sixth AAAI Conference on Artificial Intelligence (AAAI-12), 2012, pp. 1355–1361.
- DOI 10.1609/aaai.v26i1.8241 (Crossref record: authors and title match, Proceedings of the AAAI Conference on Artificial Intelligence 26(1), pp. 1355-1361; the Crossref issued date is 2021-09-20, the date the DOI was back-filled). PDF: https://cdn.aaai.org/ojs/8241/8241-13-11769-1-2-20201228.pdf . Long version: University of Alberta TR12-02, DOI 10.7939/R3M61BP9B (repository record seen; report not opened).
- checked: the AAAI PDF (page footers 1355–1361). The AAAI OJS landing page returned a bot challenge.
  - **Theorem 1** "(Lanctot et al. (2009a), Theorem 5)" (p. 1357): restates the outcome-sampling bound in terms of a bound Δ̃_i on the difference of two sampled counterfactual values.
  - **Lemma 1** (p. 1357): for p ∈ (0,1], if estimates satisfy v̂_i(σ_{(I→a)}, I) − v̂_i(σ_{(I→b)}, I) ≤ Δ̂_i and strategies follow regret matching on the estimated counterfactual regrets, then with probability at least 1 − p, R_i^T / T ≤ |𝓘_i| √|A_i| ( Δ̂_i/√T + √(Var/(pT) + Cov/p + E²/p) ), where Var = max over t, I, a of Var[r_i^t(I,a) − r̂_i^t(I,a)], with Cov and E "similarly defined".
  - **Theorem 2** (p. 1357, eq. (3)): if additionally v̂_i is an unbiased estimator of v_i, then with probability at least 1 − p, R_i^T / T ≤ (Δ̂_i + √Var/√p) |𝓘_i| √|A_i| / √T.
  - **Proposition 1** (p. 1358): if q_i(I) > 0 for all I ∈ 𝓘_i, the probing estimator v̂_i(σ, I) is a bounded, unbiased estimate of v_i(σ, I).

### [Farina et al. 2020]
- Gabriele Farina, Christian Kroer, Tuomas Sandholm. "Stochastic Regret Minimization in Extensive-Form Games." Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, pp. 3018–3028, 2020.
- https://proceedings.mlr.press/v119/farina20a.html ; arXiv:2002.08493.
- checked: PMLR page metadata (authors, title, first page 3018, last page 3028, PMLR, ICML) and arXiv abstract page; theorem text read in the arXiv PDF, version v1 (19 Feb 2020). The PMLR PDF itself was not opened, so numbering in the proceedings version is assumed, not confirmed, to match.
  - **Proposition 1** (Section 3, arXiv pdf p. 4; proof in Appendix A.1, pdf p. 11): let M, M̃ > 0 be such that |(ℓ^t)ᵀ(z − z')| ≤ M and |(ℓ̃^t)ᵀ(z − z')| ≤ M̃ for all t and all feasible z, z' ∈ Z. Then for all p ∈ (0,1) and all u ∈ Z, P[ R^T(u) ≤ R̃^T(u) + (M + M̃) √(2T log(1/p)) ] ≥ 1 − p. (R̃ is the regret of the minimizer run on the unbiased estimates ℓ̃^t.)
  - The proof applies **Theorem 1 (Azuma–Hoeffding inequality)** (Appendix A.1, pdf p. 11) to the martingale difference sequence d_t = (ℓ^t)ᵀ(z^t − u) − (ℓ̃^t)ᵀ(z^t − u), bounded by M + M̃.
  - **Proposition 2** (Section 3, arXiv pdf p. 5): with probability at least 1 − 2p, the saddle-point gap satisfies ξ(x̄, ȳ) ≤ (R̃_1^T(x̂) + R̃_2^T(ŷ))/T + (2Δ + M̃_1 + M̃_2) √((2/T) log(1/p)). With the external-sampling estimator this becomes eq. (6): … + 4Δ √((2/T) log(1/p)).
  - Appendix Lemma 1 (pdf p. 11) and Lemma 2 (pdf p. 12) concern the estimators.
- formalized: Propositions 1 and 2 as `Extensive.prob_lt_exploit_le`, uniformly over comparators, with Hoeffding's lemma as Mathlib's, through `Simplex.mean_exp_le`, and Mathlib's sub-Gaussian Chernoff bound.

### [Tammelin 2014]
- Oskari Tammelin. "Solving Large Imperfect Information Games Using CFR+." arXiv:1407.5042 [cs.GT], submitted 18 July 2014.
- https://arxiv.org/abs/1407.5042
- checked: arXiv abstract page and the PDF (6 pages).

### [Tammelin et al. 2015]
- Oskari Tammelin, Neil Burch, Michael Johanson, Michael Bowling. "Solving Heads-Up Limit Texas Hold'em." Proceedings of the Twenty-Fourth International Joint Conference on Artificial Intelligence (IJCAI 2015), 2015.
- https://www.ijcai.org/Abstract/15/097 (resolves to https://ijcai.org/proceedings/2015/97); PDF https://www.ijcai.org/Proceedings/15/Papers/097.pdf. No DOI on the page.
- checked: IJCAI landing page metadata and the PDF.
  - **Theorem 1** (p. 647): for actions A and any sequence of T value functions v^t with |v^t(a) − v^t(b)| ≤ L, an agent following regret-matching+ has regret at most L √(|A| T).
  - **Theorem 2** (p. 647): against alternative sequences of strategies that change up to k − 1 times, regret-matching+ has regret bound k L √(|A| T).
  - **Theorem 3** (p. 647): for CFR+ run T iterations with max |v_p(l) − v_p(l')| ≤ L, the linearly weighted average profile σ̄_p^T = 2/(T² + T) Σ_t t σ_p^t is a 2(|𝓘_1| + |𝓘_2|) L √k / √T-Nash equilibrium, k = max_I |A(I)|.
  - Appendix: **Lemma 1** (p. 650; Q^t(a) upper-bounds R^t(a) and Q^t − Q^{t−1} ≥ ΔR^t), **Lemma 2** (p. 650; Q^T(a) ≤ L √(|A| T)), **Lemma 3** (p. 651; B-plausible sequences: Σ t x_t ≤ T B), **Lemma 4** (p. 651; linearly weighted regret of regret-matching+ ≤ T L √(|A| T)).

### [Brown & Sandholm 2019a]  (DCFR)
- Noam Brown, Tuomas Sandholm. "Solving Imperfect-Information Games via Discounted Regret Minimization." Proceedings of the AAAI Conference on Artificial Intelligence 33(01), 2019, pp. 1829–1836.
- DOI 10.1609/aaai.v33i01.33011829 (Crossref record matches, issued 2019-07-17). arXiv:1809.04040.
- checked: Crossref record and arXiv abstract page; theorem text read in the arXiv PDF (page numbers are the arXiv PDF's). The AAAI landing page returned a bot challenge and the AAAI PDF was not opened.
  - **Theorem 1** (pdf p. 3): if T iterations of RM+ are played in a two-player zero-sum game, the weighted average strategy profile with weights w_t > 0, non-decreasing in t, is a ( w_T Δ |𝓘| √|A| √T / Σ_t w_t )-Nash equilibrium. "The proof is in the appendix."
  - **Linear CFR** (pdf p. 4) has no numbered theorem: the text says that "from (6), the theoretical bound on the convergence of regret is only greater than vanilla CFR by a factor of 2/√3", and that LCFR = DCFR_{1,1,1}.
  - **Theorem 2** (pdf p. 4): T iterations of DCFR (default α = 3/2, β = 0, γ = 2) in a two-player zero-sum game give a weighted average profile that is a 6 Δ |𝓘| (√|A| + 1/√T) / √T-Nash equilibrium.
  - Appendix: **Lemma 1** (pdf p. 10; for a "BC-plausible" sequence and non-decreasing weights w_t ≥ 0, Σ_t w_t x_t ≤ w_T (B − C)), **Lemma 2** (regret-like value Q^t upper-bounds R^t), **Lemma 3** (Q^T(a) ≤ Δ √(|A| T)), **Lemma 4** (DCFR: weighted regret ≤ Δ |𝓘_i| √|A| √T, weighted average regret ≤ 2 Δ |𝓘_i| √|A| / √T), **Theorem 3** (pdf p. 11; DCFR_{3/2, 1/2, 2} is a 9 Δ |𝓘| √|A| / √T-Nash equilibrium), **Lemma 5** (regret ≥ −Δ √T when multiplied by √t/(√t + 1) each iteration).

### [Brown & Sandholm 2015]  (RBP)
- Noam Brown, Tuomas Sandholm. "Regret-Based Pruning in Extensive-Form Games." Advances in Neural Information Processing Systems 28 (NIPS 2015), eds. C. Cortes, N. Lawrence, D. Lee, M. Sugiyama, R. Garnett. Curran Associates, 2015.
- https://proceedings.neurips.cc/paper/2015/hash/c54e7837e0cd0ced286cb5995327d1ab-Abstract.html . No DOI.
- checked: NeurIPS abstract page, BibTeX, and the PDF.
  - **Theorem 1** (pdf p. 5; the only numbered theorem): in a two-player zero-sum game, let a ∈ A(I) have R^{T_0}(I, a) ≤ 0, and let m = ⌊ |R(I,a)| / (U(I,a) − L(I)) ⌋. If σ(I, a) = 0 whenever R(I, a) ≤ 0, then regardless of what is played in D(I, a) during iterations T_0 … T_0 + m, the positive regrets R_+^T(I', a') of every infoset I' ∉ D(I, a) are identical for T ≤ T_0 + m. I.e. the subtree below a negative-regret action can be skipped for m iterations without changing regrets elsewhere.

### [Brown & Sandholm 2017]  (BRP)
- Noam Brown, Tuomas Sandholm. "Reduced Space and Faster Convergence in Imperfect-Information Games via Pruning." Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70, pp. 596–604, 2017.
- https://proceedings.mlr.press/v70/brown17a.html (PDF http://proceedings.mlr.press/v70/brown17a/brown17a.pdf).
- checked: PMLR page metadata and the PMLR PDF.
  - **Theorem 1** (pdf p. 5): after T iterations of CFR with RM in a two-player zero-sum game, if T·ψ^{σ̄^T_{−i},T}(I, a) ≤ Σ_t v^{σ^t}(I) (the pruning condition (5), using a counterfactual best-response value), then for the next T' = ⌊ (Σ_t v^{σ^t}(I) − T ψ(I,a)) / (U(I,a) − L(I)) ⌋ iterations action a can be given probability zero (σ(I) renormalized) while CFR's guarantees are kept.
  - **Theorem 2** (pdf p. 5): if CBV(I, a) < CBV(I) for every opponent Nash equilibrium strategy, then there exist T_{I,a} and δ_{I,a} > 0 after which the pruning condition holds with a margin growing linearly, so the action is pruned permanently.
  - **Corollary 1** (pdf p. 6): with a threshold C/√T on the average strategy, after finitely many iterations CFR with BRP needs only O(|𝓘_S| |A|) space.
  - **Theorem 3** (pdf p. 6): if both players use CFR with BRP, T iterations require only O(|S| T + |H| ln T) nodes to be traversed.

### [Brown & Sandholm 2017b]  (safe and nested subgame solving)
- Noam Brown, Tuomas Sandholm. "Safe and Nested Subgame Solving for Imperfect-Information Games." arXiv:1705.02955v3, 16 November 2017; the paper's first page says it appeared at NIPS 2017.
- https://arxiv.org/abs/1705.02955 (PDF https://arxiv.org/pdf/1705.02955).
- checked: the arXiv PDF, Sections 4.1 and 7 only (read 2026-12-27).
  - Section 4.1 "Unsafe Subgame Solving" (pdf pp. 4–5): the augmented subgame is an initial chance node and S; the chance node reaches h ∈ S_top with probability π^σ(h) / Σ_{h'∈S_top} π^σ(h'). It "lacks theoretical solution quality guarantees"; in Coin Toss its P2 strategy is severely exploitable.
  - Section 7 "Nested Subgame Solving" (pdf pp. 9–10): rounding an off-tree action to one in the abstraction is action translation; the "expensive" method starts the subgame at h, before the off-tree action a, and adds a to the abstraction.
- note: the theorems about safe solving (gadget games, margins) were not read and are not cited.
- formalized: Section 4.1's subgame as `Subgame.dealt`, with the value split `Subgame.value_resolve` and `Subgame.isNash_dealt`, neither of which the paper states; Section 7's tree with an action added as `Nesting`.

### [Brown et al. 2018]  (depth-limited solving)
- Noam Brown, Tuomas Sandholm, Brandon Amos. "Depth-Limited Solving for Imperfect-Information Games." arXiv:1805.08195v1, 21 May 2018.
- https://arxiv.org/abs/1805.08195 (PDF https://arxiv.org/pdf/1805.08195).
- checked: the arXiv PDF, pp. 1–6 (read 2026-12-27); the appendices, which hold the proofs, were not.
  - Section 1 (pdf p. 2): at the depth limit the opponent gets one final choice among strategies for the rest of the game, the same choice at all states it cannot tell apart.
  - Section 4 "Multi-Valued States" (pdf pp. 3–5): P1 playing σ₁* in S is optimal when P2 may choose any strategy past the leaves.
  - **Proposition 1** (pdf p. 4), two-player zero-sum: if P1 has played a Nash σ₁* before a depth-limited subgame S, the P1 Nash strategy in S can be computed from v₂^{⟨σ₁*, BR(σ₁*)⟩}(I) at every root P2 infoset I and v₁^{⟨σ₁*, σ₂⟩}(h) for every pure P2 strategy σ₂ at every leaf h of S.
- note: ours lets every player pick, not the opponent alone. `Horizon.isNash_limited` is the direction of Section 4's argument that a finite set of continuations keeps: an equilibrium that is one of them solves the depth-limited game. Proposition 1, which needs every pure strategy of the opponent, is not formalized.
- formalized: the game of multi-valued states as `Trunk.limited`; `Horizon.value_limited_of_pure`; `Horizon.isNash_limited`; its convergence as `Horizon.mean_exploit_limited_le`.

### [Lisý & Bowling 2017]  (local best response)
- Viliam Lisý, Michael Bowling. "Eqilibrium Approximation Quality of Current No-Limit Poker Bots." arXiv:1612.07547v2, 8 January 2017 (the title is spelt so on the page).
- https://arxiv.org/abs/1612.07547 (PDF https://arxiv.org/pdf/1612.07547).
- checked: the arXiv PDF, sections "Local Best Response" (pdf pp. 2–3) and "Computing Lower Bound on Exploitability" (pdf p. 3) (read 2026-12-27).
  - "Local Best Response": the opponent's range follows its strategy by Bayes' rule; at each decision LBR takes the action of greatest expected utility against that range, assuming the game is checked or called from then on.
  - "Computing Lower Bound on Exploitability": LBR plays a legal poker strategy, so it can win no more in expectation than the worst case opponent. No numbered theorem states it.
- note: ours answers once at each of a set of infosets none of which lies below another, and prices what follows with any finite set of continuations.
- formalized: `Extensive.localResponse` and `Extensive.sum_localResponse_le_exploit`.

### [Sion 1958]
- Maurice Sion. "On general minimax theorems." Pacific Journal of Mathematics 8(1), March 1958, pp. 171–176.
- DOI 10.2140/pjm.1958.8.171 (Crossref record matches). https://msp.org/pjm/1958/8-1/p14.xhtml ; PDF https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-s.pdf
- checked: MSP landing page metadata and the MSP PDF (scan with OCR; "Received June 26, 1957").
  - **Theorem 3.4** (printed p. 174): for M, N convex compact spaces and f on M × N quasi-concave-convex and u.s.c.–l.s.c., sup inf f = inf sup f. **Corollary 3.3** relaxes this to one of the two spaces being compact.

### [Bowling et al. 2015]
- Michael Bowling, Neil Burch, Michael Johanson, Oskari Tammelin. "Heads-up limit hold'em poker is solved." Science 347(6218), 9 January 2015, pp. 145–149.
- DOI 10.1126/science.1259433.
- checked: the Crossref record only. science.org returned HTTP 403.

### [Brown & Sandholm 2018]  (Libratus)
- Noam Brown, Tuomas Sandholm. "Superhuman AI for heads-up no-limit poker: Libratus beats top professionals." Science 359(6374), 26 January 2018, pp. 418–424.
- DOI 10.1126/science.aao1733.
- checked: the Crossref record only (science.org not accessible).

### [Brown & Sandholm 2019b]  (Pluribus)
- Noam Brown, Tuomas Sandholm. "Superhuman AI for multiplayer poker." Science 365(6456), 30 August 2019, pp. 885–890.
- DOI 10.1126/science.aay2400.
- checked: the Crossref record only (science.org not accessible).

### [Merten et al. 2018]
- Samuel Merten, Alexander Bagnall, Gordon Stewart. "Verified Learning Without Regret: From Algorithmic Game Theory to Distributed Systems with Mechanized Complexity Guarantees." In Programming Languages and Systems (ESOP 2018), Lecture Notes in Computer Science, Springer, 2018, pp. 561–588.
- DOI 10.1007/978-3-319-89884-1_20 (open access, CC BY 4.0 per the Crossref licence field).
- checked: the Crossref record (authors, short title "Verified Learning Without Regret", container "Lecture Notes in Computer Science / Programming Languages and Systems", pp. 561-588, 2018) and the full-text PDF at https://par.nsf.gov/servlets/purl/10085056 (28 pages), whose first page carries the full title with the subtitle and the three authors (Ohio University).
- not opened: the LNCS volume number (a search summary says 10801; it was not seen on any page opened) and the Springer landing page (bot challenge).

### [Lyu & Li 2026]  (arXiv:2607.05987)
- Yuwei Lyu, Kai Li. "Formalizing Scarf, Brouwer, and Nash in Lean." arXiv:2607.05987, submitted 7 July 2026.
- https://arxiv.org/abs/2607.05987
- checked: the arXiv abstract page. Abstract: a Lean 4 formalization of a combinatorial route from Scarf's theorem to Brouwer's fixed point theorem and to the existence of mixed Nash equilibria in finite games (following Ivanov's formulation of Scarf's theorem), plus "BrouwerBench", an 80-item benchmark.

### [Li et al. 2026]  (arXiv:2610.14790)
- Zhongnian Li, Shi Xu, Mengting Xu, Peng Ying, Xinzheng Xu. "Counterfactual Regret for Reflective Agents with Lean-Verified Guarantees." arXiv:2610.14790; the abstract page's metadata date is 10 October 2026.
- https://arxiv.org/abs/2610.14790
- checked: the arXiv abstract page. Abstract: sufficient conditions for sublinear counterfactual regret of reflective language agents from local generation and deployment guarantees; "we formalize the conditional proof chain for all thirteen numbered theoretical results in Lean".
