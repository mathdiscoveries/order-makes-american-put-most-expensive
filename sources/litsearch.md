# Search log

> This package omits the external script described here.

Claim: Consecutive comparisons characterize universally extremal American put schedules
Pod: american-put-schedule-consecutive-exchange-prove; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Restatements

Original: fixed n,T>=2; laws are n equally weighted positive atoms with mean 1; independent multiplicative draws; discounted put with deterministic nonincreasing positive strikes; quantifiers are over all spots, all strike paths and all permutations of the schedule.

**A. Stochastic scheduling / sequential decision theory (adjacent pairwise interchange).** T independent jobs (observations) L_1,...,L_T are processed in a fixed order announced at time zero. The state is the product M_t of the observed mean-one factors, and the decision maker stops once for reward (k_t-M_t)^+, with k_t nonincreasing. Claim: a sequence is optimal for every initial state and every nonincreasing reward threshold path if and only if each adjacent pair passes a pairwise interchange test; the reversed sequence is then the worst one. The pairwise relation is not transitive, so this is not an index (Smith/Gittins) rule. Mapping: schedule = job sequence, spot = initial state, strike = stopping reward. This is an exact rewording. Broader results that could specialize: adjacent-interchange theorems for sequencing, and theorems on the optimal order of observations in optimal stopping.

**B. Majorization / stochastic orders.** For equal-weight mean-one vectors a,b sorted increasingly and each cut j, compare the multisets {a_i b_l : l<=j<i} and {b_i a_l : l<=j<i}. The test S_m >= S_m for all m is weak submajorization, equivalently sum (x-c)^+ over the first multiset is at least that over the second for every c (increasing convex order of the two uniform laws on j(n-j) atoms). Claim: this family of weak submajorizations between consecutive vectors is necessary and sufficient for order-extremality of the iterated operator f -> max(k-x, E f(xX)) over all permutations. The rewording of the test is exact (Hardy-Littlewood-Polya/Tomic-Weyl); that any existing majorization theorem covers the iterated operator is only a search lead.

### Search outcomes for the restatements

- A (scheduling / optimal stopping order). Scholar: `optimal ordering of independent observations optimal stopping adjacent pairwise interchange nontransitive`, 10 returned, none about options or running products. CORE: `optimal ordering of random variables in optimal stopping problem`, 10 returned; relevant record is arXiv:1911.05096. OpenAlex and zbMATH led to Hill 1983, Hill-Hordijk 1985 and Gilat 1987. Specialization check: in 1911.05096 (full text searched) the reward on stopping is the independent observation X_i. In the claim it is a function of the product M_t of all earlier draws, so successive rewards are dependent, and optimality is required for all spots and strike paths at once. No theorem found there specializes to the claim.
- B (majorization / convex order). CORE: `weak majorization products convex order American option permutation of returns`, 10 returned, general majorization inequalities only. arXiv: American put with majorization, 0 returned; American option with convex order, 3 returned, including arXiv:1407.6348. zbMATH: `majorization optimal stopping`, 3 returned. Specialization check: 1407.6348 needs a date-by-date order of coefficients. A swap of two different laws raises dispersion at one date and lowers it at the other, so that hypothesis does not hold for a permuted schedule. No specialization found.

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-24T08:53:49Z | oeis |  |  | optimal stopping permutation | 1 | 1 | records/20261224T085349Z-oeis-optimal-stopping-permutation.json |
| 2026-12-24T08:53:49Z | arxiv |  |  | abs:"American option" AND abs:"convex order" | 3 | 3 | records/20261224T085349Z-arxiv-abs-american-option-and-abs-convex-order.json |
| 2026-12-24T08:53:49Z | hexagon |  |  | American put ordering of return distributions price | 0 | 0 | records/20261224T085349Z-hexagon-american-put-ordering-of-return-distribu.json |
| 2026-12-24T08:53:49Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | optimal ordering of independent observations optimal stopping adjacent pairwise interchange nontransitive |  | 10 | records/20261224T085349Z-scholar-optimal-ordering-of-independent-observat.json |
| 2026-12-24T08:53:49Z | zbmath |  |  | American put option volatility order | 24 | 10 | records/20261224T085349Z-zbmath-american-put-option-volatility-order.json |
| 2026-12-24T08:53:52Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | American put time-dependent volatility order of volatilities rearrangement price comparison |  | 10 | records/20261224T085352Z-scholar-american-put-time-dependent-volatility-o.json |
| 2026-12-24T08:53:49Z | core | american-put-schedule-consecutive-exchange-prove | novelty | weak majorization products convex order American option permutation of returns | 218819290 | 10 | records/20261224T085349Z-core-weak-majorization-products-convex-order.json |
| 2026-12-24T08:53:51Z | arxiv |  |  | abs:"optimal stopping" AND abs:"optimal ordering" | 1 | 1 | records/20261224T085351Z-arxiv-abs-optimal-stopping-and-abs-optimal-ord.json |
| 2026-12-24T08:53:51Z | hexagon |  |  | optimal stopping order of random variables | 2 | 2 | records/20261224T085351Z-hexagon-optimal-stopping-order-of-random-variabl.json |
| 2026-12-24T08:53:52Z | zbmath |  |  | order of observation optimal stopping |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-24T08:53:49Z | datacite |  |  | American AND put AND (permutation OR ordering) | 27 | 10 | records/20261224T085349Z-datacite-american-and-put-and-permutation-or-orde.json |
| 2026-12-24T08:54:09Z | datacite |  |  | Hill AND stopping AND (order OR permutation) | 128 | 10 | records/20261224T085409Z-datacite-hill-and-stopping-and-order-or-permutati.json |
| 2026-12-24T08:54:52Z | arxiv |  |  | abs:"American put" AND (abs:"schedule" OR abs:"permutation" OR abs:"reordering") | 1 | 1 | records/20261224T085452Z-arxiv-abs-american-put-and-abs-schedule-or-abs.json |
| 2026-12-24T08:54:52Z | hexagon |  |  | American put schedule | 0 | 0 | records/20261224T085452Z-hexagon-american-put-schedule.json |
| 2026-12-24T08:54:53Z | se/math |  |  | American put order of volatilities | 1 | 1 | records/20261224T085453Z-se/math-american-put-order-of-volatilities.json |
| 2026-12-24T08:54:53Z | openalex |  |  | American put order of return distributions permutation of periods | 13038 | 10 | records/20261224T085453Z-openalex-american-put-order-of-return-distributio.json |
| 2026-12-24T08:54:53Z | oeis |  |  | nontransitive dice | 2 | 2 | records/20261224T085453Z-oeis-nontransitive-dice.json |
| 2026-12-24T08:54:53Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | American option value sequence of return distributions order matters higher variance first Bermudan convex order |  | 10 | records/20261224T085453Z-scholar-american-option-value-sequence-of-return.json |
| 2026-12-24T08:54:56Z | openalex |  |  | selection of order of observation in optimal stopping problems | 122579 | 10 | records/20261224T085456Z-openalex-selection-of-order-of-observation-in-opt.json |
| 2026-12-24T08:54:55Z | arxiv |  |  | abs:"American put" AND abs:"majorization" | 0 | 0 | records/20261224T085455Z-arxiv-abs-american-put-and-abs-majorization.json |
| 2026-12-24T08:54:53Z | core | american-put-schedule-consecutive-exchange-prove | novelty | optimal ordering of random variables in optimal stopping problem | 232863254 | 10 | records/20261224T085453Z-core-optimal-ordering-of-random-variables-in.json |
| 2026-12-24T08:54:57Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | timing of uncertainty resolution American option value volatility early versus late same terminal distribution |  | 10 | records/20261224T085457Z-scholar-timing-of-uncertainty-resolution-america.json |
| 2026-12-24T08:54:56Z | hexagon |  |  | American put convex order | 0 | 0 | records/20261224T085456Z-hexagon-american-put-convex-order.json |
| 2026-12-24T08:55:01Z | arxiv |  |  | abs:"American options" AND abs:"stochastic dominance" | 0 | 0 | records/20261224T085501Z-arxiv-abs-american-options-and-abs-stochastic.json |
| 2026-12-24T08:54:53Z | zbmath |  |  | optimal ordering optimal stopping independent random variables | 8 | 8 | records/20261224T085453Z-zbmath-optimal-ordering-optimal-stopping-indepe.json |
| 2026-12-24T08:55:09Z | zbmath |  |  | American option convex order comparison | 2 | 2 | records/20261224T085509Z-zbmath-american-option-convex-order-comparison.json |
| 2026-12-24T08:54:53Z | datacite |  |  | "American put" AND (schedule OR neighbour OR exchange) | 14 | 10 | records/20261224T085453Z-datacite-american-put-and-schedule-or-neighbour-o.json |
| 2026-12-24T08:54:52Z | s2 |  |  | American put option ordering of volatility periods |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-24T08:56:37Z |
| 2026-12-24T08:55:33Z | datacite |  |  | "optimal stopping" AND (majorization OR nontransitive) | 2 | 2 | records/20261224T085533Z-datacite-optimal-stopping-and-majorization-or-non.json |
| 2026-12-24T08:56:51Z | arxiv |  |  | abs:"optimal stopping" AND abs:"martingale" AND abs:"permutation" | 0 | 0 | records/20261224T085651Z-arxiv-abs-optimal-stopping-and-abs-martingale.json |
| 2026-12-24T08:56:51Z | hexagon |  |  | Bermudan option volatility monotonicity | 0 | 0 | records/20261224T085651Z-hexagon-bermudan-option-volatility-monotonicity.json |
| 2026-12-24T08:56:52Z | openalex |  |  | adjacent pairwise interchange sequencing nontransitive precedence relation optimal sequence | 0 | 0 | records/20261224T085652Z-openalex-adjacent-pairwise-interchange-sequencing.json |
| 2026-12-24T08:56:52Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | "Selection of order of observation in optimal stopping problems" American option |  | 1 | records/20261224T085651Z-scholar-selection-of-order-of-observation-in-opt.json |
| 2026-12-24T08:56:51Z | zbmath |  |  | optimal stopping majorization |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-24T08:56:54Z | scholar | american-put-schedule-consecutive-exchange-prove | novelty | American put reversed order of returns price asymmetry volatility term structure decreasing maximizes theorem |  | 10 | records/20261224T085653Z-scholar-american-put-reversed-order-of-returns-p.json |
| 2026-12-24T08:56:53Z | arxiv |  |  | abs:"Bermudan" AND abs:"volatility" AND abs:"monotonicity" | 0 | 0 | records/20261224T085653Z-arxiv-abs-bermudan-and-abs-volatility-and-abs.json |
| 2026-12-24T08:56:52Z | core | american-put-schedule-consecutive-exchange-prove | novelty | American put option time-dependent volatility order of periods comparison theorem | 219436269 | 10 | records/20261224T085652Z-core-american-put-option-time-dependent-volat.json |
| 2026-12-24T08:56:59Z | arxiv |  |  | abs:"nontransitive" AND abs:"scheduling" | 0 | 0 | records/20261224T085659Z-arxiv-abs-nontransitive-and-abs-scheduling.json |
| 2026-12-24T08:56:54Z | zbmath |  |  | comparison American options stochastic order discrete time | 7 | 7 | records/20261224T085654Z-zbmath-comparison-american-options-stochastic-o.json |
| 2026-12-24T08:56:51Z | datacite |  |  | Hordijk AND stopping | 0 | 0 | records/20261224T085651Z-datacite-hordijk-and-stopping.json |
| 2026-12-24T08:56:51Z | s2 |  |  | optimal ordering of random variables optimal stopping American option |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-24T08:58:38Z |
| 2026-12-24T08:58:29Z | zbmath |  |  | majorization optimal stopping | 3 | 3 | records/20261224T085829Z-zbmath-majorization-optimal-stopping.json |
| 2026-12-24T08:58:29Z | s2 |  |  | American put volatility ordering |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-24T09:00:36Z |

## Web searches

Times are to the nearest few minutes. Some long queries are shortened.

| time_utc | query | returned | outcome |
|---|---|---|---|
| 2026-12-24T08:43Z (approx.) | American put option price dependence on order of volatilities, decreasing volatility schedule maximizes price, permutation of return distributions | 10 | 10 results, no matching claim |
| 2026-12-24T08:43Z (approx.) | optimal stopping "order selection" independent random variables product martingale swap adjacent distributions which order is best theorem Hill Hordijk Gilat | 10 | 10 results, no matching claim |
| 2026-12-24T08:53Z (approx.) | arXiv optimal ordering of independent random variables optimal stopping multiplicative martingale American put order time-inhomogeneous returns (domain:arxiv.org) | 10 | 10 results, no matching claim |
| 2026-12-24T08:53Z (approx.) | American put order of volatility time-varying volatility front-loaded versus back-loaded early exercise premium | 10 | 10 results, no matching claim |
| 2026-12-24T08:53Z (approx.) | neighbour OR consecutive conjecture American put schedule order of return distributions universally extremal nontransitive cross-products | 10 | 10 results, no matching claim |
| 2026-12-24T08:55Z (approx.) | Zenodo American put schedule order of return laws maximizes price variance sorted neighbouring pairs top-m sums cross-products conjecture | 10 | 10 results, no matching claim |
| 2026-12-24T08:56Z (approx.) | Hill Hordijk 1985 Selection of order of observation in optimal stopping problems pdf full text rules optimal ordering | 10 | 10 results, no matching claim |
| 2026-12-24T08:56Z (approx.) | Total Positivity Properties of American Options 2026 | 10 | 10 results, no matching claim |
| 2026-12-24T08:56Z (approx.) | Bermudan American option monotonicity interchange of periods order of volatilities Black-Scholes operator commute max payoff | 9 | 9 results, no matching claim |
| 2026-12-24T08:58Z (approx.) | optimal stopping of product of independent mean-one random variables, order of factors, put payoff, which permutation maximizes value, majorization criterion | 10 | 10 results, no matching claim |
| 2026-12-24T08:58Z (approx.) | American option binomial model period-dependent volatility order of up-down factors swapped, put value larger when more volatile period first | 9 | 9 results, no matching claim |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | openalex | doi:10.2307/3213757 | Selection of order of observation in optimal stopping problems (Hill, Hordijk 1985) | relative | Abstract: 'several fairly general rules for identification of the optimal ordering based on individual distributions are given'. Abstract read only. Rewards there are the independent observations themselves, not a put on a running product; no neighbouring-pair equivalence is stated in the abstract. |
| C2 | zbmath | Zbl 0628.60055 | On the best order of observation in optimal stopping problems (Gilat 1987) | relative | Abstract: 'It is shown that different (non-degenerate) distributions cannot be order-equivalent.' Abstract read only; it concerns order equivalence, not extremal American put schedules. |
| C3 | openalex | doi:10.1090/S0002-9939-1983-0691293-4 | Prophet inequalities and order selection in optimal stopping problems (Hill 1983) | relative | Abstract: 'A complete determination is made of the possible values for E(sup X_n) and sup{EX_t}' for independent uniformly bounded random variables. Abstract read only; prophet-type bounds, no product or put payoff. |
| C4 | arxiv | arXiv:1911.05096 | On optimal ordering in the optimal stopping problem (Agrawal, Sethuraman, Zhang) | relative | 'the player can either accept the observed reward from Xi and stop, or reject'; 'this ordering problem is NP-hard even in a very restricted case'. Reward is one independent observation, for one fixed instance; no price operator on a product and no universal strike-path quantifier. |
| C5 | arxiv | arXiv:1407.6348 | Convex order for path-dependent derivatives: a dynamic programming approach (Pages) | relative | Prop. 4.1 compares optimal stopping values when '0 <= sigma_k <= kappa_k <= theta_k' at each date k. It compares coefficients date by date and does not permute one set of period laws; sufficient conditions only. |
| C6 | websearch | doi:10.1016/j.spa.2004.05.002 | Properties of American option prices (Ekstrom 2004) | relative | Theorem 4.2 assumes \|sigma_1(s,t)\| <= \|sigma_2(s,t)\| for all s and t. Monotonicity in volatility level, not in the order of a fixed multiset of return laws. |
| C7 | scholar | arXiv:2611.23495 | Total Positivity Properties of American Options (Glasserman, Li, Pirjol) | relative | Abstract: the key condition is 'that log returns on the underlying asset have a log-concave density'. TP2 in strike and expiry; a text search of the paper found no permutation, reordering or majorization. |
| C8 | arxiv | arXiv:2303.02317 | Fast American Option Pricing using Nonlinear Stencils | irrelevant | Title and search record concern an algorithm for pricing, not comparison of schedules. |

## Unavailable

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->
- Stack Exchange comment text: unsearched by keyword (site search and the API index posts only; is:comment is a post search)
- Full texts of Hill-Hordijk 1985, Gilat 1987 and Hill 1983: abstracts read only. Cambridge copies are paywalled; the Cal Poly repository PDFs of the two Hill papers returned a bot challenge, and ams.org robots rules disallow the Hill 1983 PDF. Hill-Hordijk's rules were checked through the description in arXiv:1911.05096.
- Semantic Scholar: all three queries were rate-limited, so it was not searched. Two zbMATH queries failed; reworded ones succeeded.
- Citing-paper lists of Hill-Hordijk 1985 and Gilat 1987 were not walked.
- Bergenthum-Rueschendorf comparison papers (e.g. Zbl 1151.60308) and the scheduling dominance paper "New dominance orders for scheduling problems" were seen as search records and not read.
- Printed monographs on option pricing, majorization and scheduling, theses not indexed online, and practitioner notes.
- The origin of the "neighbour conjecture" (the brief gives source ref `self-posed`): no public posing was found, and local sibling folders were not read, as the brief requires.
