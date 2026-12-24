# Consecutive comparisons characterize universally extremal American put schedules

Which order of the return laws gives the most expensive American put for every contract in the model? Only consecutive pairs in the proposed order need to be tested. The same comparisons decide whether the reverse order always gives the least expensive put.

## Model and test

Fix integers `n, T ≥ 2`. There are T independent draws. Each is uniform over the indices of a nondecreasing list of n positive real multipliers with sum n. Repeated entries are allowed. The holder knows the schedule and observes the values drawn. The stock starts at a positive spot and is multiplied by the successive draws. Exercise is allowed at dates 0 through T, with deterministic, positive, nonincreasing discounted strikes. Price is the supremum of expected discounted put payoffs over stopping times for these observations.

To test A against B, cut both lists after entry j, for every `1 ≤ j < n`. Form all products of an upper entry of A with a lower entry of B, retaining multiplicities. Compare these with the products formed after exchanging A and B. For every `1 ≤ m ≤ j(n−j)`, the sum of the m largest products must be at least as large before the exchange.

## Results

| Compared theorem | Result |
|---|---|
| `consecutive_comparison` | Passing all neighbouring tests, maximizing price in the given order and minimizing it in reverse are equivalent. Each extremum is over all permutations, simultaneously for every allowed spot and strike path. |
| `failed_cut_witness` | If a test fails by δ > 0 at any allowed cut and rank, put the pair after any prefix U and before any suffix of laws of the same size. At the reciprocal of the product of the prefix maxima, some allowed path with at most three strict drops makes the swap raise price by at least δ/n^(length(U)+2). For rational entries throughout, the witness is rational. |
| `variance_order_criterion` | Sort by nonincreasing variance with arbitrary tie breaking. A universal maximum exists exactly when this order passes, as does a universal minimum. In that case the sorted list and its reverse are the unique respective solutions up to exchanging identical laws. |
| `three_laws_not_transitive`, `four_laws_not_transitive` | In the two specified examples with n = 5, the only passing comparisons between different rows are from a row to its immediate successor. |

The distinction between positions and labels matters. Two consecutive labels in the proposed order can be far apart in a competing permutation. The proof tracks the upper ranks of the first draw through every intervening step. It can therefore compare these positions without assuming transitivity.

See the [mathematical statement](sources/target.md), [written proof](sources/proof.md) and [proof map](sources/lean-proof.md).

## Building the library

Use Lean and Mathlib v4.35.0. From the package directory run

```sh
lake build
lake build AmericanPutScheduleConsecutiveExchangeProve.Verify
```

`Challenge.lean` gives the comparator specification with placeholder proofs. `Solution.lean` imports the library. The five declarations listed in `comparator.json` are proved in the library, and `Verify.lean` prints their axioms. `Sanity.lean` gives examples, counterexamples and witnesses to the hypotheses.

## Credit

Tyler B. Hughes and AI systems. Generated and checked by AI systems. No human mathematician has yet refereed the proof. Licensed under Apache 2.0.

## Prior Work and Antecedents

The [literature search](sources/litsearch.md) discusses related work on ordering observations and comparing American option prices. The proofs here use no results from these papers as hypotheses.

- Pagès, *[Convex order for path-dependent derivatives: a dynamic programming approach](https://arxiv.org/abs/1407.6348)* (`arXiv:1407.6348`). Comparison of coefficients at successive dates.
- Agrawal, Sethuraman, Zhang, *[On optimal ordering in the optimal stopping problem](https://arxiv.org/abs/1911.05096)* (`arXiv:1911.05096`). Optimal ordering for independent reward observations.
- Glasserman, Li, Pirjol, *[Total Positivity Properties of American Options](https://arxiv.org/abs/2611.23495)* (`arXiv:2611.23495`). Total positivity of American option prices.
- Ekström, *[Properties of American option prices](https://doi.org/10.1016/j.spa.2004.05.002)* (`doi:10.1016/j.spa.2004.05.002`). Comparison of volatility levels.
- Hill, *[Prophet inequalities and order selection in optimal stopping problems](https://doi.org/10.1090/s0002-9939-1983-0691293-4)* (`doi:10.1090/s0002-9939-1983-0691293-4`). Prophet inequalities and the choice of observation order.
- Hill, Hordijk, *[Selection of order of observation in optimal stopping problems](https://doi.org/10.2307/3213757)* (`doi:10.2307/3213757`). Choice of order in optimal stopping.
- Gilat, *[On the best order of observation in optimal stopping problems](https://doi.org/10.1017/S002190020003148X)* (`doi:10.1017/S002190020003148X`). Separating independent reward distributions by an auxiliary observation.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
