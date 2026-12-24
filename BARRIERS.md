# Formalization status

All five compared theorems have library proofs under the stated hypotheses. There are no remaining mathematical barriers, external hypotheses or registered open problems.

| Theorem | Proof file |
|---|---|
| `consecutive_comparison` | `Comparison.lean` |
| `failed_cut_witness` | `Witness.lean` |
| `variance_order_criterion` | `Variance.lean` |
| `three_laws_not_transitive` | `Examples.lean` |
| `four_laws_not_transitive` | `Examples.lean` |

The paths in the table are relative to `AmericanPutScheduleConsecutiveExchangeProve/`. For each of these library theorems, `Verify.lean` reports only `propext`, `Classical.choice` and `Quot.sound`. The implementation uses no proof placeholders or native decision procedure. The separate comparator specification in `Challenge.lean` contains five placeholders.

The [proof map](sources/lean-proof.md) details the finite substitutes for the convex function and integral arguments, along with the scope of the example calculations.
