/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Gap

/-! # Three-drop strike paths detecting a failed comparison -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

theorem pair_value (hn : 0 < n) (A B : Law n) (W : List (Law n)) (u : ℕ)
    {K : ℝ} (hK : 0 < K) (d H : ℝ) :
    z (path u K d H (late hn W K)) (A :: B :: W) u 1 = cut H (pairAvg A B K d 1) := by
  let k := path u K d H (late hn W K)
  have e : z k W (u+2) = cut K := suffix_value hn W k _ hK (by simp [k,path])
    (fun i hi' => by simp [k,path,show ¬ i ≤ u by omega,show i ≠ u+1 by omega,hi'.ne'])
  have a : k u - k (u+1) = H := by simp [k,path]
  have b : k (u+1) - k (u+2) = d := by simp [k,path]
  change z k _ _ _ = _
  simp only [z, e, a, b, pairAvg]

/-- **Quantitative witness.** Let `A, B` be laws and `U, W` lists of laws, possibly empty,
all with `n` entries. Suppose that at some cut `1 ≤ j < n` and rank `1 ≤ m ≤ j (n - j)`
the difference `δ = S_m(D_j(B, A)) - S_m(D_j(A, B))` is positive. Put `r = |U| + 1` and
let the spot `s` be the inverse of the product of the largest entries of the laws in `U`
(`s = 1` if `U` is empty). Then `s > 0`, and there is a strike path for the
`|U| + |W| + 2` steps with at most three strict drops for which the price of
`(U, B, A, W)` exceeds the price of `(U, A, B, W)` by at least `δ / n ^ (r + 1)`.
If all entries of all the laws are rational, then the spot and the strikes of this
witness are rational. -/
theorem failed_cut_witness {n : ℕ} (A B : Law n) (U W : List (Law n)) (j m : ℕ)
    (hj : 1 ≤ j) (hjn : j < n) (hm : 1 ≤ m) (hmj : m ≤ j * (n - j))
    (hδ : topSum m (cross j A B) < topSum m (cross j B A)) :
    0 < ((U.map Law.maxEntry).prod)⁻¹ ∧
    ∃ k : ℕ → ℝ, IsStrikePath (U.length + W.length + 2) k ∧
      ((Finset.range (U.length + W.length + 2)).filter
        (fun t => k (t + 1) < k t)).card ≤ 3 ∧
      (topSum m (cross j B A) - topSum m (cross j A B)) / (n : ℝ) ^ (U.length + 2) ≤
        price (U ++ B :: A :: W).get ((U.map Law.maxEntry).prod)⁻¹ k -
          price (U ++ A :: B :: W).get ((U.map Law.maxEntry).prod)⁻¹ k ∧
      ((∀ H ∈ A :: B :: (U ++ W), ∀ i, ∃ q : ℚ, (q : ℝ) = H.val i) →
        (∃ q : ℚ, (q : ℝ) = ((U.map Law.maxEntry).prod)⁻¹) ∧
          ∀ t, t ≤ U.length + W.length + 2 → ∃ q : ℚ, (q : ℝ) = k t) := by
  have hn : 0 < n := by omega
  have _ := sub_pos.mpr hδ  -- The lower bound itself also holds for a nonpositive difference.
  have hn' : 0 < (n : ℝ) := by positivity
  obtain ⟨hp,hr⟩ := max_prod hn U
  have hs := inv_pos.mpr hp
  refine ⟨hs,?_⟩
  obtain ⟨K,hK,e⟩ := threshold A B j m hjn hm hmj
  obtain ⟨p,_,he⟩ := Multiset.mem_map.mp hK
  change A.val p.1 * B.val p.2 = K at he
  have hK' : 0 < K := he ▸ mul_pos (A.pos _) (B.pos _)
  let d := rows A B (cut K) 1 ⟨j-1,by omega⟩
  let H := pairAvg A B K d 1
  let δ := topSum m (cross j B A) - topSum m (cross j A B)
  let k := path U.length K d H (late hn W K)
  have hd : 0 ≤ d := div_nonneg (sum_nonneg fun i _ => le_max_right _ _) hn'.le
  have hh : 0 ≤ H := div_nonneg (sum_nonneg fun i _ => le_max_right _ _) hn'.le
  obtain ⟨h1,h2⟩ := late_bounds hn W hK'
  obtain ⟨hk,hc⟩ := path_valid U.length W.length h1 h2.le hd hh
  refine ⟨k,hk,hc,?_,?_⟩
  · have hv : z k (A :: B :: W) (0+U.length) 1 = 0 := by
      rw [Nat.zero_add, pair_value hn A B W _ hK']
      simp [cut,H]
    have hw : δ / (n:ℝ)^2 ≤ z k (B :: A :: W) (0+U.length) 1 := by
      rw [Nat.zero_add, pair_value hn B A W _ hK']
      exact (pair_gap A B j hj hjn K δ e).trans (le_max_left _ _)
    obtain ⟨ha,hb⟩ := prefix_gap hn' U _ _ k 0
      (fun i _ hi' => by simp [k,path,show i+1 ≤ U.length by omega,show i ≤ U.length by omega])
      _ hs (inv_mul_cancel₀ hp.ne') _ hv hw
    rw [price_list hn', price_list hn', ha, add_zero, add_sub_cancel_left,
      pow_add, mul_comm ((n:ℝ)^U.length), ← div_div]
    exact hb
  · intro h
    have hA : ∀ i, RatVal (A.val i) := h A (by simp)
    have hB : ∀ i, RatVal (B.val i) := h B (by simp)
    have hKr : RatVal K := he ▸ (hA _).mul (hB _)
    have hdr : RatVal d := rat_avg hB (fun _ => hKr.shift) (RatVal.one.mul (hA _))
    have hhr : RatVal H := rat_avg hA
      (fun _ hx => hdr.shift (rat_avg hB (fun _ => hKr.shift) hx)) RatVal.one
    have hg : RatVal (late hn W K) := rat_late hn W (fun C hC => h C (by simp [hC])) hKr
    constructor
    · obtain ⟨q,hq⟩ := hr (fun C hC => h C (by simp [hC]))
      exact ⟨q⁻¹,by simp [hq]⟩
    · intro t _
      unfold k path
      split_ifs
      exacts [(hKr.add hdr).add hhr,hKr.add hdr,hKr,hg]
