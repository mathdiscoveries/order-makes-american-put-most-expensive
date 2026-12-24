/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Ranks
public import Mathlib.Data.Rat.BigOperators

/-! # A threshold at the failed rank and an isolated two-step gap -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

theorem threshold (A B : Law n) (j m : ℕ) (hjn : j < n) (hm : 1 ≤ m)
    (hmj : m ≤ j*(n-j)) :
    ∃ K ∈ cross j A B, topSum m (cross j B A) - topSum m (cross j A B) ≤
      total (cross j B A) (cut K) - total (cross j A B) (cut K) := by
  obtain ⟨K,hK,e⟩ := hinge_rank _ (Multiset.pairwise_sort (cross j A B) (· ≥ ·)) m hm
    (by simpa [cross_card _ _ j hjn])
  refine ⟨K,(Multiset.mem_sort _).mp hK,?_⟩
  rw [total_sort, total_sort, e, topSum, topSum]
  have h := hinge_lower ((cross j B A).sort (· ≥ ·)) id K m
    (by simpa [cross_card _ _ j hjn])
  simp only [id_eq, List.map_id_fun] at h
  linarith

/-- The second averaging step before subtracting the outer drop. -/
def pairAvg (A B : Law n) (K d x : ℝ) :=
  avg A (fun y => cut d (avg B (cut K) y)) x

theorem pair_gap (A B : Law n) (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) (K δ : ℝ)
    (hδ : δ ≤ total (cross j B A) (cut K) - total (cross j A B) (cut K)) :
    let d := rows A B (cut K) 1 ⟨j-1, by omega⟩
    δ / (n : ℝ)^2 ≤ pairAvg B A K d 1 - pairAvg A B K d 1 := by
  intro d
  let f := rows A B (cut K) 1
  let g := rows B A (cut K) 1
  have hf : Monotone f := rows_mono _ _ (cut_mono _) one_pos
  have ef : (∑ i, cut d (f i)) = ∑ i ∈ hi n j, (f i - d) := by
    rw [← hi_zero]
    refine cut_at f d (Nat.zero_le j) (fun i _ h => hf ?_) (fun i h => hf ?_)
    all_goals simp only [Fin.le_def]; omega
  have eg : (∑ i ∈ hi n j, (g i - d)) ≤ ∑ i, cut d (g i) := by
    rw [← hi_zero]
    exact cut_bound g d (Nat.zero_le _)
  have h : δ / n ≤ (∑ i ∈ hi n j, g i) - (∑ i ∈ hi n j, f i) := by
    unfold g f
    rw [cancel_square]
    simp only [one_mul]
    exact div_le_div_of_nonneg_right hδ (by positivity)
  change _ ≤ (∑ i, cut d (g i)) / n - (∑ i, cut d (f i)) / n
  rw [sq, ← div_div, ← sub_div, ef, sum_sub_distrib]
  rw [sum_sub_distrib] at eg
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Constant late strike, chosen recursively from lower bounds for each draw. -/
def late (hn : 0 < n) : List (Law n) → ℝ → ℝ
  | [], K => K / 2
  | C :: W, K => late hn W (K * min 1 (C.val ⟨0,hn⟩))

theorem late_bounds (hn : 0 < n) (W : List (Law n)) {K : ℝ} (hK : 0 < K) :
    0 < late hn W K ∧ late hn W K < K := by
  induction W generalizing K with
  | nil => simp [late, hK]
  | cons C W ih =>
    rw [late]
    obtain ⟨a,b⟩ := ih (mul_pos hK (lt_min one_pos (C.pos ⟨0,hn⟩)))
    exact ⟨a,b.trans_le (mul_le_of_le_one_right hK.le (min_le_left _ _))⟩

/-- Above the threshold all branches lie on the linear piece. The first
strike can differ from the constant tail. -/
theorem suffix_linear (hn : 0 < n) (W : List (Law n)) (k : ℕ → ℝ) (t : ℕ)
    {K : ℝ} (hK : 0 < K) (hk : k t ≤ K) (hc : ∀ i, t < i → k i = late hn W K)
    (x : ℝ) (hx : K ≤ x) : z k W t x = x - k t := by
  induction W generalizing t K x with
  | nil => exact max_eq_left (sub_nonneg.mpr (hk.trans hx))
  | cons C W ih =>
    let R := K * min 1 (C.val ⟨0,hn⟩)
    have hr : 0 < R := mul_pos hK (lt_min one_pos (C.pos _))
    have ht : k (t+1) ≤ R := (hc _ (by omega)).le.trans (late_bounds hn W hr).2.le
    have e (i : Fin n) : z k W (t+1) (x*C.val i) = x*C.val i - k (t+1) :=
      ih _ hr ht (fun u hu => hc u (by omega)) _
        (mul_le_mul hx ((min_le_right _ _).trans (C.mono (show (⟨0,hn⟩ : Fin n) ≤ i from Nat.zero_le _)))
          (lt_min one_pos (C.pos _)).le (hK.le.trans hx))
    have hav : avg C (z k W (t+1)) x = x - k (t+1) := by
      simp only [avg, e, sum_sub_distrib, ← mul_sum, C.sum_eq, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : 0 < (n : ℝ) := by positivity
      field_simp
    simp only [z]; rw [hav, cut, show x - k (t+1) - (k t - k (t+1)) = x - k t by ring,
      max_eq_left (sub_nonneg.mpr (hk.trans hx))]

theorem suffix_value (hn : 0 < n) (W : List (Law n)) (k : ℕ → ℝ) (t : ℕ)
    {K : ℝ} (hK : 0 < K) (hk : k t = K) (hc : ∀ i, t < i → k i = late hn W K) :
    z k W t = cut K := by
  funext x
  rcases le_total K x with h|h
  · rw [suffix_linear hn W k t hK hk.le hc x h, hk, cut, max_eq_left (sub_nonneg.mpr h)]
  have e := z_mono k W t h
  rw [suffix_linear hn W k t hK hk.le hc K le_rfl, hk, sub_self] at e
  rw [cut, max_eq_right (sub_nonpos.mpr h)]
  exact le_antisymm e (z_nn _ _ _ _)

/-- The plateau at the front selects a maximal prefix branch. -/
theorem prefix_gap (hn : 0 < (n : ℝ)) (U V W : List (Law n)) (k : ℕ → ℝ) (t : ℕ)
    (hk : ∀ i, t ≤ i → i < t + U.length → k (i+1) = k i)
    (x : ℝ) (hx : 0 < x) (he : x * (U.map Law.maxEntry).prod = 1)
    (δ : ℝ) (hv : z k V (t+U.length) 1 = 0) (hw : δ ≤ z k W (t+U.length) 1) :
    z k (U ++ V) t x = 0 ∧ δ / (n : ℝ)^U.length ≤ z k (U ++ W) t x := by
  induction U generalizing t x with
  | nil => simp at he; subst x; simpa using And.intro hv hw
  | cons C U ih =>
    have : Nonempty (Fin n) := ⟨⟨0,by exact_mod_cast hn⟩⟩
    obtain ⟨a,_,ha⟩ := exists_max_image univ C.val univ_nonempty
    have ec : C.maxEntry = C.val a := le_antisymm (ciSup_le fun i => ha i (mem_univ _))
      (le_ciSup (f := C.val) (Set.finite_range _).bddAbove a)
    simp only [List.map_cons, List.prod_cons, ec, ← mul_assoc] at he
    rw [List.length_cons, show t + (U.length+1) = t+1+U.length by omega] at hv hw
    obtain ⟨h1,h2⟩ := ih (t+1) (fun i hi' hi'' => hk i (by omega) (by simp; omega))
      _ (mul_pos hx (C.pos a)) he hv hw
    have h0 : k (t+1) = k t := hk t le_rfl (by simp)
    simp only [List.cons_append, z, h0, cut, sub_self, sub_zero, avg, List.length_cons]
    constructor
    · apply max_eq_right
      exact div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun i hi' =>
        (z_mono _ _ _ (mul_le_mul_of_nonneg_left (ha i hi') hx.le)).trans h1.le) hn.le
    · apply le_max_of_le_left
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right (h2.trans (single_le_sum
        (f := fun i => z k (U ++ W) (t+1) (x*C.val i))
        (fun i _ => z_nn _ _ _ _) (mem_univ a))) hn.le

/-- Membership in the image of the rational numbers in the reals. -/
def RatVal (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x

theorem RatVal.one : RatVal 1 := ⟨1, by simp⟩

theorem RatVal.add {x y} (a : RatVal x) (b : RatVal y) : RatVal (x+y) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨p+q,by simp⟩

theorem RatVal.mul {x y} (a : RatVal x) (b : RatVal y) : RatVal (x*y) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨p*q,by simp⟩

theorem RatVal.shift {d x} (a : RatVal d) (b : RatVal x) : RatVal (cut d x) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  unfold cut
  rcases max_choice ((q:ℝ)-p) 0 with h|h
  · exact ⟨q-p,by simp [h]⟩
  · exact ⟨0,by simp [h]⟩

theorem rat_avg {A : Law n} (hA : ∀ i, RatVal (A.val i)) {f : ℝ → ℝ}
    (hf : ∀ y, RatVal y → RatVal (f y)) {x} (hx : RatVal x) : RatVal (avg A f x) := by
  choose q hq using fun i => hf _ (hx.mul (hA i))
  exact ⟨(∑ i, q i) / n,by simp [avg,hq]⟩

theorem rat_late (hn : 0 < n) (W : List (Law n))
    (hw : ∀ A ∈ W, ∀ i, RatVal (A.val i)) {K} (hk : RatVal K) : RatVal (late hn W K) := by
  induction W generalizing K with
  | nil =>
    obtain ⟨q,rfl⟩ := hk
    exact ⟨q/2,by simp [late]⟩
  | cons C W ih =>
    rw [late]
    apply ih (fun A ha => hw A (by simp [ha]))
    apply hk.mul
    rcases min_choice 1 (C.val ⟨0,hn⟩) with h|h <;> rw [h]
    exact RatVal.one
    exact hw C (by simp) _

theorem max_prod (hn : 0 < n) (U : List (Law n)) :
    0 < (U.map Law.maxEntry).prod ∧
    ((∀ A ∈ U, ∀ i, RatVal (A.val i)) → RatVal (U.map Law.maxEntry).prod) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  induction U with
  | nil => exact ⟨one_pos, fun _ => RatVal.one⟩
  | cons C U ih =>
    obtain ⟨a,_,ha⟩ := exists_max_image univ C.val univ_nonempty
    have ec : C.maxEntry = C.val a := le_antisymm (ciSup_le fun i => ha i (mem_univ _))
      (le_ciSup (f := C.val) (Set.finite_range _).bddAbove a)
    rw [List.map_cons, List.prod_cons, ec]
    exact ⟨mul_pos (C.pos _) ih.1,fun h => (h C (by simp) a).mul
      (ih.2 (fun A ha => h A (by simp [ha])))⟩

/-- Constant through date u, then K+d for one date, K for one date and ε thereafter. -/
def path (u : ℕ) (K d H ε : ℝ) (t : ℕ) :=
  if t ≤ u then K+d+H else if t = u+1 then K+d else if t = u+2 then K else ε

theorem path_valid (u w : ℕ) {K d H ε : ℝ} (he : 0 < ε) (hle : ε ≤ K)
    (hd : 0 ≤ d) (hh : 0 ≤ H) :
    IsStrikePath (u+w+2) (path u K d H ε) ∧
    ((range (u+w+2)).filter (fun t => path u K d H ε (t+1) < path u K d H ε t)).card ≤ 3 := by
  constructor
  · constructor
    · intro t _
      unfold path
      split_ifs <;> first | omega | linarith
    · unfold path
      split_ifs <;> linarith
  · apply le_trans (card_le_card (t := {u,u+1,u+2}) ?_)
    · simp
    intro t ht
    obtain ⟨_,e⟩ := mem_filter.mp ht
    simp only [mem_insert, mem_singleton]
    unfold path at e
    split_ifs at e <;> first | omega | linarith
