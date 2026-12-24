/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Tree
public import Mathlib.Order.Interval.Finset.Fin

/-! # Prefix sums, shifted positive parts and sums over cross-products -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

theorem hinge_lower (l : List ℝ) (f : ℝ → ℝ) (d : ℝ) (m : ℕ) (hm : m ≤ l.length) :
    ((l.take m).map f).sum - m*d ≤ (l.map (fun x => cut d (f x))).sum := by
  induction l generalizing m with
  | nil => simp_all
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases m with
    | zero =>
      simpa using add_le_add (show 0 ≤ cut d (f a) from le_max_right _ _)
        (ih 0 (Nat.zero_le _))
    | succ m =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
      linarith [ih m (by simpa using hm),
        show f a - d ≤ cut d (f a) from le_max_left _ _]

theorem hinge_eq (l : List ℝ) (f : ℝ → ℝ) (d : ℝ)
    (hl : l.Pairwise (· ≥ ·)) (hf : Monotone f) :
    ∃ m ≤ l.length, (l.map (fun x => cut d (f x))).sum =
      ((l.take m).map f).sum - m*d := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : d ≤ f a
    · obtain ⟨m,hm,e⟩ := ih hl.2
      refine ⟨m+1, Nat.succ_le_succ hm, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_succ, e]
      rw [cut, max_eq_left (sub_nonneg.mpr ha)]
      ring
    · have he : (l.map (fun x => cut d (f x))).sum = 0 := by
        apply List.sum_eq_zero
        intro b hb
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
        exact max_eq_right (sub_nonpos.mpr ((hf (hl.1 x hx)).trans (le_of_not_ge ha)))
      refine ⟨0, by simp, ?_⟩
      simp only [List.map_cons,List.sum_cons,he]; simp [cut, le_of_not_ge ha]

/-- Formula (2) at the specific threshold needed to detect a failed rank. -/
theorem hinge_rank (l : List ℝ) (hl : l.Pairwise (· ≥ ·)) (m : ℕ)
    (hp : 1 ≤ m) (hm : m ≤ l.length) :
    ∃ d ∈ l, (l.map (cut d)).sum = (l.take m).sum - m*d := by
  induction l generalizing m with
  | nil => simp_all
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases m with
    | zero => omega
    | succ m =>
      by_cases h : m = 0
      · subst m
        have he : (l.map (cut a)).sum = 0 := by
          apply List.sum_eq_zero
          intro b hb
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
          exact max_eq_right (sub_nonpos.mpr (hl.1 x hx))
        exact ⟨a, by simp, by simp [he, cut]⟩
      obtain ⟨d,hd,e⟩ := ih hl.2 m (by omega) (by simpa using hm)
      refine ⟨d, List.mem_cons_of_mem _ hd, ?_⟩
      simp only [List.map_cons, List.sum_cons, List.take_succ_cons, e, Nat.cast_succ]
      rw [cut, max_eq_left (sub_nonneg.mpr (hl.1 d hd))]
      ring

theorem shift_list (l r : List ℝ) (hl : l.Pairwise (· ≥ ·)) (he : l.length = r.length)
    (f : ℝ → ℝ) (hf : Monotone f) (d : ℝ)
    (h : ∀ m ≤ l.length, ((l.take m).map f).sum ≤ ((r.take m).map f).sum) :
    (l.map (fun x => cut d (f x))).sum ≤ (r.map (fun x => cut d (f x))).sum := by
  obtain ⟨m,hm,e⟩ := hinge_eq l f d hl hf
  rw [e]
  exact (sub_le_sub_right (h m hm) _).trans (hinge_lower r f d m (he ▸ hm))

theorem avg_list (l : List ℝ) (A : Law n) (f : ℝ → ℝ) (x : ℝ) :
    (l.map (fun a => avg A f (x*a))).sum =
    (∑ i, (l.map (fun a => f (x * A.val i * a))).sum) / n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib, add_div]
    simp only [avg, mul_right_comm x a]

/-- Iterate (4) directly on descending product lists. This replaces the
piecewise linear representation in the convex comparison. -/
theorem z_list_le (l r : List ℝ) (hl : l.Pairwise (· ≥ ·)) (he : l.length = r.length)
    (h : ∀ m ≤ l.length, (l.take m).sum ≤ (r.take m).sum)
    (W : List (Law n)) (k : ℕ → ℝ) (t : ℕ) (x : ℝ) (hx : 0 < x) :
    (l.map (fun a => z k W t (x*a))).sum ≤ (r.map (fun a => z k W t (x*a))).sum := by
  induction W generalizing l r t x with
  | nil =>
    apply shift_list l r hl he (fun a => x*a) (fun _ _ h => mul_le_mul_of_nonneg_left h hx.le)
    intro m hm
    simpa [List.sum_map_mul_left] using
      (show ((l.take m).map (fun a => x * id a)).sum ≤
        ((r.take m).map (fun a => x * id a)).sum by
        rw [List.sum_map_mul_left, List.sum_map_mul_left]
        simpa using mul_le_mul_of_nonneg_left (h m hm) hx.le)
  | cons A W ih =>
    apply shift_list l r hl he (fun a => avg A (z k W (t+1)) (x*a))
      (fun _ _ hab => avg_mono A (z_mono _ _ _) (mul_le_mul_of_nonneg_left hab hx.le))
    intro m hm
    rw [avg_list, avg_list]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      ih _ _ hl.take (by simp [he]) ?_ _ _ (mul_pos hx (A.pos i))) (by positivity)
    intro b hb
    simp only [List.length_take] at hb
    rw [List.take_take, List.take_take, min_eq_left (le_min_iff.mp hb).1]
    exact h b (le_min_iff.mp hb).2

/-- Upper portion of a cut, with zero-based indices. -/
def hi (n j : ℕ) := univ.filter (fun i : Fin n => j ≤ i.val)
/-- Lower portion of the same cut. -/
def lo (n j : ℕ) := univ.filter (fun i : Fin n => i.val < j)

theorem split_sum (j : ℕ) (f : Fin n → ℝ) :
    ∑ i ∈ lo n j, f i + ∑ i ∈ hi n j, f i = ∑ i, f i := by
  simpa [lo, hi] using sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < j) f

theorem rect (j : ℕ) :
    (univ.filter (fun q : Fin n × Fin n => q.2.val < j ∧ j ≤ q.1.val)) =
      hi n j ×ˢ lo n j := by ext; simp [hi,lo,and_comm]

theorem cross_card (A B : Law n) (j : ℕ) (hj : j < n) :
    (cross j A B).card = j * (n-j) := by
  have a : lo n j = Iio (⟨j,hj⟩ : Fin n) := by ext; simp [lo, Fin.lt_def]
  have b : hi n j = Ici (⟨j,hj⟩ : Fin n) := by ext; simp [hi, Fin.le_def]
  simp [cross, rect, a, b, mul_comm]

/-- Evaluate a function on all products with their multiplicities. -/
def total (D : Multiset ℝ) (f : ℝ → ℝ) := (D.map f).sum

theorem total_sort (D : Multiset ℝ) (f : ℝ → ℝ) :
    total D f = ((D.sort (· ≥ ·)).map f).sum := by
  simp [total, ← Multiset.sum_coe, ← Multiset.map_coe]

theorem total_cross (A B : Law n) (j : ℕ) (f : ℝ → ℝ) :
    total (cross j A B) f =
      ∑ i ∈ hi n j, ∑ a ∈ lo n j, f (A.val i * B.val a) := by
  rw [total, cross, rect, Multiset.map_map]
  exact sum_product _ _ (fun q => f (A.val q.1 * B.val q.2))

theorem hi_zero : hi n 0 = univ := by simp [hi]

theorem hi_end {j : ℕ} (h : n ≤ j) : hi n j = ∅ := by
  ext i
  simp [hi, show i.val < j from lt_of_lt_of_le i.isLt h]

theorem cross_zero (A B : Law n) : cross 0 A B = 0 := by simp [cross]

theorem cross_z (A B : Law n) (h : Passes A B) (j : ℕ) (W : List (Law n))
    (k : ℕ → ℝ) (t : ℕ) (x : ℝ) (hx : 0 < x) :
    total (cross j B A) (fun a => z k W t (x*a)) ≤
    total (cross j A B) (fun a => z k W t (x*a)) := by
  by_cases hj : j < n
  · by_cases hj0 : j = 0
    · simp [hj0, cross_zero]
    rw [total_sort, total_sort]
    apply z_list_le _ _ (Multiset.pairwise_sort _ _) (by simp [cross_card _ _ j hj]) _ W k t x hx
    intro m hm
    simp only [Multiset.length_sort, cross_card _ _ j hj] at hm
    cases m with
    | zero => simp
    | succ m => exact h _ _ (by omega) hj (by omega) hm
  simp [total_cross, hi_end (le_of_not_gt hj)]

/-- Conditional average with the first rank fixed at i. -/
def rows (A B : Law n) (f : ℝ → ℝ) (x : ℝ) (i : Fin n) :=
  avg B f (x * A.val i)

theorem rows_mono (A B : Law n) {f : ℝ → ℝ} (hf : Monotone f) {x : ℝ} (hx : 0 < x) :
    Monotone (rows A B f x) := fun _ _ h =>
  avg_mono B hf (mul_le_mul_of_nonneg_left (A.mono h) hx.le)

/-- Only the rectangle remains after transposing the upper square. -/
theorem cancel_square (A B : Law n) (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (∑ i ∈ hi n j, rows A B f x i) - (∑ i ∈ hi n j, rows B A f x i) =
    (total (cross j A B) (fun a => f (x*a)) -
      total (cross j B A) (fun a => f (x*a))) / n := by
  have e (A B : Law n) : (∑ i ∈ hi n j, rows A B f x i) =
      (total (cross j A B) (fun a => f (x*a)) +
        ∑ i ∈ hi n j, ∑ b ∈ hi n j, f (x*(A.val i*B.val b))) / n := by
    rw [total_cross, ← sum_add_distrib]
    simp only [rows, avg, ← sum_div, mul_assoc]
    congr 1
    exact sum_congr rfl fun i _ => (split_sum j (fun a => f (x*(A.val i*B.val a)))).symm
  have sq : (∑ i ∈ hi n j, ∑ b ∈ hi n j, f (x*(A.val i*B.val b))) =
      ∑ i ∈ hi n j, ∑ b ∈ hi n j, f (x*(B.val i*A.val b)) := by
    rw [sum_comm]
    simp only [mul_comm (A.val _)]
  rw [e, e, sq, ← sub_div, add_sub_add_right_eq_sub]

/-- All upper tails of the first vector have sums bounded by those of the second. -/
def Above (u v : Fin n → ℝ) := ∀ j, ∑ i ∈ hi n j, u i ≤ ∑ i ∈ hi n j, v i

theorem cut_bound (u : Fin n → ℝ) (d : ℝ) {j b : ℕ} (h : j ≤ b) :
    (∑ i ∈ hi n b, (u i - d)) ≤ ∑ i ∈ hi n j, cut d (u i) := by
  apply le_trans (sum_le_sum (s := hi n b) fun i _ => show u i - d ≤ cut d (u i)
    from le_max_left _ _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => le_max_right _ _)
  intro i hi'
  simp [hi] at hi' ⊢
  omega

theorem cut_at (u : Fin n → ℝ) (d : ℝ) {j b : ℕ} (h : j ≤ b)
    (hlo : ∀ i : Fin n, j ≤ i.val → i.val < b → u i ≤ d)
    (hhi : ∀ i : Fin n, b ≤ i.val → d ≤ u i) :
    (∑ i ∈ hi n j, cut d (u i)) = ∑ i ∈ hi n b, (u i - d) := by
  rw [show (∑ i ∈ hi n b, (u i - d)) = ∑ i ∈ hi n b, cut d (u i) from
    sum_congr rfl fun i hi' => (max_eq_left (sub_nonneg.mpr (hhi i (mem_filter.mp hi').2))).symm]
  symm
  apply sum_subset
  · intro i hi'
    simp [hi] at hi' ⊢
    omega
  · intro i hj hb
    simp [hi] at hj hb
    exact max_eq_right (sub_nonpos.mpr (hlo i hj hb))

theorem Above.shift {u v : Fin n → ℝ} (h : Above u v) (hu : Monotone u) (d : ℝ) :
    Above (fun i => cut d (u i)) (fun i => cut d (v i)) := by
  intro j
  by_cases hj : j < n
  · have aux (b : ℕ) (hb : j ≤ b)
        (hlo : ∀ i : Fin n, j ≤ i.val → i.val < b → u i ≤ d)
        (hhi : ∀ i : Fin n, b ≤ i.val → d ≤ u i) :
        (∑ i ∈ hi n j, cut d (u i)) ≤ ∑ i ∈ hi n j, cut d (v i) := by
      rw [cut_at u d hb hlo hhi]
      apply le_trans _ (cut_bound v d hb)
      rw [sum_sub_distrib, sum_sub_distrib]
      exact sub_le_sub_right (h b) _
    let S := (hi n j).filter (fun i => d ≤ u i)
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image S Fin.val hs
      obtain ⟨ha,hd⟩ := mem_filter.mp ha
      refine aux a.val (mem_filter.mp ha).2 ?_ (fun i hi' => hd.trans (hu hi'))
      intro i hi' ha'
      exact le_of_not_ge fun e => (not_le.mpr ha')
        (hmin i (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi'⟩,e⟩))
    exact aux n hj.le (fun i hi' _ => le_of_not_ge fun e => hs
      ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi'⟩,e⟩⟩)
      (fun i hi' => False.elim (Nat.not_le.mpr i.isLt hi'))
  simp [hi_end (le_of_not_gt hj)]
