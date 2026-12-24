/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Tree
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! # Natural number certificates for the five-entry rows -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

abbrev Row := Fin 5 → ℕ

/-- A concrete enumeration of index pairs for kernel reduction. -/
def pairs5 : List (Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).map fun a => (i,a)

def pairsAt (j : ℕ) :=
  pairs5.filter fun q => decide (q.2.val < j ∧ j ≤ q.1.val)

def putIn (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: l => if x ≥ a then x :: a :: l else a :: putIn x l

def descend : List ℕ → List ℕ
  | [] => []
  | a :: l => putIn a (descend l)

theorem descend_eq (l : List ℕ) : descend l = l.insertionSort (· ≥ ·) := by
  have e (x : ℕ) (s : List ℕ) : putIn x s = s.orderedInsert (· ≥ ·) x := by
    induction s with
    | nil => simp [putIn]
    | cons b s ih => rw [putIn,List.orderedInsert_cons,ih]
  induction l with
  | nil => simp [descend]
  | cons a l ih => rw [descend,List.insertionSort_cons,e,ih]

/-- Descending product numerators for the cut j. -/
def products (a b : Row) (j : ℕ) :=
  descend ((pairsAt j).map fun q => a q.1 * b q.2)

theorem products_eq (a b : Row) (j : ℕ) : products a b j =
    ((univ.filter (fun q : Fin 5 × Fin 5 => q.2.val < j ∧ j ≤ q.1.val)).val.map
    (fun q => a q.1 * b q.2)).sort (· ≥ ·) := by
  have e : (univ : Finset (Fin 5 × Fin 5)) = ⟨pairs5, by decide⟩ := by decide
  rw [e]
  change _ = ((↑((pairsAt j).map fun q => a q.1 * b q.2) : Multiset ℕ).sort (· ≥ ·))
  rw [Multiset.coe_sort, List.mergeSort_eq_insertionSort]
  exact descend_eq _

/-- Sum of the first m descending product numerators. -/
def rank (a b : Row) (j m : ℕ) := ((products a b j).take m).sum

/-- Interpret a positive sorted row with sum 5d at common denominator d > 0. -/
def mkRow (a : Row) (d : ℕ) (hd : 0 < d)
    (ha : ∀ i j, i ≤ j → a i ≤ a j) (hp : ∀ i, 0 < a i)
    (hs : ∑ i, a i = 5*d) : Law 5 where
  val i := (a i : ℝ) / d
  mono := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast ha i j h) (by positivity)
  pos i := div_pos (by exact_mod_cast hp i) (by positivity)
  sum_eq := by
    rw [← sum_div,← Nat.cast_sum,hs,Nat.cast_mul]
    field_simp

theorem rank_eq {A B : Law 5} {a b : Row} {d : ℕ} (hd : 0 < d)
    (ha : ∀ i, A.val i = (a i : ℝ) / d) (hb : ∀ i, B.val i = (b i : ℝ) / d)
    (j m : ℕ) : topSum m (cross j A B) = (rank a b j m : ℝ) * ((d : ℝ)^2)⁻¹ := by
  let S := (univ.filter (fun q : Fin 5 × Fin 5 => q.2.val < j ∧ j ≤ q.1.val)).val.map
    (fun q => a q.1 * b q.2)
  let f := fun x : ℕ => (x : ℝ) * ((d : ℝ)^2)⁻¹
  have e : cross j A B = S.map f := by
    unfold cross S
    rw [Multiset.map_map]
    congr 1
    funext p
    simp [ha,hb,f,div_eq_mul_inv]
    ring
  have hf (x : ℕ) (_ : x ∈ S) (y : ℕ) (_ : y ∈ S) : x ≥ y ↔ f x ≥ f y := by
    unfold f
    rw [ge_iff_le,ge_iff_le,mul_le_mul_iff_left₀ (by positivity : 0 < ((d : ℝ)^2)⁻¹)]
    simp
  rw [topSum,e,← Multiset.map_sort f S (· ≥ ·) (· ≥ ·) hf, ← List.map_take]
  unfold rank
  rw [products_eq]
  rw [Nat.cast_list_sum, ← List.sum_map_mul_right]

/-- Integer comparison at every allowed cut and rank when n = 5. -/
def tests (a b : Row) : Prop :=
  ∀ j : Fin 5, ∀ m : Fin 7, 1 ≤ j.val → 1 ≤ m.val → m.val ≤ j.val * (5-j.val) →
    rank b a j m ≤ rank a b j m

instance (a b : Row) : Decidable (tests a b) := by unfold tests; infer_instance

theorem passes_iff {A B : Law 5} {a b : Row} {d : ℕ} (hd : 0 < d)
    (ha : ∀ i, A.val i = (a i : ℝ) / d) (hb : ∀ i, B.val i = (b i : ℝ) / d) :
    Passes A B ↔ tests a b := by
  have e (j m : ℕ) : topSum m (cross j B A) ≤ topSum m (cross j A B) ↔
      rank b a j m ≤ rank a b j m := by
    rw [rank_eq hd ha hb,rank_eq hd hb ha,mul_le_mul_iff_left₀ (by positivity : 0 < ((d:ℝ)^2)⁻¹)]
    simp
  constructor
  · intro h j m hj hm hjm
    exact (e _ _).mp (h j m hj j.isLt hm hjm)
  intro h j m hj hjn hm hjm
  have hm' : m < 7 := by
    interval_cases j <;> norm_num at hjm <;> omega
  exact (e _ _).mpr (h ⟨j,hjn⟩ ⟨m,hm'⟩ hj hm hjm)

