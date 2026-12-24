/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Examples

/-! # Clearing denominators in the five-branch stopping recursion -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

/-- A row with a common denominator and the law it describes. -/
structure Entry (d : ℕ) where
  law : Law 5
  row : Row
  eq : ∀ i, law.val i = (row i : ℝ) / d

def five (f : Fin 5 → ℕ) := f 0 + (f 1 + (f 2 + (f 3 + f 4)))

theorem five_cast (f : Fin 5 → ℕ) : (five f : ℝ) = ∑ i, (f i : ℝ) := by
  simp [Fin.sum_univ_succ, five]

/-- Integer price numerator at level t with strike numerators k and
stock numerator x, representing stock x / (N * d ^ t) with strike k t / N. -/
def units {d : ℕ} (k : ℕ → ℕ) : List (Entry d) → ℕ → ℕ → ℕ
  | [], t, x => k t * d^t - x
  | A :: l, t, x => max ((k t * d^t - x) * (5*d)^(l.length+1))
      (five fun i => units k l (t+1) (x * A.row i))

/-- Read strike numerators with a common denominator N. -/
def strikes (N : ℕ) (k : ℕ → ℕ) (t : ℕ) := (k t : ℝ) / N

theorem cash {N d : ℕ} (hd : 0 < d) (hN : 0 < N) (a t x : ℕ) :
    max ((a : ℝ) / N - x / ((N:ℝ)*d^t)) 0 =
      ((a*d^t - x : ℕ) : ℝ) / ((N:ℝ)*d^t) := by
  have he : (a : ℝ) / N - x / ((N:ℝ)*d^t) =
      (((a*d^t : ℕ) : ℝ) - x) / ((N:ℝ)*d^t) := by
    push_cast
    field_simp
  rw [he]
  rcases le_total x (a*d^t) with h|h
  · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
      (by positivity))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity))]

theorem price_units {N d : ℕ} (hd : 0 < d) (hN : 0 < N) (k : ℕ → ℕ)
    (l : List (Entry d)) (t x : ℕ) :
    price (l.map Entry.law).get ((x:ℝ) / (N*d^t : ℝ)) (fun u => strikes N k (t+u)) =
      (units k l t x : ℝ) / (N*d^t*(5*d)^l.length : ℝ) := by
  induction l generalizing t x with
  | nil =>
    rw [price_list (by norm_num)]
    simp only [List.map_nil,z,cut,units,List.length_nil,pow_zero,mul_one,Nat.add_zero,strikes]
    rw [← cash hd hN,add_max,add_zero,max_comm]
    congr 1
    ring
  | cons A l ih =>
    let s := fun t : ℕ => (N:ℝ)*d^t
    have e (i : Fin 5) : (x:ℝ) / s t * A.law.val i =
        ((x*A.row i : ℕ) : ℝ) / s (t+1) := by
      rw [A.eq]
      simp [s,pow_succ,div_mul_div_comm,mul_assoc]
    have h : Fin.tail (α := fun _ : Fin ((l.map Entry.law).length+1) => Law 5)
        (A.law :: l.map Entry.law).get = (l.map Entry.law).get := rfl
    rw [List.map_cons, price_step (T := (l.map Entry.law).length) _ (by norm_num)]
    have et (u : ℕ) : strikes N k (t+(u+1)) = strikes N k (t+1+u) := by congr 1; omega
    simp only [List.get_cons_zero,h,Nat.add_zero,et]
    unfold s at e
    simp only [e,ih]
    simp only [units,List.length_cons,Nat.cast_max,Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, five_cast, ← sum_div]
    rw [← max_div_div_right (by positivity : 0 ≤ (N:ℝ)*d^t*(5*d)^(l.length+1))]
    congr 1
    · rw [strikes,cash hd hN]
      field_simp
    · rw [pow_succ,pow_succ]
      field_simp

theorem unit_price {N d : ℕ} (hd : 0 < d) (hN : 0 < N) (k : ℕ → ℕ)
    (l : List (Entry d)) :
    price (l.map Entry.law).get 1 (strikes N k) =
      (units k l 0 N : ℝ) / (N*(5*d)^l.length : ℝ) := by
  simpa [div_self (by positivity : (N:ℝ) ≠ 0)] using price_units hd hN k l 0 N
