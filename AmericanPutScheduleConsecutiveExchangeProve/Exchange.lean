/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Ranks

/-! # Exchange through an arbitrary intervening list -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

theorem middle (A B : Law n) (h : Passes A B) (V W : List (Law n))
    (k : ℕ → ℝ) (t : ℕ) (x : ℝ) (hx : 0 < x) :
    Above (fun i => z k (V ++ A :: W) t (x * B.val i))
      (fun i => z k (V ++ B :: W) t (x * A.val i)) := by
  induction V generalizing t x with
  | nil =>
    have base : Above (rows B A (z k W (t+1)) x) (rows A B (z k W (t+1)) x) := by
      intro j
      apply sub_nonneg.mp
      rw [cancel_square]
      exact div_nonneg (sub_nonneg.mpr (cross_z A B h j W k _ x hx)) (by positivity)
    exact base.shift (rows_mono _ _ (z_mono _ _ _) hx) (k t - k (t+1))
  | cons C V ih =>
    have step : Above (rows B C (z k (V ++ A :: W) (t+1)) x)
        (rows A C (z k (V ++ B :: W) (t+1)) x) := by
      intro j
      simp only [rows, avg, ← sum_div]
      rw [sum_comm, sum_comm (s := hi n j)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun i _ => ?_
      simpa only [mul_right_comm x (C.val i)] using ih (t+1) _ (mul_pos hx (C.pos i)) j
    exact step.shift (rows_mono _ _ (z_mono _ _ _) hx) (k t - k (t+1))

theorem exchange (A B : Law n) (h : Passes A B) (U V W : List (Law n))
    (k : ℕ → ℝ) (t : ℕ) (x : ℝ) (hx : 0 < x) :
    z k (U ++ B :: (V ++ A :: W)) t x ≤ z k (U ++ A :: (V ++ B :: W)) t x := by
  induction U generalizing t x with
  | nil =>
    have e := middle A B h V W k (t+1) x hx 0
    rw [hi_zero] at e
    exact cut_mono (k t - k (t+1)) (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (n : ℝ)))
  | cons C U ih =>
    simp only [List.cons_append, z, avg]
    exact cut_mono _ (div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => ih _ _ (mul_pos hx (C.pos i))) (by positivity))
