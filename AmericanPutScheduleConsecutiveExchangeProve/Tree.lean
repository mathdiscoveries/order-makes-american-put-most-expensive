/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Defs
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Max

/-! # Finite-tree stopping and the transformed backward recursion -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

/-- Stopping dates with the observed-value information constraint. -/
abbrev Rule (L : Fin T → Law n) :=
  {τ : (Fin T → Fin n) → Fin (T + 1) // IsStoppingTime L τ}

/-- Immediate exercise, used also to witness that the rule space is nonempty. -/
def now (L : Fin T → Law n) : Rule L := ⟨fun _ => 0, fun _ _ _ => rfl⟩

theorem optimal (L : Fin T → Law n) (s : ℝ) (k : ℕ → ℝ) :
    ∃ τ : Rule L, price L s k = expectedPayoff L s k τ.val := by
  classical
  have : Nonempty (Rule L) := ⟨now L⟩
  obtain ⟨τ, _, h⟩ := exists_max_image univ
    (fun τ : Rule L => expectedPayoff L s k τ.val) univ_nonempty
  exact ⟨τ, le_antisymm (ciSup_le fun σ => h σ (mem_univ _))
    (le_ciSup (f := fun σ : Rule L => expectedPayoff L s k σ.val)
      (Set.finite_range _).bddAbove τ)⟩

theorem pay_le {L : Fin T → Law n} (s : ℝ) (k : ℕ → ℝ) (τ : Rule L) :
    expectedPayoff L s k τ.val ≤ price L s k :=
  le_ciSup (f := fun σ : Rule L => expectedPayoff L s k σ.val)
    (Set.finite_range _).bddAbove τ

theorem pay_now (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (s : ℝ) (k : ℕ → ℝ) :
    expectedPayoff L s k (fun _ => 0) = max (k 0 - s) 0 := by
  simp [expectedPayoff, stock]
  field_simp

/-- Reconstruct an outcome from its first index and the remaining draws. -/
def branch (i : Fin n) (ω : Fin T → Fin n) : Fin (T+1) → Fin n :=
  Fin.cons i ω

variable (L : Fin (T+1) → Law n)

/-- Split the independent product measure at its first draw, given a family of
remaining stopping dates. -/
theorem pay_later (s : ℝ) (k : ℕ → ℝ) (τ : (Fin (T+1) → Fin n) → Fin (T+2))
    (σ : Fin n → (Fin T → Fin n) → Fin (T+1))
    (h : ∀ i ω, τ (branch i ω) = (σ i ω).succ) :
    expectedPayoff L s k τ =
      (∑ i, expectedPayoff (Fin.tail L) (s * (L 0).val i) (fun t => k (t+1)) (σ i)) / n := by
  have hs (i : Fin n) (ω : Fin T → Fin n) (t : ℕ) :
      stock L s (branch i ω) (t+1) = stock (Fin.tail L) (s * (L 0).val i) ω t := by
    simp [stock, prod_filter, Fin.prod_univ_succ, branch, Fin.tail, mul_assoc]
  rw [expectedPayoff, ← (Fin.consEquiv (fun _ : Fin (T+1) => Fin n)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ i, ∑ ω, max (k (τ (branch i ω)).val -
    stock L s (branch i ω) (τ (branch i ω)).val) 0) / _ = _
  simp only [h, Fin.val_succ, hs, expectedPayoff, ← sum_div, div_div,
    pow_succ]

/-- Use the realized return as the selector, so tied ranks have identical decisions. -/
def waitRule (σ : ℝ → Rule (Fin.tail L)) : Rule L := by
  refine ⟨fun ω => ((σ ((L 0).val (ω 0))).val (Fin.tail ω)).succ, ?_⟩
  intro ω ω' h
  dsimp only at h ⊢
  rw [← h 0 (Nat.zero_lt_succ _)]
  exact congrArg Fin.succ ((σ _).property _ _ fun i hi =>
    h i.succ (Nat.succ_lt_succ hi))

theorem price_step (hn : 0 < (n : ℝ)) (s : ℝ) (k : ℕ → ℝ) :
    price L s k = max (max (k 0 - s) 0)
      ((∑ i, price (Fin.tail L) (s * (L 0).val i) (fun t => k (t+1))) / n) := by
  apply le_antisymm
  · obtain ⟨⟨τ,hτ⟩, h⟩ := optimal L s k
    rw [h]
    dsimp only
    by_cases hz : ∃ ω, τ ω = 0
    · obtain ⟨ω,hω⟩ := hz
      have e : τ = fun _ => 0 := funext fun ω' =>
        (hτ ω ω' (by simp [hω])).trans hω
      rw [e, pay_now hn]
      exact le_max_left _ _
    push Not at hz
    let σ := fun i ω => (τ (branch i ω)).pred (hz _)
    have e (i) (ω) : τ (branch i ω) = (σ i ω).succ := (Fin.succ_pred _ _).symm
    rw [pay_later L s k τ σ e]
    apply le_max_of_le_right
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn.le
    refine pay_le _ _ ⟨σ i, ?_⟩
    intro ω ω' hω
    rw [← Fin.succ_inj, ← e, ← e]
    apply hτ
    intro a ha
    rw [e] at ha
    cases a using Fin.cases with
    | zero => simp [branch]
    | succ a =>
      simpa [branch, Fin.tail] using hω a (Nat.lt_of_succ_lt_succ ha)
  · apply max_le
    · rw [← pay_now hn L]
      exact pay_le _ _ (now L)
    choose σ hσ using fun x : ℝ => optimal (Fin.tail L) (s*x) (fun t => k (t+1))
    apply le_trans _ (pay_le s k (waitRule L σ))
    rw [pay_later L s k _ (fun i => (σ ((L 0).val i)).val)
      (by intro i ω; simp [waitRule, branch])]
    simp only [hσ]
    exact le_rfl

/-- Positive part after a shift. -/
def cut (d x : ℝ) := max (x-d) 0

theorem cut_mono (d : ℝ) : Monotone (cut d) :=
  fun _ _ h => max_le_max (sub_le_sub_right h d) le_rfl

/-- Average over one independent draw. -/
def avg (A : Law n) (f : ℝ → ℝ) (x : ℝ) := (∑ i, f (x * A.val i)) / n

theorem avg_mono (A : Law n) {f : ℝ → ℝ} (h : Monotone f) : Monotone (avg A f) :=
  fun _ _ e => div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => h (mul_le_mul_of_nonneg_right e (A.pos i).le)) (by positivity)

/-- Transformed continuation value starting at date t. -/
def z (k : ℕ → ℝ) : List (Law n) → ℕ → ℝ → ℝ
  | [], t => cut (k t)
  | A :: W, t => fun x => cut (k t - k (t+1)) (avg A (z k W (t+1)) x)

theorem z_mono (k : ℕ → ℝ) (W : List (Law n)) (t : ℕ) : Monotone (z k W t) := by
  induction W generalizing t with
  | nil => exact cut_mono _
  | cons A W ih => exact (cut_mono _).comp (avg_mono A (ih _))

theorem z_nn (k : ℕ → ℝ) (W : List (Law n)) (t : ℕ) (x : ℝ) : 0 ≤ z k W t x := by
  cases W <;> exact le_max_right _ _

theorem price_z (hn : 0 < (n : ℝ)) (k : ℕ → ℝ) (F : Fin T → Law n) (s : ℝ) (t : ℕ) :
    price F s (fun u => k (t+u)) = k t - s + z k (List.ofFn F) t s := by
  induction T generalizing s t with
  | zero =>
    obtain ⟨⟨τ,hτ⟩, e⟩ := optimal F s (fun u => k (t+u))
    have h : τ = fun _ => 0 := funext fun i => Fin.ext (by omega)
    rw [e]
    dsimp only
    rw [h, pay_now hn, List.ofFn_zero, z, cut]
    simp only [Nat.add_zero]
    rcases le_total s (k t) with h|h
    · rw [max_eq_left (by linarith : 0 ≤ k t - s), max_eq_right (by linarith : s - k t ≤ 0)]
      ring
    · rw [max_eq_right (by linarith : k t - s ≤ 0), max_eq_left (by linarith : 0 ≤ s - k t)]
      ring
  | succ T ih =>
    let g := fun i => price (Fin.tail F) (s * (F 0).val i) (fun u => k (t+1+u))
    have h0 : 0 ≤ (∑ i, g i) / n := by
      refine div_nonneg (sum_nonneg fun i _ => ?_) hn.le
      exact (le_max_right _ _).trans ((pay_now hn _ _ _).symm.le.trans
        (pay_le _ _ (now (Fin.tail F))))
    have e : (∑ i, g i) / n = k (t+1) - s + avg (F 0) (z k (List.ofFn (Fin.tail F)) (t+1)) s := by
      simp only [g, ih, sum_add_distrib, sum_sub_distrib, ← mul_sum, Law.sum_eq,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, avg]
      field_simp
    have et (u : ℕ) : k (t + (u+1)) = k (t+1+u) := by congr 1; omega
    rw [price_step F hn, List.ofFn_succ]; simp only [z, cut]
    simp only [et, Nat.add_zero]
    change max (max _ 0) ((∑ i, g i) / n) =
      k t - s + max (avg (F 0) (z k (List.ofFn (Fin.tail F)) (t+1)) s - _) 0
    rw [max_assoc, max_eq_right h0, e, add_max, max_comm]
    congr 1 <;> ring

theorem price_list (hn : 0 < (n : ℝ)) (k : ℕ → ℝ) (W : List (Law n)) (s : ℝ) :
    price W.get s k = k 0 - s + z k W 0 s := by
  simpa using price_z hn k W.get s 0
