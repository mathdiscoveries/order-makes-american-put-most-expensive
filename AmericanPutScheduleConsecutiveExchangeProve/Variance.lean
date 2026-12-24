/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Comparison

/-! # Strict variance separation and uniqueness under arbitrary tie breaking -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

theorem full_rank (A B : Law n) (j : ℕ) (hj : j < n) :
    topSum (j*(n-j)) (cross j A B) = total (cross j A B) id := by
  rw [topSum,total_sort,List.take_of_length_le]
  · simp
  · simp [cross_card _ _ _ hj]

theorem above_of_pass (hn : 0 < (n : ℝ)) {A B : Law n} (h : Passes A B) :
    Above B.val A.val := by
  intro j
  by_cases hj : j < n
  · by_cases hj0 : j = 0
    · rw [hj0,hi_zero,B.sum_eq,A.sum_eq]
    have hp := h j (j*(n-j)) (by omega) hj
      (Nat.mul_pos (by omega) (by omega)) le_rfl
    rw [full_rank _ _ j hj,full_rank _ _ j hj] at hp
    have e (A B : Law n) : rows A B id 1 = A.val := by
      funext i
      simp only [rows,avg,id_eq,one_mul,← mul_sum,B.sum_eq]
      field_simp
    have hsq := cancel_square A B j id 1
    rw [e,e] at hsq
    simp only [one_mul,id_eq] at hsq
    apply sub_nonneg.mp
    rw [hsq]
    exact div_nonneg (sub_nonneg.mpr hp) hn.le
  simp [hi_end (le_of_not_gt hj)]

/-- Discrete summation by parts. Remove the least weight and recurse
on the remaining coordinates. -/
theorem weighted (u v : Fin n → ℝ) (h : ∀ j, 0 ≤ ∑ i ∈ hi n j, u i)
    (hv : Monotone v) (hn : ∀ i, 0 ≤ v i) : 0 ≤ ∑ i, v i * u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : ∀ j, 0 ≤ ∑ i ∈ hi n j, u i.succ := by
      intro j
      simpa [hi,sum_filter,Fin.sum_univ_succ] using h (j+1)
    have h1 := ih (fun i => u i.succ) (fun i => v i.succ - v 0) ht
      (fun i j hij => sub_le_sub_right (hv (Fin.succ_le_succ_iff.mpr hij)) _)
      (fun i => sub_nonneg.mpr (hv (Fin.zero_le _)))
    have h0 := h 0
    rw [hi_zero,Fin.sum_univ_succ] at h0
    simp only [sub_mul,sum_sub_distrib,← mul_sum] at h1
    rw [Fin.sum_univ_succ]
    linarith [mul_nonneg (hn 0) h0]

theorem variance_rigid (hn : 0 < (n : ℝ)) {A B : Law n} (h : Passes A B) :
    B.variance ≤ A.variance ∧ (B.variance = A.variance → B = A) := by
  have hw := weighted (fun i => A.val i - B.val i) B.val
    (fun j => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (above_of_pass hn h j))
    B.mono (fun i => (B.pos i).le)
  have hs : (∑ i, (A.val i - B.val i)^2) ≤
      (∑ i, (A.val i - 1)^2) - ∑ i, (B.val i - 1)^2 := by
    have he : (∑ i, (A.val i - 1)^2) - (∑ i, (B.val i - 1)^2) =
        (∑ i, (A.val i - B.val i)^2) + 2 * (∑ i, B.val i * (A.val i - B.val i)) -
          2 * ((∑ i, A.val i) - ∑ i, B.val i) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    rw [he,A.sum_eq,B.sum_eq]
    linarith
  constructor
  · exact div_le_div_of_nonneg_right
      (sub_nonneg.mp ((sum_nonneg fun i _ => sq_nonneg _).trans hs)) hn.le
  intro e
  unfold Law.variance at e
  rw [(div_left_inj' hn.ne').mp e,sub_self] at hs
  have eq : B.val = A.val := by
    funext i
    have hi' := (single_le_sum (f := fun i => (A.val i - B.val i)^2)
      (fun i _ => sq_nonneg _) (mem_univ i)).trans hs
    nlinarith
  cases A; cases B; congr

/-- Equal variances anywhere along a passing chain force equality of the laws. -/
theorem chain_rigid (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (h : NeighboursPass L)
    {i j : ℕ} (hij : i ≤ j) (hj : j < T) :
    let A := L ⟨i,hij.trans_lt hj⟩
    let B := L ⟨j,hj⟩
    B.variance ≤ A.variance ∧ (B.variance = A.variance → B = A) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ => rfl⟩
  | succ j hij ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := variance_rigid hn (h j hj)
    exact ⟨h3.trans h1, fun e => (h4 (le_antisymm h3 (h1.trans e.ge))).trans
      (h2 (le_antisymm h1 (e.ge.trans h3)))⟩

theorem unique_sorted (hn : 0 < (n : ℝ)) (L : Fin T → Law n)
    (p q : Equiv.Perm (Fin T)) (hp : NeighboursPass (L ∘ p))
    (hq : Antitone (fun i => (L (q i)).variance)) : L ∘ p = L ∘ q := by
  have hm : Antitone ((fun i => (L i).variance) ∘ p) :=
    fun i j h => (chain_rigid hn _ hp (show i.val ≤ j.val from h) j.isLt).1
  have e := Tuple.unique_antitone (τ := q) hm hq
  funext i
  let j := p.symm (q i)
  have he : (L ∘ p) j = (L ∘ q) i := congrArg L (p.apply_symm_apply _)
  have hv : ((L ∘ p) i).variance = ((L ∘ p) j).variance := by
    rw [he]; exact congrFun e i
  rw [← he]
  rcases le_total i j with h|h
  · exact ((chain_rigid hn _ hp (show i.val ≤ j.val from h) j.isLt).2 hv.symm).symm
  · exact (chain_rigid hn _ hp (show j.val ≤ i.val from h) i.isLt).2 hv

theorem max_relabel (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (p : Equiv.Perm (Fin T)) :
    IsUniversalMax L (L ∘ p) ↔ NeighboursPass (L ∘ p) := by
  constructor
  · intro h
    exact must_pass hn _ (.inl fun q => h (q.trans p))
  intro h q
  have e := max_of_pass hn _ h (q.trans p.symm)
  have eq : (L ∘ p) ∘ (q.trans p.symm) = L ∘ q := by funext i; simp
  rwa [eq] at e

theorem min_relabel (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (p : Equiv.Perm (Fin T)) :
    IsUniversalMin L (L ∘ p) ↔ NeighboursPass (L ∘ p ∘ Fin.rev) := by
  have er : (L ∘ p ∘ Fin.rev) ∘ Fin.rev = L ∘ p := by funext; simp
  constructor
  · intro h
    apply must_pass hn
    right
    rw [er]
    exact fun q => h ((q.trans Fin.revPerm).trans p)
  intro h q
  have e := min_of_pass hn _ h ((q.trans p.symm).trans Fin.revPerm)
  rw [er] at e
  have eq : (L ∘ p ∘ Fin.rev) ∘ ((q.trans p.symm).trans Fin.revPerm) = L ∘ q := by
    funext i; simp [Fin.revPerm]
  rwa [eq] at e

/-- **Existence and uniqueness.** Let `n, T ≥ 2` and let `L` list any `T` laws with `n`
entries each, in any order and with repetitions allowed. Some permutation `q` sorts them
by nonincreasing variance. For every such `q`, however ties are broken:

* some ordering of `L` is universally maximal if and only if the sorted list `L ∘ q`
  passes all its neighbouring tests;
* some ordering of `L` is universally minimal if and only if the sorted list `L ∘ q`
  passes all its neighbouring tests;
* if the sorted list passes them, then an ordering is universally maximal exactly when it
  is the sorted list, and universally minimal exactly when it is the reverse of the
  sorted list. Here orderings are compared as lists of laws, so exchanging identical laws
  changes nothing. -/
theorem variance_order_criterion {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) (L : Fin T → Law n) :
    (∃ q : Equiv.Perm (Fin T), Antitone (fun i => (L (q i)).variance)) ∧
    ∀ q : Equiv.Perm (Fin T), Antitone (fun i => (L (q i)).variance) →
      ((∃ p : Equiv.Perm (Fin T), IsUniversalMax L (L ∘ p)) ↔ NeighboursPass (L ∘ q)) ∧
      ((∃ p : Equiv.Perm (Fin T), IsUniversalMin L (L ∘ p)) ↔ NeighboursPass (L ∘ q)) ∧
      (NeighboursPass (L ∘ q) →
        (∀ p : Equiv.Perm (Fin T), IsUniversalMax L (L ∘ p) ↔ L ∘ p = L ∘ q) ∧
        (∀ p : Equiv.Perm (Fin T), IsUniversalMin L (L ∘ p) ↔ L ∘ p = L ∘ q ∘ Fin.rev)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have _ := hT  -- The argument also covers shorter schedules.
  let f := fun i => -(L i).variance
  refine ⟨⟨Tuple.sort f, fun i j hij => neg_le_neg_iff.mp (Tuple.monotone_sort f hij)⟩,?_⟩
  intro q hq
  have ma (p : Equiv.Perm (Fin T)) (h : IsUniversalMax L (L ∘ p)) : L ∘ p = L ∘ q :=
    unique_sorted hn' L p q ((max_relabel hn' L p).mp h) hq
  have mi (p : Equiv.Perm (Fin T)) (h : IsUniversalMin L (L ∘ p)) :
      L ∘ p = L ∘ q ∘ Fin.rev := by
    have e := unique_sorted hn' L (Fin.revPerm.trans p) q ((min_relabel hn' L p).mp h) hq
    funext i
    simpa [Fin.revPerm] using congrFun e i.rev
  have reverse_min (h : NeighboursPass (L ∘ q)) : IsUniversalMin L (L ∘ q ∘ Fin.rev) := by
    apply (min_relabel hn' L (Fin.revPerm.trans q)).mpr
    have e : L ∘ (Fin.revPerm.trans q) ∘ Fin.rev = L ∘ q := by funext; simp [Fin.revPerm]
    rwa [e]
  refine ⟨⟨?_,fun h => ⟨q,(max_relabel hn' L q).mpr h⟩⟩,
    ⟨?_,fun h => ⟨Fin.revPerm.trans q,reverse_min h⟩⟩,?_⟩
  · rintro ⟨p,h⟩
    rw [← ma p h]
    exact (max_relabel hn' L p).mp h
  · rintro ⟨p,h⟩
    exact (unique_sorted hn' L (Fin.revPerm.trans p) q ((min_relabel hn' L p).mp h) hq)
      ▸ (show NeighboursPass (L ∘ (Fin.revPerm.trans p)) from (min_relabel hn' L p).mp h)
  · intro h
    exact ⟨fun p => ⟨ma p,fun e => e.symm ▸ (max_relabel hn' L q).mpr h⟩,
      fun p => ⟨mi p,fun e => e.symm ▸ reverse_min h⟩⟩
