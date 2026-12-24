/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Main
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Sanity tests and hypothesis witnesses

1. For every definition, a test that holds and a test that fails.
2. For every theorem of the statement that has hypotheses, objects that meet all of them.
   The two theorems on transitivity have none.

The tests use two laws with two entries: `flatLaw = (1, 1)`, which leaves the stock
unchanged, and `spreadLaw = (1/2, 3/2)`.
-/

@[expose] public section

namespace AmericanPutScheduleConsecutiveExchangeProveSanity

open AmericanPutScheduleConsecutiveExchangeProve

/-- The law `(1, 1)`. -/
noncomputable def flatLaw : Law 2 where
  val := ![1, 1]
  mono := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  pos := by intro i; fin_cases i <;> simp
  sum_eq := by norm_num [Fin.sum_univ_two]

/-- The law `(1/2, 3/2)`. -/
noncomputable def spreadLaw : Law 2 where
  val := ![1 / 2, 3 / 2]
  mono := by intro i j h; fin_cases i <;> fin_cases j <;> first | exact le_rfl | (norm_num at h; done) | norm_num
  pos := by intro i; fin_cases i <;> norm_num
  sum_eq := by norm_num [Fin.sum_univ_two]

/-! ## 1. Definition tests -/

/-! ### `Law` -/

theorem law_exists : ∃ A : Law 2, A.val = ![1 / 2, 3 / 2] := ⟨spreadLaw, rfl⟩

/-- A decreasing list is not a law. -/
theorem law_not_decreasing : ¬ ∃ A : Law 2, A.val = ![3 / 2, 1 / 2] := by
  rintro ⟨A, hA⟩
  have h := A.mono (show (0 : Fin 2) ≤ 1 by decide)
  rw [hA] at h
  norm_num at h

/-- A list with a zero entry is not a law. -/
theorem law_not_zero : ¬ ∃ A : Law 2, A.val = ![0, 2] := by
  rintro ⟨A, hA⟩
  have h := A.pos 0
  rw [hA] at h
  norm_num at h

/-- A list whose mean is not one is not a law. -/
theorem law_not_mean_two : ¬ ∃ A : Law 2, A.val = ![2, 2] := by
  rintro ⟨A, hA⟩
  have h := A.sum_eq
  rw [hA] at h
  norm_num [Fin.sum_univ_two] at h

/-! ### `stock` -/

theorem stock_start (ω : Fin 2 → Fin 2) : stock (fun _ : Fin 2 => spreadLaw) 1 ω 0 = 1 := by
  simp [stock]

theorem stock_two_up : stock (fun _ : Fin 2 => spreadLaw) 1 (fun _ => 1) 2 = 9 / 4 := by
  have h : (Finset.univ.filter fun i : Fin 2 => i.val < 2) = Finset.univ := by decide
  simp only [stock, h, Fin.prod_univ_two, spreadLaw]
  norm_num

/-- After one step only one draw counts. -/
theorem stock_one_up_ne : stock (fun _ : Fin 2 => spreadLaw) 1 (fun _ => 1) 1 ≠ 9 / 4 := by
  have h : (Finset.univ.filter fun i : Fin 2 => i.val < 1) = {0} := by decide
  simp only [stock, h, Finset.prod_singleton, spreadLaw]
  norm_num

/-! ### `IsStoppingTime` -/

/-- Stopping at a fixed date is allowed. -/
theorem isStoppingTime_const {n T : ℕ} (L : Fin T → Law n) (t : Fin (T + 1)) :
    IsStoppingTime L (fun _ => t) := fun _ _ _ => rfl

/-- Stopping at date `1` after a low first draw and at date `2` otherwise is allowed. -/
theorem isStoppingTime_first_draw :
    IsStoppingTime (fun _ : Fin 2 => spreadLaw) (fun ω => if ω 0 = 0 then 1 else 2) := by
  intro ω ω' h
  have h0 := h 0 (by dsimp only; split_ifs <;> decide)
  have key : ω 0 = ω' 0 := by
    generalize ω 0 = a at h0 ⊢
    generalize ω' 0 = b at h0 ⊢
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [spreadLaw] at h0)
  simp only [key]

/-- Stopping at date `0` or `1` according to the draw made between them is not allowed. -/
theorem not_isStoppingTime_anticipating :
    ¬ IsStoppingTime (fun _ : Fin 1 => spreadLaw) (fun ω => if ω 0 = 0 then 0 else 1) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (by intro i hi; simp at hi)
  simp at this

/-- Two indices with the same entry cannot be told apart. -/
theorem not_isStoppingTime_index :
    ¬ IsStoppingTime (fun _ : Fin 2 => flatLaw) (fun ω => if ω 0 = 0 then 1 else 2) := by
  intro h
  have := h (fun _ => 0) (fun _ => 1) (by intro i _; simp [flatLaw])
  simp at this

/-! ### `expectedPayoff` and `price` -/

theorem expectedPayoff_wait :
    expectedPayoff (fun _ : Fin 1 => spreadLaw) 1 (fun _ => 1) (fun _ => 1) = 1 / 4 := by
  have h : (Finset.univ.filter fun i : Fin 1 => i.val < 1) = {0} := by decide
  rw [expectedPayoff, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  simp only [stock, Fin.val_one, h, Finset.prod_singleton, spreadLaw]
  norm_num [Equiv.funUnique]

theorem expectedPayoff_wait_ne :
    expectedPayoff (fun _ : Fin 1 => spreadLaw) 1 (fun _ => 1) (fun _ => 1) ≠ 0 := by
  rw [expectedPayoff_wait]; norm_num

/-- Stopping at once at the strike pays nothing. -/
theorem expectedPayoff_stop :
    expectedPayoff (fun _ : Fin 1 => spreadLaw) 1 (fun _ => 1) (fun _ => 0) = 0 := by
  simp [expectedPayoff, stock]

/-- Every stopping time pays at most the price. -/
theorem expectedPayoff_le_price {n T : ℕ} (L : Fin T → Law n) (s : ℝ) (k : ℕ → ℝ)
    (τ : (Fin T → Fin n) → Fin (T + 1)) (hτ : IsStoppingTime L τ) :
    expectedPayoff L s k τ ≤ price L s k :=
  le_ciSup (f := fun τ : {τ : (Fin T → Fin n) → Fin (T + 1) // IsStoppingTime L τ} =>
    expectedPayoff L s k τ.val) (Set.finite_range _).bddAbove ⟨τ, hτ⟩

theorem price_one_step : price (fun _ : Fin 1 => spreadLaw) 1 (fun _ => 1) = 1 / 4 := by
  apply le_antisymm
  · have : Nonempty {τ : (Fin 1 → Fin 2) → Fin 2 //
        IsStoppingTime (fun _ : Fin 1 => spreadLaw) τ} := ⟨⟨_, isStoppingTime_const _ 0⟩⟩
    refine ciSup_le fun ⟨τ, hτ⟩ => ?_
    by_cases h : ∃ ω, τ ω = 0
    · obtain ⟨ω, hω⟩ := h
      have : τ = fun _ => 0 := by
        funext ω'
        rw [← hω]
        exact hτ ω ω' (by intro i hi; simp [hω] at hi)
      subst this
      exact expectedPayoff_stop.trans_le (by norm_num)
    · have : τ = fun _ => 1 := by
        funext ω
        have h1 : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
        exact h1 _ fun h0 => h ⟨ω, h0⟩
      subst this
      exact expectedPayoff_wait.le
  · rw [← expectedPayoff_wait]
    exact expectedPayoff_le_price _ _ _ _ (isStoppingTime_const _ 1)

theorem price_one_step_ne : price (fun _ : Fin 1 => spreadLaw) 1 (fun _ => 1) ≠ 0 := by
  rw [price_one_step]; norm_num

/-! ### `IsStrikePath` -/

theorem isStrikePath_drop : IsStrikePath 2 (fun t => if t < 2 then 1 else 1 / 2) := by
  refine ⟨fun t ht => ?_, by norm_num⟩
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals norm_num

theorem not_isStrikePath_rise : ¬ IsStrikePath 2 (fun t => if t < 2 then 1 / 2 else 1) := by
  intro h
  have := h.1 1 (by norm_num)
  norm_num at this

theorem not_isStrikePath_zero : ¬ IsStrikePath 2 (fun _ => 0) := fun h => lt_irrefl _ h.2

/-! ### `topSum` and `cross` -/

theorem topSum_two : topSum 2 {1, 3, 2} = 5 := by
  have h : ({1, 3, 2} : Multiset ℝ) = (([3, 2, 1] : List ℝ) : Multiset ℝ) := by
    refine Multiset.coe_eq_coe.mpr ?_
    exact (List.Perm.swap 3 1 [2]).trans ((List.Perm.swap 2 1 []).cons 3)
  rw [topSum, h, Multiset.coe_sort, List.mergeSort_eq_self]
  · norm_num
  · norm_num

theorem topSum_two_ne : topSum 2 {1, 3, 2} ≠ 4 := by rw [topSum_two]; norm_num

theorem topSum_one_singleton (x : ℝ) : topSum 1 {x} = x := by simp [topSum]

theorem cross_flat_spread : cross 1 flatLaw spreadLaw = {1 / 2} := by
  have h : (Finset.univ.filter fun q : Fin 2 × Fin 2 => q.2.val < 1 ∧ 1 ≤ q.1.val) =
      {(1, 0)} := by decide
  rw [cross, h]
  simp [flatLaw, spreadLaw]

theorem cross_spread_flat : cross 1 spreadLaw flatLaw = {3 / 2} := by
  have h : (Finset.univ.filter fun q : Fin 2 × Fin 2 => q.2.val < 1 ∧ 1 ≤ q.1.val) =
      {(1, 0)} := by decide
  rw [cross, h]
  simp [flatLaw, spreadLaw]

theorem cross_ne : cross 1 flatLaw spreadLaw ≠ cross 1 spreadLaw flatLaw := by
  rw [cross_flat_spread, cross_spread_flat, Ne, Multiset.singleton_inj]
  norm_num

/-! ### `Passes` and `NeighboursPass` -/

theorem passes_spread_flat : Passes spreadLaw flatLaw := by
  intro j m hj hj2 hm hmj
  obtain rfl : j = 1 := by omega
  obtain rfl : m = 1 := by omega
  rw [cross_flat_spread, cross_spread_flat, topSum_one_singleton, topSum_one_singleton]
  norm_num

theorem not_passes_flat_spread : ¬ Passes flatLaw spreadLaw := by
  intro h
  have := h 1 1 le_rfl (by norm_num) le_rfl (by norm_num)
  rw [cross_flat_spread, cross_spread_flat, topSum_one_singleton, topSum_one_singleton] at this
  norm_num at this

theorem neighboursPass_spread_flat : NeighboursPass ![spreadLaw, flatLaw] := by
  intro i h
  obtain rfl : i = 0 := by omega
  exact passes_spread_flat

theorem not_neighboursPass_flat_spread : ¬ NeighboursPass ![flatLaw, spreadLaw] :=
  fun h => not_passes_flat_spread (h 0 Nat.one_lt_two)

/-! ### `IsUniversalMax` and `IsUniversalMin`

At the spot `1` with strikes `1, 1, 1/2`, the order `(flat, spread)` is worth nothing,
because no date and no outcome gives a positive payoff. The order `(spread, flat)` pays
`1/4` when stopped at date `1`. -/

theorem price_flat_spread_le :
    price ![flatLaw, spreadLaw] 1 (fun t => if t < 2 then 1 else 1 / 2) ≤ 0 := by
  have : Nonempty {τ : (Fin 2 → Fin 2) → Fin 3 //
      IsStoppingTime ![flatLaw, spreadLaw] τ} := ⟨⟨_, isStoppingTime_const _ 0⟩⟩
  refine ciSup_le fun ⟨τ, _⟩ => ?_
  have h0 : ∀ ω : Fin 2 → Fin 2, ∀ t : Fin 3,
      max ((if t.val < 2 then (1 : ℝ) else 1 / 2) -
        stock ![flatLaw, spreadLaw] 1 ω t.val) 0 = 0 := by
    intro ω t
    have h1 : (Finset.univ.filter fun i : Fin 2 => i.val < 1) = {0} := by decide
    have h2 : (Finset.univ.filter fun i : Fin 2 => i.val < 2) = Finset.univ := by decide
    have hf : flatLaw.val (ω 0) = 1 := by
      generalize ω 0 = a; fin_cases a <;> simp [flatLaw]
    have hs : 1 / 2 ≤ spreadLaw.val (ω 1) := by
      generalize ω 1 = a; fin_cases a <;> norm_num [spreadLaw]
    apply max_eq_right
    fin_cases t
    · simp [stock]
    · simp only [stock, h1, Finset.prod_singleton]
      norm_num [hf]
    · simp only [stock, h2, Fin.prod_univ_two]
      norm_num [hf] at hs ⊢
      exact hs
  simp only [expectedPayoff, h0]
  simp

theorem price_spread_flat_ge :
    1 / 4 ≤ price ![spreadLaw, flatLaw] 1 (fun t => if t < 2 then 1 else 1 / 2) := by
  refine le_trans (le_of_eq ?_)
    (expectedPayoff_le_price _ _ _ _ (isStoppingTime_const _ 1))
  have h1 : (Finset.univ.filter fun i : Fin 2 => i.val < 1) = {0} := by decide
  rw [expectedPayoff, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [stock, Fin.val_one, h1, Finset.prod_singleton, Fin.sum_univ_two]
  norm_num [finTwoArrowEquiv, spreadLaw]

theorem swap_laws {n : ℕ} (A B : Law n) :
    ![A, B] ∘ (Equiv.swap (0 : Fin 2) 1) = ![B, A] := by
  funext i; fin_cases i <;> simp

/-- A schedule that repeats one law is universally maximal among its orderings. -/
theorem isUniversalMax_const : IsUniversalMax (fun _ : Fin 2 => spreadLaw)
    (fun _ => spreadLaw) := fun _ _ _ _ _ => le_rfl

theorem not_isUniversalMax_flat_spread :
    ¬ IsUniversalMax ![flatLaw, spreadLaw] ![flatLaw, spreadLaw] := by
  intro h
  have h1 := h (Equiv.swap 0 1) 1 _ one_pos isStrikePath_drop
  rw [swap_laws] at h1
  linarith [price_flat_spread_le, price_spread_flat_ge]

/-- A schedule that repeats one law is universally minimal among its orderings. -/
theorem isUniversalMin_const : IsUniversalMin (fun _ : Fin 2 => spreadLaw)
    (fun _ => spreadLaw) := fun _ _ _ _ _ => le_rfl

theorem not_isUniversalMin_spread_flat :
    ¬ IsUniversalMin ![spreadLaw, flatLaw] ![spreadLaw, flatLaw] := by
  intro h
  have h1 := h (Equiv.swap 0 1) 1 _ one_pos isStrikePath_drop
  rw [swap_laws] at h1
  linarith [price_flat_spread_le, price_spread_flat_ge]

/-! ### `Law.maxEntry` and `Law.variance` -/

theorem maxEntry_spread : Law.maxEntry spreadLaw = 3 / 2 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i <;> norm_num [spreadLaw]
  · exact le_ciSup (f := spreadLaw.val) (Set.finite_range _).bddAbove 1

theorem maxEntry_spread_ne : Law.maxEntry spreadLaw ≠ 1 := by
  rw [maxEntry_spread]; norm_num

theorem variance_spread : Law.variance spreadLaw = 1 / 4 := by
  norm_num [Law.variance, spreadLaw, Fin.sum_univ_two]

theorem variance_spread_ne : Law.variance spreadLaw ≠ 0 := by
  rw [variance_spread]; norm_num

theorem variance_flat : Law.variance flatLaw = 0 := by
  norm_num [Law.variance, flatLaw, Fin.sum_univ_two]

/-! ## 2. Hypothesis witnesses -/

/-- The hypotheses of `consecutive_comparison`, with a schedule that passes its
neighbouring test. -/
theorem consecutive_comparison_hypotheses :
    ∃ (n T : ℕ) (_ : 2 ≤ n) (_ : 2 ≤ T) (L : Fin T → Law n), NeighboursPass L :=
  ⟨2, 2, le_rfl, le_rfl, ![spreadLaw, flatLaw], neighboursPass_spread_flat⟩

/-- The hypotheses of `failed_cut_witness`, with a law before and a law after the
exchanged pair and with rational entries throughout. -/
theorem failed_cut_witness_hypotheses :
    ∃ (n : ℕ) (A B : Law n) (U W : List (Law n)) (j m : ℕ)
      (_ : 1 ≤ j) (_ : j < n) (_ : 1 ≤ m) (_ : m ≤ j * (n - j))
      (_ : topSum m (cross j A B) < topSum m (cross j B A)),
      U ≠ [] ∧ W ≠ [] ∧ ∀ H ∈ A :: B :: (U ++ W), ∀ i, ∃ q : ℚ, (q : ℝ) = H.val i := by
  refine ⟨2, flatLaw, spreadLaw, [spreadLaw], [flatLaw], 1, 1, le_rfl, by norm_num,
    le_rfl, by norm_num, ?_, by simp, by simp, ?_⟩
  · rw [cross_flat_spread, cross_spread_flat, topSum_one_singleton, topSum_one_singleton]
    norm_num
  · have hf : ∀ i, ∃ q : ℚ, (q : ℝ) = flatLaw.val i := by
      intro i; exact ⟨1, by fin_cases i <;> simp [flatLaw]⟩
    have hs : ∀ i, ∃ q : ℚ, (q : ℝ) = spreadLaw.val i := by
      intro i
      fin_cases i
      · exact ⟨1 / 2, by norm_num [spreadLaw]⟩
      · exact ⟨3 / 2, by norm_num [spreadLaw]⟩
    intro H hH
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl
    exacts [hf, hs, hs, hf]

/-- The hypotheses of `variance_order_criterion`: a list, a permutation that sorts it by
nonincreasing variance, and a sorted list that passes its neighbouring tests. -/
theorem variance_order_criterion_hypotheses :
    ∃ (n T : ℕ) (_ : 2 ≤ n) (_ : 2 ≤ T) (L : Fin T → Law n) (q : Equiv.Perm (Fin T))
      (_ : Antitone (fun i => (L (q i)).variance)), NeighboursPass (L ∘ q) := by
  refine ⟨2, 2, le_rfl, le_rfl, ![flatLaw, spreadLaw], Equiv.swap 0 1, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [variance_spread, variance_flat]
  · rw [swap_laws]
    exact neighboursPass_spread_flat

/-! The next statements project the examples above to just the outer hypotheses. -/

theorem consecutive_comparison_nonvacuous :
    ∃ (n T : ℕ) (_ : 2 ≤ n) (_ : 2 ≤ T) (L : Fin T → Law n), True := by
  obtain ⟨n,T,hn,hT,L,_⟩ := consecutive_comparison_hypotheses
  exact ⟨n,T,hn,hT,L,trivial⟩

theorem variance_order_criterion_nonvacuous :
    ∃ (n T : ℕ) (_ : 2 ≤ n) (_ : 2 ≤ T) (L : Fin T → Law n), True := by
  obtain ⟨n,T,hn,hT,L,_⟩ := variance_order_criterion_hypotheses
  exact ⟨n,T,hn,hT,L,trivial⟩

theorem failed_cut_witness_nonvacuous :
    ∃ (n : ℕ) (A B : Law n) (U W : List (Law n)) (j m : ℕ)
      (_ : 1 ≤ j) (_ : j < n) (_ : 1 ≤ m) (_ : m ≤ j * (n - j))
      (_ : topSum m (cross j A B) < topSum m (cross j B A)), True := by
  obtain ⟨n,A,B,U,W,j,m,hj,hjn,hm,hmj,hδ,_⟩ := failed_cut_witness_hypotheses
  exact ⟨n,A,B,U,W,j,m,hj,hjn,hm,hmj,hδ,trivial⟩

/-- `consecutive_comparison` applied to the order `(spread, flat)` and two members of its
list. Universal maximality of this order is equivalent to its neighbouring test. -/
theorem consecutive_comparison_application :
    IsUniversalMax ![spreadLaw, flatLaw] ![spreadLaw, flatLaw] ↔
      NeighboursPass ![spreadLaw, flatLaw] :=
  consecutive_comparison (n := 2) (T := 2) le_rfl le_rfl ![spreadLaw, flatLaw]
    _ (.head _) _ (.tail _ (.tail _ (.head _)))

end AmericanPutScheduleConsecutiveExchangeProveSanity
