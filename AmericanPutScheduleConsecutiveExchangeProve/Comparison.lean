/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Ordering
public import AmericanPutScheduleConsecutiveExchangeProve.Witness
public import Mathlib.Tactic.TFAE

/-! # Equivalence of the two universal extrema and the consecutive tests -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

open List

theorem strict_pair (A B : Law n) (h : ¬Passes A B) (U W : List (Law n)) :
    ∃ s k, 0 < s ∧ IsStrikePath (U.length + W.length + 2) k ∧
    z k (U ++ A :: B :: W) 0 s < z k (U ++ B :: A :: W) 0 s := by
  unfold Passes at h
  push Not at h
  obtain ⟨j,m,hj,hjn,hm,hmj,he⟩ := h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hs,k,hk,_,hg,_⟩ := failed_cut_witness A B U W j m hj hjn hm hmj he
  rw [price_list hn, price_list hn, add_sub_add_left_eq_sub] at hg
  exact ⟨_,k,hs,hk,sub_pos.mp ((div_pos (sub_pos.mpr he) (pow_pos hn _)).trans_le hg)⟩

theorem must_pass (hn : 0 < (n : ℝ)) (L : Fin T → Law n)
    (h : IsUniversalMax L L ∨ IsUniversalMin L (L ∘ Fin.rev)) : NeighboursPass L := by
  intro i hi'
  let a : Fin T := ⟨i,by omega⟩
  let b : Fin T := ⟨i+1,hi'⟩
  let p := Equiv.swap a b
  obtain ⟨U,V,W,e,g,hlen⟩ := split_two L (L ∘ p) a b (by simp [a,b])
    (fun j ha hb => by simp [p,Equiv.swap_apply_of_ne_of_ne ha hb])
  have hv : V = [] := by simpa [a,b] using hlen
  subst V
  simp only [nil_append, Function.comp_apply,p,Equiv.swap_apply_left,Equiv.swap_apply_right] at e g
  have ht := congrArg List.length e
  simp only [length_ofFn,length_append,length_cons] at ht
  have eq (F : Fin T → Law n) (s : ℝ) (k : ℕ → ℝ) :
      price F s k = k 0 - s + z k (ofFn F) 0 s := by simpa using price_z hn k F s 0
  by_contra hf
  rcases h with h|h
  · obtain ⟨s,k,hs,hk,hz⟩ := strict_pair (L a) (L b) hf U W
    rw [show U.length + W.length + 2 = T by omega] at hk
    have c := h p s k hs hk
    rw [eq,eq,e,g] at c
    exact hz.not_ge (le_of_add_le_add_left c)
  · obtain ⟨s,k,hs,hk,hz⟩ := strict_pair (L a) (L b) hf W.reverse U.reverse
    rw [length_reverse,length_reverse,show W.length + U.length + 2 = T by omega] at hk
    have c := h (Fin.revPerm.trans p) s k hs hk
    have er : L ∘ (Fin.revPerm.trans p) = (L ∘ p) ∘ Fin.rev := rfl
    rw [er,eq,eq,reverse_schedule,reverse_schedule,e,g] at c
    simp only [reverse_append,reverse_cons,append_assoc,cons_append,nil_append] at c
    exact hz.not_ge (le_of_add_le_add_left c)

/-- **Consecutive comparison theorem.** Let `n, T ≥ 2` and let `L` be a schedule of `T`
laws with `n` entries each. The following are equivalent.

1. For every permutation, every spot `s > 0` and every strike path, the price of `L` is
   at least the price of the permuted schedule.
2. For every permutation, every spot `s > 0` and every strike path, the price of the
   reversed schedule is at most the price of the permuted schedule.
3. Each law of `L` passes the test against the next one. -/
theorem consecutive_comparison {n T : ℕ} (hn : 2 ≤ n) (hT : 2 ≤ T) (L : Fin T → Law n) :
    [IsUniversalMax L L, IsUniversalMin L (L ∘ Fin.rev), NeighboursPass L].TFAE := by
  have _ := hT  -- The argument also covers shorter schedules.
  have h : 0 < (n : ℝ) := by positivity
  tfae_have 1 → 3 := fun he => must_pass h L (.inl he)
  tfae_have 2 → 3 := fun he => must_pass h L (.inr he)
  tfae_have 3 → 1 := max_of_pass h L
  tfae_have 3 → 2 := min_of_pass h L
  tfae_finish
