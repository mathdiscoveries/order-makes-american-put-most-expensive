/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Exchange
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm

/-! # Sorting by exchanges of consecutive labels -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

open List Equiv

theorem split_one (F G : Fin T → Law n) (a : Fin T) (he : ∀ i, i ≠ a → F i = G i) :
    ∃ V W, ofFn F = V ++ F a :: W ∧ ofFn G = V ++ G a :: W ∧ V.length = a.val := by
  induction T with
  | zero => exact a.elim0
  | succ T ih =>
    rw [ofFn_succ, ofFn_succ (f := G)]
    cases a using Fin.cases with
    | zero =>
      have h : (fun i : Fin T => F i.succ) = fun i => G i.succ :=
        funext fun i => he _ (Fin.succ_ne_zero i)
      rw [h]
      exact ⟨[],_,rfl,rfl,rfl⟩
    | succ a =>
      obtain ⟨V,W,e,f,h⟩ := ih (fun i => F i.succ) (fun i => G i.succ) a
        (fun i hi' => he _ (by simpa))
      rw [e,f,he 0 (Fin.succ_ne_zero a).symm]
      exact ⟨G 0 :: V,W,rfl,rfl,by simp [h]⟩

theorem split_two (F G : Fin T → Law n) (a b : Fin T) (hab : a < b)
    (he : ∀ i, i ≠ a → i ≠ b → F i = G i) :
    ∃ U V W, ofFn F = U ++ F a :: (V ++ F b :: W) ∧
      ofFn G = U ++ G a :: (V ++ G b :: W) ∧ a.val + V.length + 1 = b.val := by
  induction T with
  | zero => exact a.elim0
  | succ T ih =>
    rw [ofFn_succ, ofFn_succ (f := G)]
    obtain ⟨b,rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt hab))
    cases a using Fin.cases with
    | zero =>
      obtain ⟨V,W,e,f,h⟩ := split_one (fun i => F i.succ) (fun i => G i.succ) b
        (fun i hi' => he _ (Fin.succ_ne_zero _) (by simpa))
      rw [e,f]
      exact ⟨[],V,W,rfl,rfl,by simp [h]⟩
    | succ a =>
      obtain ⟨U,V,W,e,f,h⟩ := ih (fun i => F i.succ) (fun i => G i.succ) a b
        (by simpa using hab) (fun i hi' hj => he _ (by simpa) (by simpa))
      rw [e,f,he 0 (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
      exact ⟨G 0 :: U,V,W,rfl,rfl,by simp; omega⟩

theorem reverse_schedule (L : Fin T → Law n) : ofFn (L ∘ Fin.rev) = (ofFn L).reverse := by
  apply List.ext_getElem (by simp)
  intro i h g
  rw [List.getElem_reverse]
  simp [Fin.rev]
  congr 1; ext; simp; omega

theorem lex_smaller (p q : Fin T → Fin T) (a : Fin T) (h : p a < q a)
    (he : ∀ i, i < a → p i = q i) : ofFn p < ofFn q := by
  -- The tuple length and label type are separated for the induction.
  suffices aux : ∀ {m : ℕ} (f g : Fin m → Fin T) (a : Fin m),
      f a < g a → (∀ i, i < a → f i = g i) → ofFn f < ofFn g from aux p q a h he
  intro m
  induction m with
  | zero => exact fun _ _ a => a.elim0
  | succ m ih =>
    intro f g b hb he'
    rw [ofFn_succ, ofFn_succ (f := g)]
    cases b using Fin.cases with
    | zero => exact List.Lex.rel hb
    | succ b =>
      rw [he' 0 (Fin.succ_pos _)]
      exact List.Lex.cons (ih (fun i => f i.succ) (fun i => g i.succ) b hb
        (fun i hi' => he' _ (by simpa)))

/-- Among permutations doing at least as well as the given competitor, choose one
with lexicographically least inverse.
Any inversion of consecutive labels would contradict this choice. -/
theorem sort_bound (L : Fin T → Law n) (hp : NeighboursPass L)
    (F : List (Law n) → ℝ)
    (hF : ∀ A B, Passes A B → ∀ U V W : List (Law n),
      F (U ++ B :: (V ++ A :: W)) ≤ F (U ++ A :: (V ++ B :: W)))
    (p : Equiv.Perm (Fin T)) : F (ofFn (L ∘ p)) ≤ F (ofFn L) := by
  classical
  let f := fun q : Equiv.Perm (Fin T) => F (ofFn (L ∘ q.symm))
  let s := univ.filter (fun q => f p.symm ≤ f q)
  obtain ⟨q,hq,hmin⟩ := exists_min_image s (fun q => ofFn (q : Fin T → Fin T))
    ⟨p.symm, mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have hq' := (mem_filter.mp hq).2
  have hm : Monotone q := by
    cases T with
    | zero => exact fun {i} => i.elim0
    | succ T =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      by_contra! hi'
      let a := i.castSucc
      let b := i.succ
      have ab : a < b := Fin.castSucc_lt_succ
      let r := (swap a b).trans q
      have hlt : ofFn r < ofFn q := by
        apply lex_smaller _ _ a
        · simpa [r] using (show q b < q a from hi')
        · intro j hj
          simp [r, swap_apply_of_ne_of_ne hj.ne (hj.trans ab).ne]
      have hswap : f q ≤ f r := by
        obtain ⟨U,V,W,e,g,_⟩ := split_two (L ∘ q.symm) (L ∘ r.symm) (q b) (q a)
          hi' (by
            intro j hj hk
            have ja : q.symm j ≠ a := fun h => hk (by rw [← h]; simp)
            have jb : q.symm j ≠ b := fun h => hj (by rw [← h]; simp)
            simp [r,swap_apply_of_ne_of_ne ja jb])
        simp [r, -List.ofFn_succ] at e g
        unfold f
        change ofFn (L ∘ r.symm) = _ at g
        rw [e,g]
        exact hF (L a) (L b) (hp i.val i.succ.isLt) U V W
      exact hlt.not_ge (hmin r (mem_filter.mpr ⟨mem_univ _, hq'.trans hswap⟩))
  have eq := (Equiv.Perm.monotone_iff _).mp hm
  subst q
  exact hq'

theorem rev_swap (U V W : List (Law n)) (A B : Law n) :
    (U ++ A :: (V ++ B :: W)).reverse =
    W.reverse ++ B :: (V.reverse ++ A :: U.reverse) := by simp

theorem max_of_pass (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (hp : NeighboursPass L) :
    IsUniversalMax L L := by
  intro p s k hs _
  have e (F : Fin T → Law n) : price F s k = k 0 - s + z k (ofFn F) 0 s := by
    simpa using price_z hn k F s 0
  rw [e,e]
  exact add_le_add_right (sort_bound L hp (fun l => z k l 0 s)
    (fun A B h U V W => exchange A B h U V W k 0 s hs) p) _

theorem min_of_pass (hn : 0 < (n : ℝ)) (L : Fin T → Law n) (hp : NeighboursPass L) :
    IsUniversalMin L (L ∘ Fin.rev) := by
  intro p s k hs _
  have e (F : Fin T → Law n) : price F s k = k 0 - s + z k (ofFn F) 0 s := by
    simpa using price_z hn k F s 0
  have h := sort_bound L hp (fun l => - z k l.reverse 0 s) (by
    intro A B h U V W
    rw [rev_swap,rev_swap,neg_le_neg_iff]
    exact exchange A B h _ _ _ _ _ _ hs) (Fin.revPerm.trans p)
  have eq : L ∘ (Fin.revPerm.trans p) = (L ∘ p) ∘ Fin.rev := rfl
  rw [eq,reverse_schedule,reverse_reverse,neg_le_neg_iff] at h
  rw [e,e,reverse_schedule]
  exact add_le_add_right h _
