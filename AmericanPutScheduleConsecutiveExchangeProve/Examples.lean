/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Numbers
public import Mathlib.Tactic.FinCases

/-! # All directed comparisons and minimum margins in both examples -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

def rowA : Row := ![19, 28, 31, 31, 41]
def lawA : Law 5 := mkRow rowA 30 (by decide) (by decide) (by decide) (by decide)
theorem valA (i : Fin 5) : lawA.val i = (rowA i : ℝ) / 30 := by
  change (rowA i : ℝ) / ((30 : ℕ) : ℝ) = _
  norm_num

def rowB : Row := ![25, 26, 29, 32, 38]
def lawB : Law 5 := mkRow rowB 30 (by decide) (by decide) (by decide) (by decide)
theorem valB (i : Fin 5) : lawB.val i = (rowB i : ℝ) / 30 := by
  change (rowB i : ℝ) / ((30 : ℕ) : ℝ) = _
  norm_num

def rowC : Row := ![26, 27, 27, 35, 35]
def lawC : Law 5 := mkRow rowC 30 (by decide) (by decide) (by decide) (by decide)
theorem valC (i : Fin 5) : lawC.val i = (rowC i : ℝ) / 30 := by
  change (rowC i : ℝ) / ((30 : ℕ) : ℝ) = _
  norm_num

def rowD : Row := ![5, 40, 40, 40, 165]
def lawD : Law 5 := mkRow rowD 58 (by decide) (by decide) (by decide) (by decide)
theorem valD (i : Fin 5) : lawD.val i = (rowD i : ℝ) / 58 := by
  change (rowD i : ℝ) / ((58 : ℕ) : ℝ) = _
  norm_num

def rowE : Row := ![15, 35, 40, 65, 135]
def lawE : Law 5 := mkRow rowE 58 (by decide) (by decide) (by decide) (by decide)
theorem valE (i : Fin 5) : lawE.val i = (rowE i : ℝ) / 58 := by
  change (rowE i : ℝ) / ((58 : ℕ) : ℝ) = _
  norm_num

def rowF : Row := ![20, 30, 55, 80, 105]
def lawF : Law 5 := mkRow rowF 58 (by decide) (by decide) (by decide) (by decide)
theorem valF (i : Fin 5) : lawF.val i = (rowF i : ℝ) / 58 := by
  change (rowF i : ℝ) / ((58 : ℕ) : ℝ) = _
  norm_num

def rowG : Row := ![25, 25, 70, 85, 85]
def lawG : Law 5 := mkRow rowG 58 (by decide) (by decide) (by decide) (by decide)
theorem valG (i : Fin 5) : lawG.val i = (rowG i : ℝ) / 58 := by
  change (rowG i : ℝ) / ((58 : ℕ) : ℝ) = _
  norm_num

/-- Minimum signed margin in numerator units. -/
def margin (a b : Row) (z : ℤ) : Prop :=
  let gaps := fun (j : Fin 5) (m : Fin 7) => (rank a b j m : ℤ) - rank b a j m
  (∀ j : Fin 5, ∀ m : Fin 7, 1 ≤ j.val → 1 ≤ m.val → m.val ≤ j.val * (5-j.val) →
    z ≤ gaps j m) ∧
  (∃ j : Fin 5, ∃ m : Fin 7, 1 ≤ j.val ∧ 1 ≤ m.val ∧ m.val ≤ j.val * (5-j.val) ∧
    z = gaps j m)

instance (a b : Row) (z : ℤ) : Decidable (margin a b z) := by
  unfold margin
  dsimp only
  infer_instance

theorem marginAB : margin rowA rowB (2) := by decide +kernel
theorem marginAC : margin rowA rowC (-13) := by decide +kernel
theorem marginBC : margin rowB rowC (0) := by decide +kernel

theorem testAB : Passes lawA lawB := by
  rw [passes_iff (by decide : 0 < 30) (a := rowA) (b := rowB)
    (A := lawA) (B := lawB) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testAC : ¬ Passes lawA lawC := by
  rw [passes_iff (by decide : 0 < 30) (a := rowA) (b := rowC)
    (A := lawA) (B := lawC) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testBA : ¬ Passes lawB lawA := by
  rw [passes_iff (by decide : 0 < 30) (a := rowB) (b := rowA)
    (A := lawB) (B := lawA) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testBC : Passes lawB lawC := by
  rw [passes_iff (by decide : 0 < 30) (a := rowB) (b := rowC)
    (A := lawB) (B := lawC) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testCA : ¬ Passes lawC lawA := by
  rw [passes_iff (by decide : 0 < 30) (a := rowC) (b := rowA)
    (A := lawC) (B := lawA) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testCB : ¬ Passes lawC lawB := by
  rw [passes_iff (by decide : 0 < 30) (a := rowC) (b := rowB)
    (A := lawC) (B := lawB) (fun i => rfl) (fun i => rfl)]
  decide +kernel

/-- **The test is not transitive: three laws.** The laws with five entries
`A = (19, 28, 31, 31, 41) / 30`, `B = (25, 26, 29, 32, 38) / 30` and
`C = (26, 27, 27, 35, 35) / 30` satisfy `A ⪰ B` and `B ⪰ C`, but not `A ⪰ C`. None of
the three reversed comparisons `B ⪰ A`, `C ⪰ B`, `C ⪰ A` holds. -/
theorem three_laws_not_transitive :
    ∃ A B C : Law 5,
      A.val = ![19 / 30, 28 / 30, 31 / 30, 31 / 30, 41 / 30] ∧
      B.val = ![25 / 30, 26 / 30, 29 / 30, 32 / 30, 38 / 30] ∧
      C.val = ![26 / 30, 27 / 30, 27 / 30, 35 / 30, 35 / 30] ∧
      Passes A B ∧ Passes B C ∧ ¬ Passes A C ∧
      ¬ Passes B A ∧ ¬ Passes C B ∧ ¬ Passes C A := by
  refine ⟨lawA, lawB, lawC, ?_, ?_, ?_,
    testAB, testBC, testAC, testBA, testCB, testCA⟩
  all_goals funext i; fin_cases i <;> norm_num [mkRow,lawA,rowA,lawB,rowB,lawC,rowC]

theorem marginDE : margin rowD rowE (50) := by decide +kernel
theorem marginDF : margin rowD rowF (-150) := by decide +kernel
theorem marginDG : margin rowD rowG (-350) := by decide +kernel
theorem marginEF : margin rowE rowF (0) := by decide +kernel
theorem marginEG : margin rowE rowG (-25) := by decide +kernel
theorem marginFG : margin rowF rowG (0) := by decide +kernel

theorem testDE : Passes lawD lawE := by
  rw [passes_iff (by decide : 0 < 58) (a := rowD) (b := rowE)
    (A := lawD) (B := lawE) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testDF : ¬ Passes lawD lawF := by
  rw [passes_iff (by decide : 0 < 58) (a := rowD) (b := rowF)
    (A := lawD) (B := lawF) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testDG : ¬ Passes lawD lawG := by
  rw [passes_iff (by decide : 0 < 58) (a := rowD) (b := rowG)
    (A := lawD) (B := lawG) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testED : ¬ Passes lawE lawD := by
  rw [passes_iff (by decide : 0 < 58) (a := rowE) (b := rowD)
    (A := lawE) (B := lawD) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testEF : Passes lawE lawF := by
  rw [passes_iff (by decide : 0 < 58) (a := rowE) (b := rowF)
    (A := lawE) (B := lawF) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testEG : ¬ Passes lawE lawG := by
  rw [passes_iff (by decide : 0 < 58) (a := rowE) (b := rowG)
    (A := lawE) (B := lawG) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testFD : ¬ Passes lawF lawD := by
  rw [passes_iff (by decide : 0 < 58) (a := rowF) (b := rowD)
    (A := lawF) (B := lawD) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testFE : ¬ Passes lawF lawE := by
  rw [passes_iff (by decide : 0 < 58) (a := rowF) (b := rowE)
    (A := lawF) (B := lawE) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testFG : Passes lawF lawG := by
  rw [passes_iff (by decide : 0 < 58) (a := rowF) (b := rowG)
    (A := lawF) (B := lawG) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testGD : ¬ Passes lawG lawD := by
  rw [passes_iff (by decide : 0 < 58) (a := rowG) (b := rowD)
    (A := lawG) (B := lawD) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testGE : ¬ Passes lawG lawE := by
  rw [passes_iff (by decide : 0 < 58) (a := rowG) (b := rowE)
    (A := lawG) (B := lawE) (fun i => rfl) (fun i => rfl)]
  decide +kernel

theorem testGF : ¬ Passes lawG lawF := by
  rw [passes_iff (by decide : 0 < 58) (a := rowG) (b := rowF)
    (A := lawG) (B := lawF) (fun i => rfl) (fun i => rfl)]
  decide +kernel

/-- **The test is not transitive: four laws.** The laws with five entries
`D = 5 (1, 8, 8, 8, 33) / 58`, `E = 5 (3, 7, 8, 13, 27) / 58`,
`F = 5 (4, 6, 11, 16, 21) / 58` and `G = 5 (5, 5, 14, 17, 17) / 58` satisfy `D ⪰ E`,
`E ⪰ F` and `F ⪰ G`, but none of `D ⪰ F`, `D ⪰ G`, `E ⪰ G`. None of the six reversed
comparisons holds. -/
theorem four_laws_not_transitive :
    ∃ D E F G : Law 5,
      D.val = ![5 / 58, 40 / 58, 40 / 58, 40 / 58, 165 / 58] ∧
      E.val = ![15 / 58, 35 / 58, 40 / 58, 65 / 58, 135 / 58] ∧
      F.val = ![20 / 58, 30 / 58, 55 / 58, 80 / 58, 105 / 58] ∧
      G.val = ![25 / 58, 25 / 58, 70 / 58, 85 / 58, 85 / 58] ∧
      Passes D E ∧ Passes E F ∧ Passes F G ∧
      ¬ Passes D F ∧ ¬ Passes D G ∧ ¬ Passes E G ∧
      ¬ Passes E D ∧ ¬ Passes F E ∧ ¬ Passes G F ∧
      ¬ Passes F D ∧ ¬ Passes G D ∧ ¬ Passes G E := by
  refine ⟨lawD, lawE, lawF, lawG, ?_, ?_, ?_, ?_,
    testDE, testEF, testFG, testDF, testDG, testEG, testED, testFE, testGF, testFD, testGD, testGE⟩
  all_goals funext i; fin_cases i <;> norm_num [mkRow,lawD,rowD,lawE,rowE,lawF,rowF,lawG,rowG]


theorem reverse_cut_one :
    rank rowB rowA 1 4 < rank rowA rowB 1 4 ∧
    rank rowC rowA 1 4 < rank rowA rowC 1 4 ∧
    rank rowC rowB 1 4 < rank rowB rowC 1 4 ∧
    rank rowE rowD 1 4 < rank rowD rowE 1 4 ∧
    rank rowF rowD 1 4 < rank rowD rowF 1 4 ∧
    rank rowG rowD 1 4 < rank rowD rowG 1 4 ∧
    rank rowF rowE 1 4 < rank rowE rowF 1 4 ∧
    rank rowG rowE 1 4 < rank rowE rowG 1 4 ∧
    rank rowG rowF 1 4 < rank rowF rowG 1 4 := by decide +kernel
