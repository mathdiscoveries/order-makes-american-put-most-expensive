/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanPutScheduleConsecutiveExchangeProve.Arithmetic

public import AmericanPutScheduleConsecutiveExchangeProve.Gap
/-! # Exact price checks at the displayed strikes -/

@[expose] public noncomputable section

namespace AmericanPutScheduleConsecutiveExchangeProve

open Finset
variable {n T : ℕ}

def eA : Entry 30 := ⟨lawA,rowA,fun _ => rfl⟩
def eB : Entry 30 := ⟨lawB,rowB,fun _ => rfl⟩
def eC : Entry 30 := ⟨lawC,rowC,fun _ => rfl⟩
def eD : Entry 58 := ⟨lawD,rowD,fun _ => rfl⟩
def eE : Entry 58 := ⟨lawE,rowE,fun _ => rfl⟩
def eF : Entry 58 := ⟨lawF,rowF,fun _ => rfl⟩
def eG : Entry 58 := ⟨lawG,rowG,fun _ => rfl⟩

theorem AC_products :
    products rowA rowC 3 = [1107,1107,1066,837,837,806] ∧
    products rowC rowA 3 = [1085,1085,980,980,665,665] := by decide +kernel

def pairK : ℕ → ℕ
  | 0 => 24874
  | 1 => 23405
  | _ => 20925

theorem numAC : units pairK [eA,eC] 0 22500 = 53415000 := by decide +kernel
theorem priceAC : price ([eA,eC].map Entry.law).get 1
    (strikes 22500 pairK) = 1187 / 11250 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 22500),numAC]
  norm_num

theorem numCA : units pairK [eC,eA] 0 22500 = 53707500 := by decide +kernel
theorem priceCA : price ([eC,eA].map Entry.law).get 1
    (strikes 22500 pairK) = 2387 / 22500 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 22500),numCA]
  norm_num

theorem sharp_gap :
    price ([eC,eA].map Entry.law).get 1 (strikes 22500 pairK) -
    price ([eA,eC].map Entry.law).get 1 (strikes 22500 pairK) = 13 / 22500 := by
  rw [priceCA,priceAC]
  norm_num

def tripleK : ℕ → ℕ
  | 0 => 1252
  | 1 => 1252
  | 2 => 1200
  | _ => 1125

theorem numABC : units tripleK [eA,eB,eC] 0 1125 = 639596250 := by decide +kernel
theorem priceABC : price ([eA,eB,eC].map Entry.law).get 1
    (strikes 1125 tripleK) = 6317 / 37500 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numABC]
  norm_num

theorem numACB : units tripleK [eA,eC,eB] 0 1125 = 635906250 := by decide +kernel
theorem priceACB : price ([eA,eC,eB].map Entry.law).get 1
    (strikes 1125 tripleK) = 2261 / 13500 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numACB]
  norm_num

theorem numBAC : units tripleK [eB,eA,eC] 0 1125 = 627896250 := by decide +kernel
theorem priceBAC : price ([eB,eA,eC].map Entry.law).get 1
    (strikes 1125 tripleK) = 55813 / 337500 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numBAC]
  norm_num

theorem numBCA : units tripleK [eB,eC,eA] 0 1125 = 608028750 := by decide +kernel
theorem priceBCA : price ([eB,eC,eA].map Entry.law).get 1
    (strikes 1125 tripleK) = 54047 / 337500 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numBCA]
  norm_num

theorem numCAB : units tripleK [eC,eA,eB] 0 1125 = 618907500 := by decide +kernel
theorem priceCAB : price ([eC,eA,eB].map Entry.law).get 1
    (strikes 1125 tripleK) = 9169 / 56250 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numCAB]
  norm_num

theorem numCBA : units tripleK [eC,eB,eA] 0 1125 = 598657500 := by decide +kernel
theorem priceCBA : price ([eC,eB,eA].map Entry.law).get 1
    (strikes 1125 tripleK) = 8869 / 56250 := by
  rw [unit_price (by decide : 0 < 30) (by decide : 0 < 1125),numCBA]
  norm_num

def fourK : ℕ → ℕ
  | 0 => 20064911
  | 1 => 20064911
  | 2 => 17371000
  | 3 => 14969800
  | _ => 12194500

theorem numDEFG : units fourK [eD,eE,eF,eG] 0 12194500 = 80306815387429000 := by decide +kernel
theorem priceDEFG : price ([eD,eE,eF,eG].map Entry.law).get 1
    (strikes 12194500 fourK) = 3292747361 / 3536405000 := by
  rw [unit_price (by decide : 0 < 58) (by decide : 0 < 12194500),numDEFG]
  norm_num

theorem numDEGF : units fourK [eD,eE,eG,eF] 0 12194500 = 80265001934658000 := by decide +kernel
theorem numDFEG : units fourK [eD,eF,eE,eG] 0 12194500 = 79825478961229000 := by decide +kernel
theorem numDFGE : units fourK [eD,eF,eG,eE] 0 12194500 = 79526024356144000 := by decide +kernel
theorem numDGEF : units fourK [eD,eG,eE,eF] 0 12194500 = 79675012513458000 := by decide +kernel
theorem numDGFE : units fourK [eD,eG,eF,eE] 0 12194500 = 79479209768200000 := by decide +kernel
theorem numEDFG : units fourK [eE,eD,eF,eG] 0 12194500 = 76699181898316000 := by decide +kernel
theorem numEDGF : units fourK [eE,eD,eG,eF] 0 12194500 = 76670409121900000 := by decide +kernel
theorem numEFDG : units fourK [eE,eF,eD,eG] 0 12194500 = 75030839671036000 := by decide +kernel
theorem numEFGD : units fourK [eE,eF,eG,eD] 0 12194500 = 73657595831995000 := by decide +kernel
theorem numEGDF : units fourK [eE,eG,eD,eF] 0 12194500 = 74659645334620000 := by decide +kernel
theorem numEGFD : units fourK [eE,eG,eF,eD] 0 12194500 = 73377387513592000 := by decide +kernel
theorem numFDEG : units fourK [eF,eD,eE,eG] 0 12194500 = 73153192972487000 := by decide +kernel
theorem numFDGE : units fourK [eF,eD,eG,eE] 0 12194500 = 72486337057044000 := by decide +kernel
theorem numFEDG : units fourK [eF,eE,eD,eG] 0 12194500 = 72320540805767000 := by decide +kernel
theorem numFEGD : units fourK [eF,eE,eG,eD] 0 12194500 = 70312150531578000 := by decide +kernel
theorem numFGDE : units fourK [eF,eG,eD,eE] 0 12194500 = 70441489276429000 := by decide +kernel
theorem numFGED : units fourK [eF,eG,eE,eD] 0 12194500 = 69801188494410000 := by decide +kernel
theorem numGDEF : units fourK [eG,eD,eE,eF] 0 12194500 = 71927941341556000 := by decide +kernel
theorem numGDFE : units fourK [eG,eD,eF,eE] 0 12194500 = 71067101563697000 := by decide +kernel
theorem numGEDF : units fourK [eG,eE,eD,eF] 0 12194500 = 71464597022102000 := by decide +kernel
theorem numGEFD : units fourK [eG,eE,eF,eD] 0 12194500 = 69598511026610000 := by decide +kernel
theorem numGFDE : units fourK [eG,eF,eD,eE] 0 12194500 = 69831061629339000 := by decide +kernel
theorem numGFED : units fourK [eG,eF,eE,eD] 0 12194500 = 69166938476957000 := by decide +kernel
theorem priceGFED : price ([eG,eF,eE,eD].map Entry.law).get 1
    (strikes 12194500 fourK) = 2835989113 / 3536405000 := by
  rw [unit_price (by decide : 0 < 58) (by decide : 0 < 12194500),numGFED]
  norm_num

/-- The 24 schedules, in lexicographic order of their labels. -/
def orders4 : List (List (Entry 58)) :=
  [[eD,eE,eF,eG], [eD,eE,eG,eF], [eD,eF,eE,eG], [eD,eF,eG,eE],
   [eD,eG,eE,eF], [eD,eG,eF,eE], [eE,eD,eF,eG], [eE,eD,eG,eF],
   [eE,eF,eD,eG], [eE,eF,eG,eD], [eE,eG,eD,eF], [eE,eG,eF,eD],
   [eF,eD,eE,eG], [eF,eD,eG,eE], [eF,eE,eD,eG], [eF,eE,eG,eD],
   [eF,eG,eD,eE], [eF,eG,eE,eD], [eG,eD,eE,eF], [eG,eD,eF,eE],
   [eG,eE,eD,eF], [eG,eE,eF,eD], [eG,eF,eD,eE], [eG,eF,eE,eD]]

theorem distinct4 :
    (orders4.map (fun l => price (l.map Entry.law).get 1 (strikes 12194500 fourK))).Nodup := by
  let f := fun v : ℕ => (v : ℝ) / (12194500 * (5*58)^4)
  have hf : Function.Injective f := by
    intro x y h
    unfold f at h
    exact_mod_cast (div_left_inj' (by norm_num : (12194500 * (5*58)^4 : ℝ) ≠ 0)).mp h
  have e : (orders4.map (fun l => price (l.map Entry.law).get 1 (strikes 12194500 fourK))) =
      (orders4.map (fun l => units fourK l 0 12194500)).map f := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    have hlen : ∀ b ∈ orders4, b.length = 4 := by decide +kernel
    rw [unit_price (by decide : 0 < 58) (by decide : 0 < 12194500),hlen l hl]
    unfold f
    simp
  rw [e]
  apply List.Nodup.map hf
  simp only [orders4,List.map_cons,List.map_nil,numDEFG,numDEGF,numDFEG,numDFGE,numDGEF,numDGFE,
    numEDFG,numEDGF,numEFDG,numEFGD,numEGDF,numEGFD,
    numFDEG,numFDGE,numFEDG,numFEGD,numFGDE,numFGED,
    numGDEF,numGDFE,numGEDF,numGEFD,numGFDE,numGFED]
  decide +kernel

/-- Equality between immediate and continuation numerators at unit stock.
Both use the scaling in price_units. -/
def tie {d : ℕ} (N : ℕ) (k : ℕ → ℕ) (A : Entry d) (l : List (Entry d)) (t : ℕ) :=
  ((k t * d^t - N*d^t) * (5*d)^(l.length+1)) =
    five (fun i => units k l (t+1) (N*d^t * A.row i))

theorem interior_ties :
    tie 1125 tripleK eB [eC] 1 ∧ tie 1125 tripleK eC [] 2 ∧
    tie 12194500 fourK eE [eF,eG] 1 ∧ tie 12194500 fourK eF [eG] 2 ∧
    tie 12194500 fourK eG [] 3 := by
  unfold tie
  decide +kernel

theorem AC_deficit :
    topSum 4 (cross 3 lawC lawA) - topSum 4 (cross 3 lawA lawC) = 13 / 900 := by
  rw [rank_eq (by decide : 0 < 30) (a := rowC) (b := rowA)
      (A := lawC) (B := lawA) (fun _ => rfl) (fun _ => rfl),
    rank_eq (by decide : 0 < 30) (a := rowA) (b := rowC)
      (A := lawA) (B := lawC) (fun _ => rfl) (fun _ => rfl)]
  norm_num [rank,AC_products.1,AC_products.2]

theorem AC_drops :
    rows lawA lawC (cut (837 / 900)) 1 2 = 496 / 4500 ∧
    pairAvg lawA lawC (837 / 900) (496 / 4500) 1 = 1469 / 22500 := by
  norm_num [rows,pairAvg,avg,cut,Fin.sum_univ_succ,valA,valC,rowA,rowC]
