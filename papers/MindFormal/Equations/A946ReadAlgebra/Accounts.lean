/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.AssembledDrift
import MindFormal.Equations.AwarenessBudget
set_option linter.style.header false

namespace MindFormal.A946ReadAlgebra
noncomputable section
open scoped BigOperators

/-- Ordered raw-input stages: baseline; sensed drive; value increment;
attention increment; lingering trace; learned incoming relations.
The two drive increments telescope even when drive is nonlinear. -/
def rawStages {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) : Fin 6 → ℝ :=
  ![0, d.drive (u i) 0 (fun _ _ ↦ 0), d.drive (u i) 0 (mindValue s i),
    d.drive (u i) (q i) (mindValue s i),
    d.drive (u i) (q i) (mindValue s i) + d.residue (mindTrace s i),
    rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i]

/-- Own-content normalized read with the stated pool floor. -/
def selfRead (ψ : InputTransform) (σ g z : ℝ) : ℝ :=
  max (ψ.ψ z / (σ + ψ.ψ z) - g) 0

/-- Five ordered support increments, with their names fixed by `rawStages`. -/
def account {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) (k : Fin 5) : ℝ :=
  selfRead d.transform d.activity.σ d.activity.g (rawStages d u q s i k.succ) -
    selfRead d.transform d.activity.σ d.activity.g (rawStages d u q s i k.castSucc)

/-- Exact charge of every competitor, including currently unaware contents. -/
def competitorCharge {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) : ℝ :=
  selfRead d.transform d.activity.σ d.activity.g (rawStages d u q s i 5) -
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i

theorem accounts_telescope {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) :
    (∑ k : Fin 5, account d u q s i k) - competitorCharge d u q s i =
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) i := by
  have hz : selfRead d.transform d.activity.σ d.activity.g 0 = 0 := by
    simp [selfRead, d.transform.zero_of_nonpos 0 le_rfl, le_of_lt d.activity.g_pos]
  simp only [account, competitorCharge, Fin.sum_univ_succ]
  norm_num [rawStages, hz]

theorem competitorCharge_nonneg {C : Type*} [Fintype C] {n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (d : MindDriftData C n T Λ)
    (u q : C → ℝ) (s : MindState C n T Λ) (i : C) :
    0 ≤ competitorCharge d u q s i := by
  classical
  let J := assembledInputs d u q s
  have hJ : ∀ j, 0 ≤ J j := fun j ↦ d.transform.nonneg _
  have hsum : J i ≤ ∑ j, J j :=
    Finset.single_le_sum (fun j _ ↦ hJ j) (Finset.mem_univ i)
  have hown : 0 < d.activity.σ + J i := add_pos_of_pos_of_nonneg d.activity.σ_pos (hJ i)
  have hd : d.activity.σ + J i ≤ pool d.activity.σ J := by dsimp [pool]; linarith
  have hdiv := div_le_div_of_nonneg_left (hJ i) hown hd
  change 0 ≤ max (J i / (d.activity.σ + J i) - d.activity.g) 0 -
    max (J i / pool d.activity.σ J - d.activity.g) 0
  exact sub_nonneg.mpr (max_le_max (sub_le_sub_right hdiv _) le_rfl)

end
end MindFormal.A946ReadAlgebra
