/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A718AcquiredConcepts.PaidJoint
import MindFormal.Example.A699Shared.AcquiredPoolBattery
import MindFormal.Chapters.Ch07Concepts.A699Shared.SeedPrograms
import MindFormal.Chapters.Ch07Concepts.CoholdingPaidHolding

/-! CT1 forward/return acquisition and simultaneous holding of two learned wholes. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared SeedComparisons
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Coordinates 0 and 1 are the two wholes; coordinate 2 is their member.
All are unfed in the learned zero-bank formation. The member's probe feeds
only 2; the two return probes feed only their respective whole. -/
def helpingInput (v : Fin 3) : Fin 3 → ℝ := cueActivity {v} (1 / 20)

def helpingGood (v : Fin 3) : Finset (Fin 3) := Finset.univ.erase v

theorem helping_pool (v j : Fin 3) (hj : j ∈ helpingGood v) :
    heldTarget helpBank (helpingInput v) (cueActivity {v} (1 / 5)) j =
      20 / 127 - 1 / 10 := by
  have hne : j ≠ v := (Finset.mem_erase.mp hj).1
  fin_cases v <;> fin_cases j <;>
    norm_num [heldTarget, normalizedTarget, pool, helpBank, helpingInput,
      cueActivity, Fin.sum_univ_three] at *

/-- One plain-start program and one acquired entrance are shared by the three
alternative native probes. The forward probe jointly holds both wholes;
each whole's return probe reaches and retains the member. The definition
includes the actual infimum interval, full-history probability and price. -/
def AcquiredHelpingFamily (P : Parameters) : Prop :=
  ∃ (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧ ∃ (U : ℝ) (hU : 0 < U),
    0 < (H : ℝ) / 2 ∧
    helpingGood 2 = {0, 1} ∧ (2 : Fin 3) ∈ helpingGood 0 ∧
    (2 : Fin 3) ∈ helpingGood 1 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → PaidJointNative (Ω := Ω)
      (withAwareness P α hα.le) (fun _ : Unit ↦ helpProgram)
      (fun v : Fin 3 ↦ Calendar.pulseThen (cueActivity {v} U) (helpingInput v)
        (cueActivity_nonnegative _ hU.le) (fun j ↦ cueActivity_nonnegative _ (by norm_num) j)
        (singleLaunch P))
      (fun _ v ↦ poolReadSpec (helpingGood v) ∅ (singleLaunch P) H)
      (singleLaunch P + H) α ε

theorem acquired_helping_family (P : Parameters) (hrate : P.rate = 1) :
    AcquiredHelpingFamily (Ω := Ω) P := by
  obtain ⟨α, hα, H, hH, U, hU, hall⟩ := acquired_pool_battery (Ω := Ω) P hrate
    (fun _ : Unit ↦ helpProgram) helpingInput
    (fun _ ↦ cueActivity_nonnegative _ (by norm_num)) id
    (fun _ v ↦ helpingGood v) (fun _ _ ↦ ∅)
    (by
      intro _ v j hj
      rw [help_program_bank]
      change 0 < heldTarget helpBank (helpingInput v) (cueActivity {v} (1 / 5)) j
      rw [helping_pool v j hj]
      norm_num)
    (by simp)
    (by
      intro _ v j hj
      have hj' : j ∈ helpingGood v := by simpa using hj
      exact (Finset.mem_erase.mp hj').1)
  refine ⟨α, hα, H, hH, U, hU, by positivity, by decide, by decide, by decide, ?_⟩
  intro ε hε hε1
  exact paid_joint_native _ _ _ _ _ _ _ hε1 (hall ε hε hε1)

/-- The inherited C6 seed also has its own conditional and strictly positive
joint price. This is kept separate from the forward/return acquisition above. -/
def PaidSeedHolding : Prop :=
  ∀ (G : EquationGround Ω (CoholdingExample.Sources 3)) (hG : CompletedEquationGround G)
    (ε : ℝ), 0 < ε → ε < 1 →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, ∀ he : 0 < e, e ≤ e₀ →
      ∃ b : ℝ, 0 < b ∧
      let A := ConceptPreparation.helpPreparationGrid G e b
      let p := ConceptPreparation.rampPrice ConceptPreparation.helpHorizon
        ConceptPreparation.helpParameters (1 / 1000) e ConceptPreparation.helpActivity 0 (b / 2)
      let C := CoholdingExample.setting ConceptPreparation.helpHorizon 3
        ConceptPreparation.helpParameters he G hG 0 (fun _ ↦ le_rfl)
      let B := {ω | ∀ i : Fin 3,
        (1 / 50 : ℝ) ≤ ⨅ t : Icc (ConceptPreparation.helpHorizon : ℝ)
          ((ConceptPreparation.helpHorizon : ℝ) + 1 / 10),
            mindActivity ((C.actual ω).state t) i}
      MeasurableSet[G.filtration ConceptPreparation.helpHorizon] A ∧
      0 < p ∧ p ≤ G.μ.real A ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A → ω ∈ ConceptPreparation.nativeHelpBank C (1 / 1000000)) ∧
      1 - ε ≤ G.μ.real (A ∩ B) / G.μ.real A ∧
      (1 - ε) * G.μ.real A ≤ G.μ.real (A ∩ B) ∧
      p * (1 - ε) ≤ G.μ.real (A ∩ B) ∧ 0 < G.μ.real (A ∩ B)

theorem paid_seed_holding : PaidSeedHolding (Ω := Ω) := by
  intro G hG ε hε hε1
  obtain ⟨e₀, he₀, hall⟩ := ConceptPreparation.native_help_seed_joint_holding G hG hε
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax
  obtain ⟨b, hb, hp, hpA, hbank, hhold⟩ := hall e he hemax
  refine ⟨b, hb, ConceptPreparation.helpPreparationGrid_measurable G e b,
    hp, hpA, hbank, ?_, hhold, ?_, ?_⟩
  · exact (le_div_iff₀ (hp.trans_le hpA)).mpr hhold
  · have hpaidread := mul_le_mul_of_nonneg_right hpA (by linarith : 0 ≤ 1 - ε)
    exact hpaidread.trans ((le_of_eq (mul_comm _ _)).trans hhold)
  · exact (mul_pos (by linarith : 0 < 1 - ε) (hp.trans_le hpA)).trans_le hhold

end
end MindFormal.A718AcquiredConcepts
