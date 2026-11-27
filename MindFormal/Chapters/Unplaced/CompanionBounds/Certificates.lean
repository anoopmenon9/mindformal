/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Unplaced.CompanionBounds.Histories

/-! Explicit separation of the coupled-state, stored-read and distribution
certificates. The external bit is a retained history record. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem bool_dirac_tv :
    RecordTotalVariation.tv (Measure.dirac false) (Measure.dirac true) = 1 := by
  apply le_antisymm
  · apply RecordTotalVariation.le_of_tests
    intro f hf hb
    simp only [integral_dirac]
    exact abs_le.mpr ⟨by linarith [(hb false).1, (hb true).2],
      by linarith [(hb false).2, (hb true).1]⟩
  · have hm : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := measurable_of_countable _
    have hb : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
      intro b
      cases b <;> norm_num
    simpa only [integral_dirac, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_one,
      sub_zero, zero_sub] using RecordTotalVariation.test_le
        (Measure.dirac false) (Measure.dirac true) hm hb

/-- 05.1.4: even a zero state contraction preserves an external record;
a perfectly mixing reset can kill a stored safe read immediately; and a
multistable identity chain has indefinite safe survival but fails every
global strict mixing contraction. These are concrete counterexamples. -/
@[clause "05.1" 4]
theorem result_05_1_4 :
    (∀ x y : ℝ, dist ((fun _ : ℝ ↦ 0) x) ((fun _ : ℝ ↦ 0) y) ≤ 0 * dist x y) ∧
    (∀ n : ℕ, ((fun z : ℝ × Bool ↦ (0, z.2))^[n] (0, false)).2 = false ∧
      ((fun z : ℝ × Bool ↦ (0, z.2))^[n] (0, true)).2 = true) ∧
    (let P : Kernel Bool Bool := Kernel.const Bool (Measure.dirac false)
     (∀ x y, P x = P y) ∧ storageStep P {true} 1 true = 0) ∧
    (let P : Kernel Bool Bool := Kernel.id
     (∀ n x, (storageStep P univ)^[n] 1 x = 1) ∧
       ∀ r : ℝ, r < 1 → ¬ (∀ μ ν : ProbabilityMeasure Bool,
         RecordTotalVariation.tv (historyLawStep P μ : Measure Bool)
           (historyLawStep P ν : Measure Bool) ≤
           r * RecordTotalVariation.tv (μ : Measure Bool) (ν : Measure Bool))) := by
  refine ⟨by intro x y; simp, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', Prod.snd] using ih
  · exact ⟨fun _ _ ↦ rfl, by simp [storageStep, Kernel.const_apply]⟩
  · refine ⟨?_, ?_⟩
    · intro n x
      have hi := storage_invariant (Kernel.id : Kernel Bool Bool)
        MeasurableSet.univ MeasurableSet.univ (Subset.refl _) (by intro y _; exact measure_univ)
      exact hi.1 n x (mem_univ x)
    · intro r hr hc
      have h := hc ⟨Measure.dirac false, inferInstance⟩ ⟨Measure.dirac true, inferInstance⟩
      have he : (1 : ℝ) ≤ r := by
        simpa only [historyLawStep, ProbabilityMeasure.coe_mk, Measure.id_comp,
          bool_dirac_tv, mul_one] using h
      exact (not_le_of_gt hr) he

end
end MindFormal.CompanionBounds
