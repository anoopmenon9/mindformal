import MindFormal.Tools.A695LearningValue.Evidence
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The full finite revealing history records every marked opportunity and
its label. The label is absent exactly on the empty mark history. -/
abbrev RevealingHistory (K : ℕ) := Set (Fin K) × Option Bool

instance (K : ℕ) : MeasurableSpace (RevealingHistory K) := ⊤

instance (K : ℕ) : DiscreteMeasurableSpace (RevealingHistory K) := ⟨fun _ ↦ trivial⟩

def revealingHistory (K : ℕ) (b : Bool) (S : Set (Fin K)) : RevealingHistory K :=
  (S, if S = ∅ then none else some b)

def revealingLaw (K : ℕ) (p : unitInterval) (b : Bool) : Measure (RevealingHistory K) :=
  (setBernoulli (univ : Set (Fin K)) p).map (revealingHistory K b)

instance revealingLaw_probability (K : ℕ) (p : unitInterval) (b : Bool) :
    IsProbabilityMeasure (revealingLaw K p b) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem revealing_empty_mass (K : ℕ) (p : unitInterval) (b : Bool) :
    revealingLaw K p b {(∅, none)} = ENNReal.ofReal ((1 - (p : ℝ)) ^ K) := by
  rw [revealingLaw, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : revealingHistory K b ⁻¹' {(∅, none)} = {∅} := by
    ext S
    simp [revealingHistory, Prod.ext_iff]
  rw [hpre, setBernoulli_singleton p (empty_subset _) (finite_univ)]
  simp only [ncard_empty, pow_zero, one_mul, sdiff_empty, ncard_univ, Nat.card_fin]
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  have hc : ENNReal.ofReal (1 - (p : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    change ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  rw [hc]

def revealingReader (K : ℕ) (h : RevealingHistory K) : ℝ≥0∞ :=
  if h.2 = some true then 1 else 0

theorem revealing_optimal_error (K : ℕ) (p : unitInterval) :
    evidenceError (revealingLaw K p false) (revealingLaw K p true) (revealingReader K) =
      (1 - (p : ℝ)) ^ K / 2 := by
  have h0 : ∀ S, revealingReader K (revealingHistory K false S) = 0 := by
    intro S
    by_cases h : S = ∅ <;> simp [revealingReader, revealingHistory, h]
  have h1 : (fun S ↦ 1 - revealingReader K (revealingHistory K true S)) =
      ({∅} : Set (Set (Fin K))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext S
    by_cases h : S = ∅ <;> simp [revealingReader, revealingHistory, h]
  unfold evidenceError revealingLaw
  rw [lintegral_map Measurable.of_discrete Measurable.of_discrete,
    lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp only [h0, lintegral_zero, zero_add, h1]
  change (∫⁻ S, ({∅} : Set (Set (Fin K))).indicator (1 : Set (Fin K) → ℝ≥0∞) S
    ∂setBernoulli univ p).toReal / 2 = _
  rw [lintegral_indicator_one (measurableSet_singleton _)]
  rw [setBernoulli_singleton p (empty_subset _) finite_univ]
  simp [unitInterval.coe_toNNReal, unitInterval.symm]

theorem revealing_any_reader (K : ℕ) (p : unitInterval)
    (reader : RevealingHistory K → ℝ≥0∞) (hr : Measurable reader)
    (hreader : ∀ h, reader h ≤ 1) :
    (1 - (p : ℝ)) ^ K / 2 ≤
      evidenceError (revealingLaw K p false) (revealingLaw K p true) reader := by
  let ρ : Measure (RevealingHistory K) :=
    ENNReal.ofReal ((1 - (p : ℝ)) ^ K) • Measure.dirac (∅, none)
  have hdom (b : Bool) : ρ ≤ revealingLaw K p b := by
    dsimp [ρ]
    rw [← revealing_empty_mass K p b]
    rw [← Measure.restrict_singleton]
    exact Measure.restrict_le_self
  have h := common_measure_reader_lower _ _ ρ (hdom false) (hdom true) reader hr hreader
  simpa [ρ, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr p.2.2) K)] using h

/-- Existence of any successful reader is equivalent to the explicit
optimal error. The witness uses the revealed label, guessing false on
the common empty history. -/
theorem revealing_achieves (K : ℕ) (p : unitInterval) (ε : ℝ) :
    (∃ reader : RevealingHistory K → ℝ≥0∞,
      Measurable reader ∧ (∀ h, reader h ≤ 1) ∧
        evidenceError (revealingLaw K p false) (revealingLaw K p true) reader ≤ ε) ↔
      (1 - (p : ℝ)) ^ K / 2 ≤ ε := by
  constructor
  · rintro ⟨reader, hr, hb, he⟩
    exact (revealing_any_reader K p reader hr hb).trans he
  · intro h
    refine ⟨revealingReader K, Measurable.of_discrete, ?_, ?_⟩
    · intro h
      simp only [revealingReader]
      split_ifs <;> norm_num
    · rwa [revealing_optimal_error]

end
end MindFormal.A695LearningValue
