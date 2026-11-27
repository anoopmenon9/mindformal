import MindFormal.Tools.BinaryInformation

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Page

variable {Y : Type*} [MeasurableSpace Y]

/-- The declared revealing-opportunity record statistics: a common no-reveal
record, and an observable event exclusive to the second interpretation on
its complement. This is a channel condition, not a native response oracle. -/
structure RevealingRecord (μ ν : Measure Y) (a : ℝ) where
  common : Set Y
  common_measurable : MeasurableSet common
  common_law : μ.restrict common = ν.restrict common
  common_mass : μ.real common = a
  reveal : Set Y
  reveal_measurable : MeasurableSet reveal
  wrong_reveal : μ.real reveal = 0
  right_reveal : ν.real reveal = 1 - a

theorem revealing_record_optimum (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a : ℝ}
    (h : RevealingRecord μ ν a) :
    totalVariation μ ν = 1 - a ∧
    binaryRisk μ ν (densityDecision μ ν) = a / 2 ∧
    (∀ A : Set Y, MeasurableSet A → a / 2 ≤ binaryRisk μ ν A) ∧
    binaryRisk μ ν h.reveal = a / 2 := by
  have hlower (A : Set Y) (hA : MeasurableSet A) : a / 2 ≤ binaryRisk μ ν A := by
    have he : ν.real (Aᶜ ∩ h.common) = μ.real (Aᶜ ∩ h.common) := by
      have he := congrArg (fun m : Measure Y ↦ m.real Aᶜ) h.common_law
      simpa only [Measure.real, Measure.restrict_apply hA.compl] using he.symm
    have hsplit : μ.real (A ∩ h.common) + μ.real (Aᶜ ∩ h.common) = a := by
      have hd := measureReal_inter_add_sdiff (μ := μ) (s := h.common) hA
      have hs : h.common \ A = Aᶜ ∩ h.common := by
        ext y
        simp only [mem_sdiff, mem_compl_iff, mem_inter_iff, and_comm]
      rw [inter_comm, hs, h.common_mass] at hd
      exact hd
    have hμ := measureReal_mono (μ := μ) (inter_subset_left : A ∩ h.common ⊆ A)
    have hν := measureReal_mono (μ := ν) (inter_subset_left : Aᶜ ∩ h.common ⊆ Aᶜ)
    unfold binaryRisk
    linarith
  have hatt : binaryRisk μ ν h.reveal = a / 2 := by
    have hc := probReal_add_probReal_compl (μ := ν) h.reveal_measurable
    unfold binaryRisk
    rw [h.wrong_reveal, h.right_reveal] at *
    linarith
  have ho := binary_optimum μ ν
  have heq : (1 - totalVariation μ ν) / 2 = a / 2 :=
    le_antisymm (by rw [ ← hatt]; exact ho.2 _ h.reveal_measurable)
      (by rw [ ← ho.1]; exact hlower _ (densityDecision_measurable μ ν))
  exact ⟨by linarith, ho.1.trans heq, hlower, hatt⟩

/-- Conditional multiplication is needed only on the nested no-reveal
events. No independence between native histories or trials is asserted. -/
theorem no_reveal_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (noReveal : ℕ → Set Ω) (π : ℝ)
    (hzero : μ.real (noReveal 0) = 1)
    (hnext : ∀ m, μ.real (noReveal (m + 1)) = (1 - π) * μ.real (noReveal m)) :
    ∀ m, μ.real (noReveal m) = (1 - π) ^ m := by
  intro m
  induction m with
  | zero => simpa only [pow_zero] using hzero
  | succ m ih => rw [hnext, ih, pow_succ]; ring

theorem evidence_error_iff {π ε : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hε : 0 < ε) (m : ℕ) :
    (1 / 2 : ℝ) * (1 - π) ^ m ≤ ε ↔
      Real.log (2 * ε) / Real.log (1 - π) ≤ (m : ℝ) := by
  have hb0 : 0 < 1 - π := by linarith
  have hb1 : 1 - π < 1 := by linarith
  have hlog : Real.log (1 - π) < 0 := Real.log_neg hb0 hb1
  rw [div_le_iff_of_neg hlog]
  have htwo : 0 < 2 * ε := by positivity
  have hpow : 0 < (1 - π) ^ m := pow_pos hb0 _
  have hlogpow : Real.log ((1 - π) ^ m) = (m : ℝ) * Real.log (1 - π) := Real.log_pow _ _
  constructor
  · intro h
    have hp : (1 - π) ^ m ≤ 2 * ε := by linarith
    have hl := Real.strictMonoOn_log.monotoneOn hpow htwo hp
    rw [hlogpow] at hl
    linarith
  · intro h
    have hp : Real.log ((1 - π) ^ m) ≤ Real.log (2 * ε) := by rw [hlogpow]; linarith
    have := (Real.log_le_log_iff hpow htwo).mp hp
    linarith

end
end MindFormal.A617PaperConsumers
