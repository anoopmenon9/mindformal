import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! Consistent localized measures do not lose mass on a decreasing cause.
Each measure is absolutely continuous; the family agrees on the region its
smaller member has not yet left. No projective limit measure is built. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A family `Q K`, each absolutely continuous with respect to `μ`, agrees on
every `𝒜`-event inside the not-yet-exited region `C K` of a smaller index.
A decreasing `𝒜`-cause `F K` with `μ`-null intersection then has vanishing
mass inside the region. The bound on the regions' masses is finite. -/
theorem consistent_cause_vanishes (μ : Measure Ω) (Q : ℕ → Measure Ω)
    [∀ K, IsFiniteMeasure (Q K)] (hQ : ∀ K, Q K ≪ μ)
    (C : ℕ → Set Ω) (hCm : ∀ K, MeasurableSet (C K)) (hC : Monotone C)
    {𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    (hcons : ∀ K K', K ≤ K' → ∀ S, MeasurableSet[𝒜] S → Q K' (S ∩ C K) = Q K (S ∩ C K))
    (M : ℝ≥0∞) (hM : M ≠ ∞) (hbound : ∀ K, Q K (C K) ≤ M)
    (F : ℕ → Set Ω) (hF : ∀ K, MeasurableSet[𝒜] (F K)) (hFa : Antitone F)
    (hnull : μ (⋂ K, F K) = 0) :
    Tendsto (fun K ↦ Q K (F K ∩ C K)) atTop (𝓝 0) := by
  have hmono : Monotone (fun K ↦ Q K (C K)) := by
    intro K K' hKK'
    have h := hcons K K' hKK' univ MeasurableSet.univ
    simp only [univ_inter] at h
    calc Q K (C K) = Q K' (C K) := h.symm
      _ ≤ Q K' (C K') := measure_mono (hC hKK')
  set a := ⨆ K, Q K (C K) with ha_def
  have hat : a ≠ ∞ := ne_top_of_le_ne_top hM (iSup_le hbound)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  -- the regions' masses reach their supremum within `ε / 2`
  obtain ⟨L, hL⟩ : ∃ L, a ≤ Q L (C L) + ε / 2 := by
    by_cases ha0 : a = 0
    · exact ⟨0, by rw [ha0]; exact zero_le⟩
    · have hlt : a - ε / 2 < a := ENNReal.sub_lt_self hat ha0 hε2.ne'
      obtain ⟨L, hL⟩ := lt_iSup_iff.mp (ha_def ▸ hlt)
      exact ⟨L, (tsub_le_iff_right).mp hL.le⟩
  -- inside the smaller region the cause shrinks to a null set
  have hlim : Tendsto (fun K ↦ Q L (F K ∩ C L)) atTop (𝓝 (Q L ((⋂ K, F K) ∩ C L))) := by
    have h := tendsto_measure_iInter_atTop (μ := Q L) (s := fun K ↦ F K ∩ C L)
      (fun K ↦ ((h𝒜 _ (hF K)).inter (hCm L)).nullMeasurableSet)
      (fun K K' hKK' ↦ inter_subset_inter_left _ (hFa hKK'))
      ⟨0, measure_ne_top _ _⟩
    rwa [← iInter_inter] at h
  have hzero : Q L ((⋂ K, F K) ∩ C L) = 0 :=
    measure_mono_null inter_subset_left (hQ L hnull)
  rw [hzero] at hlim
  have hev := (ENNReal.tendsto_nhds_zero.mp hlim) (ε / 2) hε2
  filter_upwards [hev, eventually_ge_atTop L] with K hK hLK
  have hsplit : F K ∩ C K ⊆ (F K ∩ C L) ∪ (C K \ C L) := by
    intro ω ⟨hf, hc⟩
    by_cases h : ω ∈ C L
    · exact Or.inl ⟨hf, h⟩
    · exact Or.inr ⟨hc, h⟩
  have hdiff : Q K (C K \ C L) ≤ ε / 2 := by
    rw [measure_sdiff (hC hLK) (hCm L).nullMeasurableSet (measure_ne_top _ _)]
    have hcl : Q K (C L) = Q L (C L) := by
      simpa only [univ_inter] using hcons L K hLK univ MeasurableSet.univ
    rw [hcl, tsub_le_iff_right]
    calc Q K (C K) ≤ a := le_iSup (fun K ↦ Q K (C K)) K
      _ ≤ Q L (C L) + ε / 2 := hL
      _ = ε / 2 + Q L (C L) := add_comm _ _
  calc Q K (F K ∩ C K) ≤ Q K ((F K ∩ C L) ∪ (C K \ C L)) := measure_mono hsplit
    _ ≤ Q K (F K ∩ C L) + Q K (C K \ C L) := measure_union_le _ _
    _ = Q L (F K ∩ C L) + Q K (C K \ C L) := by rw [hcons L K hLK _ (hF K)]
    _ ≤ ε / 2 + ε / 2 := add_le_add hK hdiff
    _ = ε := ENNReal.add_halves ε

end
end MindFormal.A907OutputSupport
