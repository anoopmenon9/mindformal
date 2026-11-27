import MindFormal.Example.A695LearningValue.LearningMixed

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Carried A595Carried.Omission
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0)

def mixedBad (r : ℝ) : Set Ω :=
  (mixedExperiment P D s hs B hB H).ownExcursion noiseRow (fun j ↦ s j*r) (fun _ ↦ 0) H

theorem mixed_bad_measurable (r : ℝ) : MeasurableSet (mixedBad P D s hs B hB H r) :=
  (mixedExperiment P D s hs B hB H).ownExcursion_measurable (mixedNoise N P s)
    noiseRow (fun j ↦ s j*r) (isStoppingTime_const B.filtration (0 : ℝ≥0)) H
    (.of_forall fun _ ↦ by simp [mixedExperiment,episodeExperiment,EpisodeCalendar.boundary])

/-- A single standardized excursion prices every original innovation at
its own loading. Structural and activity scales need not agree. -/
theorem mixed_noise_price (hH : 0 < H) {r : ℝ} (hr : 0 < r) :
    B.μ.real (mixedBad P D s hs B hB H r) ≤
      2*(N^2+2*N : ℝ)*Real.exp (-(r^2/(2*(H : ℝ)))) := by
  have h := (mixedExperiment P D s hs B hB H).ownExcursion_probability (mixedNoise N P s)
    noiseRow (fun j ↦ s j*r) (fun j ↦ mul_pos (hs j) hr)
    (isStoppingTime_const B.filtration (0 : ℝ≥0)) H hH
    (.of_forall fun _ ↦ by simp [mixedExperiment,episodeExperiment,EpisodeCalendar.boundary])
  change B.μ.real (mixedBad P D s hs B hB H r) ≤ _ at h
  have he (j : Sources N) : (s j*r)^2/(2*(s j)^2*(H : ℝ))=r^2/(2*(H : ℝ)) := by
    field_simp [ne_of_gt (hs j),ne_of_gt (show 0 < (H : ℝ) from hH)]
  simp only [mixed_row_square,he] at h
  have hsum : (∑ j ∈ Finset.univ.filter
      (fun j : Sources N ↦ (mixedNoise N P s).matrix (noiseRow j) ≠ 0),
        2*Real.exp (-(r^2/(2*(H : ℝ))))) ≤
      ∑ _j : Sources N,2*Real.exp (-(r^2/(2*(H : ℝ)))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hh := h.trans hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul] at hh
  convert hh using 1
  ring

theorem mixed_noise_window {r : ℝ} :
    ∀ᵐ z ∂B.μ,z ∉ mixedBad P D s hs B hB H r →
      ∀ t ∈ Icc (0 : ℝ) H,∀ j,
        |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
          (noiseRow j)| ≤ s j*r := by
  filter_upwards [physicalBrownian_good_ae
    (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData] with z hz hn t ht j
  have h := (mixedExperiment P D s hs B hB H).driver_of_no_excursion noiseRow
    (fun j ↦ s j*r) hz hn (r := t) (by simpa using ht) j
  simpa only [NNReal.coe_zero,Real.toNNReal_zero,
    ((mixedExperiment P D s hs B hB H).supportHistory z).driver_zero,
    Pi.zero_apply,sub_zero] using h

theorem mixed_input (z : Ω)
    (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : 0 ≤ t) :
    ((mixedExperiment P D s hs B hB H).supportHistory z).input t=D.input t := by
  change (if (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z then
    D.input (max t 0) else 0)=D.input t
  rw [ite_eq_left hg,max_eq_left ht]

theorem mixed_activity_cap (z : Ω) {b : ℝ}
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
        (.inr (.inl i))| ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    mindActivity (((mixedExperiment P D s hs B hB H).supportHistory z).state t) i ≤
      1-P.m^2+2*b := by
  let G := (mixedExperiment P D s hs B hB H).supportHistory z
  have he := G.activity_near_targetConv i (fun u hu ↦ hnoise u hu i) t ht
  have hc := G.targetConv_le i ht.1
  rw [mixed_initial P D s hs B hB H z] at hc
  change G.targetConv i t ≤ max 0 (1-P.m^2) at hc
  rw [max_eq_right (by nlinarith [P.m_pos,P.m_lt_one] : 0 ≤ 1-P.m^2)] at hc
  linarith [(abs_le.mp he).2]

/-- The finite excursion derives the absence of native events from the
universal target ceiling. It does not prescribe a focus or action record. -/
theorem mixed_clocks (z : Ω) {b : ℝ} (hb : b < 1 / 2)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
        (.inr (.inl i))| ≤ b) {T : ℝ} (hT : T ≤ H) (c : Bool) (k : ℕ) :
    ((((mixedExperiment P D s hs B hB H).supportHistory z).native T c).search k).event=none := by
  apply native_schedule_quiet
  intro t ht _ i
  have hx := mixed_activity_cap P D s hs B hB H z hnoise ⟨ht.1,ht.2.trans hT⟩ i
  change (mind N P 1).reads.guards c
    (((mixedExperiment P D s hs B hB H).supportHistory z).realPath t) i < 0
  cases c
  · rw [action_guard]
    change mindActivity (((mixedExperiment P D s hs B hB H).supportHistory z).state t) i-3 < 0
    nlinarith [sq_nonneg P.m]
  · rw [focus_guard]
    apply lt_of_le_of_lt (min_le_right _ _)
    change mindActivity (((mixedExperiment P D s hs B hB H).supportHistory z).state t) i-2 < 0
    nlinarith [sq_nonneg P.m]

theorem mixed_pulse (z : Ω) {b : ℝ} (hb : b < 1 / 2)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
        (.inr (.inl i))| ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    ((mixedExperiment P D s hs B hB H).supportHistory z).pulse t=0 :=
  native_schedule_quiet_pulse _ (mixed_clocks P D s hs B hB H z hb hnoise ht.2 true) t

end
end MindFormal.A695LearningValue.LearningLeading
