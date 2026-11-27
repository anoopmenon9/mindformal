import MindFormal.Chapters.Ch07Concepts.A695LearningValue.ConceptDifference
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {noise : ℝ} {hn : 0 < noise}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r1 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 1) hB}
    {r0 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn 0) hB}

def NativeCoefficients (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω) (t : ℝ) : Prop :=
  (9 / 10 : ℝ) ≤ writeGain (complete L1) 0 ω t - writeGain (complete L0) 0 ω t ∧
  (9 / 10 : ℝ) ≤ sourceBracket (complete L0) 0 ω 0 0 t ∧
  -(-(9 / 10 : ℝ)) ≤ sourceRemainder (complete L1) (complete L0) 0 ω 0 0 t ∧
  (0 ≤ writeGain (complete L1) 0 ω t ∧ writeGain (complete L1) 0 ω t ≤ 3) ∧
  (0 ≤ completeLoss (complete L1) 0 ω 0 0 t ∧ completeLoss (complete L1) 0 ω 0 0 t ≤ 3)

theorem native_coefficients (L1 : r1.Regulator) (L0 : r0.Regulator) (ω : Ω)
    (h1 : Facts L1 ω) (h0 : Facts L0 ω) {t : ℝ} (ht : t ∈ Icc 0 (1 / 8))
    (hc : LocalCoefficients (pairPath r1 r0 ω t)) : NativeCoefficients L1 L0 ω t := by
  have he1 := write_evaluations L1 ω h1.physical h1.marks ht
  have he0 := write_evaluations L0 ω h0.physical h0.marks ht
  unfold NativeCoefficients
  simp only [sourceBracket, sourceRemainder, completeLoss, he1.1, he1.2.1, he1.2.2,
    he0.1, he0.2.1, he0.2.2, linkPath, GivenCompleteHistory.state, complete_path, neg_neg]
  rcases hc with ⟨hg, hf, hu, hgp, hgm, hdp, hdm⟩
  exact ⟨hg.le, hf.le, hu.le, ⟨hgp.le, hgm.le⟩, ⟨hdp.le, hdm.le⟩⟩

/-- The horizon, event, native coefficients and comparison are all
conclusions on the two constructed continuations. -/
def LocalCheck (L1 : r1.Regulator) (L0 : r0.Regulator) : Prop :=
  ∃ H : ℝ≥0, 0 < H ∧ (H : ℝ) ≤ 1 / 8 ∧ ∃ good : Set Ω,
    MeasurableSet good ∧ 0 < μ.real good ∧ ∀ ω ∈ good,
      Facts L1 ω ∧ Facts L0 ω ∧
      (∀ t ∈ Icc (0 : ℝ) H, NativeCoefficients L1 L0 ω t) ∧
      HasDerivWithinAt (fun t ↦ difference (pairPath r1 r0 ω t)) 3 (Ici 0) 0 ∧
      lowerEndpoint H ≤ difference (pairPath r1 r0 ω H) ∧ 0 < lowerEndpoint H

set_option maxHeartbeats 800000 in
-- Resolve both dependent native continuations in the complete-state probability lemma.
theorem local_check (L1 : r1.Regulator) (L0 : r0.Regulator)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : LocalCheck L1 L0 := by
  let Q : Set Ω := {ω | Facts L1 ω ∧ Facts L0 ω}
  have hQa : ∀ᵐ ω ∂μ, ω ∈ Q := (facts_ae L1).and (facts_ae L0)
  have hz : μ Qᶜ = 0 := (measure_eq_zero_iff_ae_notMem).mpr (by
    filter_upwards [hQa] with ω hω
    exact fun hn ↦ hn hω)
  have hQ : MeasurableSet Q := (ℱ.le 0) _ (by simpa only [compl_compl] using (hnull Qᶜ hz).compl)
  obtain ⟨radius, hr, hc⟩ := coefficient_neighborhood
  let X : ℝ≥0 → Ω → State × State := fun t ω ↦ (r1.path 0 t ω, r0.path 0 t ω)
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    (r1.continuous 0 ω).prodMk (r0.continuous 0 ω)
  have hXm : ∀ t, Measurable (X t) := fun t ↦
    (((r1.adapted 0 t).mono (ℱ.le t)).measurable).prodMk
      (((r0.adapted 0 t).mono (ℱ.le t)).measurable)
  have hX0 : ∀ᵐ ω ∂μ, X 0 ω = (start 1, start 0) := by
    filter_upwards [r1.initial, r0.initial] with ω hi1 hi0
    exact congrArg₂ Prod.mk (hi1 0) (hi0 0)
  obtain ⟨H, hH, hHmax, good, hgm, hmass, hsub, htube⟩ := local_positive_event X hXc hXm
    (start 1, start 0) hX0 hr (Hmax := (1 / 8 : ℝ≥0)) (by norm_num) Q hQ hQa
  have hHmax' : (H : ℝ) ≤ 1 / 8 := by exact_mod_cast hHmax
  refine ⟨H, hH, hHmax', good, hgm, hmass, ?_⟩
  intro ω hω
  obtain ⟨h1, h0⟩ := hsub hω
  have hcoef : ∀ t ∈ Icc (0 : ℝ) H, LocalCoefficients (pairPath r1 r0 ω t) := by
    intro t ht
    exact hc _ (htube ω hω t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
  exact ⟨h1, h0, fun t ht ↦ native_coefficients L1 L0 ω h1 h0 ⟨ht.1, ht.2.trans hHmax'⟩
      (hcoef t ht), native_difference_slope L1 L0 ω h1 h0,
    native_lower_bound L1 L0 ω h1 h0 hHmax' hcoef,
    lowerEndpoint_positive (by exact_mod_cast hH) hHmax'⟩

/-- P: 10.17.7, the native negative-zeta local check of CC9.5.
H: the finite original Brownian ground and its complete filtration.
C: two native continuations of the printed fully active instance, their
strict initial substitutions, a fixed positive horizon and event with all
actual coefficient bounds for gamma=d0=.9, zeta0=-.9, M+=L+=3 and
chiW=H^2; actual write contrast 3H+o(H), and the clamped lower endpoint
.81H+O(H^2)>0. The original nonzero relation rows are coupled identically;
both II writers, all III elements, D4, IV/V, primary pulses and the
strict-past action-dependent next slot remain in the constructed runs.
No continuation, successful event, winner or coefficient bound is supplied. -/
@[clause "10.17" 7]
theorem result_10_17_7_L698 (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    InstanceAdmission (mind 1) ∧
    (∀ side : Fin 2,
      nativeData.drive (initialInput side 0) (initialMode 0) (mindValue (start side) 0) =
        (if side = 0 then 1 else 3) ∧
      rowGain nativeData (initialInput side) (start side) = (if side = 0 then 1 else 2)) ∧
    HasDerivAt lowerEndpoint (81 / 100) 0 ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 8), |lowerEndpoint t - (81 / 100) * t| ≤ (443 / 100) * t ^ 2) ∧
    ∃ r1 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) (by norm_num : (0 : ℝ) < 1) 1) hB,
      ∃ r0 : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) (by norm_num : (0 : ℝ) < 1) 0) hB,
        ∃ L1 : r1.Regulator, ∃ L0 : r0.Regulator, LocalCheck L1 L0 := by
  obtain ⟨r1, ⟨L1⟩⟩ := native_exists (by norm_num : (0 : ℝ) < 1) 1 hB hnull
  obtain ⟨r0, ⟨L0⟩⟩ := native_exists (by norm_num : (0 : ℝ) < 1) 0 hB hnull
  exact ⟨admitted (by norm_num), fun side ↦ ⟨initial_drive side, initial_gain side⟩,
    lowerEndpoint_derivative, fun _ ht ↦ lowerEndpoint_error ht,
    r1, r0, L1, L0, local_check L1 L0 hnull⟩

end
end MindFormal.A695LearningValue.Concept
