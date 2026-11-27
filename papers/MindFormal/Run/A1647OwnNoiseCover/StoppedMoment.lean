/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.Moment
import MindFormal.Tools.A699Shared.CutFiltration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology Function
open A699Shared BrownianFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) (floor : FloorOnly E) {G : Fin N → ℝ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} (D : ActivityNoise E G W)
  {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))

theorem actMoment_cut_measurable (r : ℝ≥0) :
    Measurable[cutFiltration hτ r] (fun ω ↦ actMoment E (τ ω + r) ω) :=
  (cut_adapted (fun t ↦ (actMoment_adapted E t).stronglyMeasurable)
    (actMoment_continuous E) hτ r).measurable

include floor D in
private theorem rounded_moment (q : ℕ) (r : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (upperTime q (τ ω) + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(mind E).activity.ν * r)) *
        (∫⁻ ω in A, ENNReal.ofReal (actMoment E (upperTime q (τ ω)) ω) ∂μ) +
      ENNReal.ofReal ((1 - Real.exp (-(mind E).activity.ν * r)) * momentStar E G) *
        μ A := by
  let S := fun k ↦ A ∩ {ω | upperIndex q (τ ω) = k}
  let v (k : ℕ) : ℝ≥0 := k / (q + 1)
  have hS (k) : MeasurableSet[ℱ (v k)] (S k) :=
    measurableSet_upperIndex_slice hτ hA q k
  have hm (k) : MeasurableSet (S k) := ℱ.le _ _ (hS k)
  have hdis : Pairwise (Disjoint on S) := by
    intro k l hkl
    exact disjoint_left.mpr fun ω h1 h2 ↦ hkl (h1.2.symm.trans h2.2)
  have hcov : (⋃ k, S k) = A := by ext ω; simp [S]
  have he (k) (u : ℝ≥0) :
      (∫⁻ ω in S k, ENNReal.ofReal (actMoment E (upperTime q (τ ω) + u) ω) ∂μ) =
        ∫⁻ ω in S k, ENNReal.ofReal (actMoment E (v k + u) ω) ∂μ := by
    apply setLIntegral_congr_fun (hm k)
    intro ω hω
    change ENNReal.ofReal (actMoment E (upperTime q (τ ω) + u) ω) =
      ENNReal.ofReal (actMoment E (v k + u) ω)
    rw [show upperTime q (τ ω) = v k by unfold upperTime v; rw [show
      upperIndex q (τ ω) = k from hω.2]]
  have he0 (k) :
      (∫⁻ ω in S k, ENNReal.ofReal (actMoment E (upperTime q (τ ω)) ω) ∂μ) =
        ∫⁻ ω in S k, ENNReal.ofReal (actMoment E (v k) ω) ∂μ := by
    simpa only [add_zero] using he k 0
  rw [← hcov, lintegral_iUnion hm hdis, lintegral_iUnion hm hdis, measure_iUnion hdis hm]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun k ↦ by
    rw [he k r, he0 k]
    exact sum_moment E floor D (v k) r (hS k)

include floor D in
private theorem stopped_moment_bounded (r K : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hK : ∀ ω ∈ A, τ ω ≤ K ∧ actMoment E 0 ω ≤ K) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(mind E).activity.ν * r)) *
        (∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ) +
      ENNReal.ofReal ((1 - Real.exp (-(mind E).activity.ν * r)) * momentStar E G) *
        μ A := by
  have hAm := hτ.measurableSpace_le _ hA
  obtain ⟨Y, hY, hbound⟩ := moment_envelope E floor D (K : ℝ) (K + 1 + r)
  have hmeas (q : ℕ) (u : ℝ≥0) :
      Measurable (fun ω ↦ ENNReal.ofReal (actMoment E (upperTime q (τ ω) + u) ω)) := by
    have hm := measurable_uncurry_of_continuous_of_measurable (actMoment_continuous E)
      (fun t ↦ (actMoment_adapted E t).mono (ℱ.le t) le_rfl)
    have hq : Measurable (fun ω ↦ upperTime q (τ ω)) :=
      (measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0) / (q + 1))).comp
        (measurable_upperIndex q hτ)
    exact (hm.comp ((hq.add_const u).prodMk measurable_id)).ennreal_ofReal
  have hlim (u : ℝ≥0) (hu : u ≤ r) : Tendsto
      (fun q ↦ ∫⁻ ω in A, ENNReal.ofReal (actMoment E (upperTime q (τ ω) + u) ω) ∂μ)
      atTop (𝓝 (∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω + u) ω) ∂μ)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun ω ↦ ENNReal.ofReal (Y ω))
      (fun q ↦ hmeas q u) _ (ne_top_of_le_ne_top hY.hasFiniteIntegral.ne
        (lintegral_mono' Measure.restrict_le_self fun ω ↦ by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _))) _
    · intro q
      rw [EventuallyLE, ae_restrict_iff' hAm]
      filter_upwards [hbound] with ω hw hω
      have hq : upperTime q (τ ω) ≤ τ ω + 1 := by
        have he : (1 : ℝ) / (q + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) q])
        exact_mod_cast (upperTime_le q (τ ω)).trans (add_le_add le_rfl he)
      exact ENNReal.ofReal_le_ofReal (hw _ (add_le_add
        (hq.trans (add_le_add (hK ω hω).1 le_rfl)) hu) (hK ω hω).2)
    · exact Eventually.of_forall fun ω ↦
        ((ENNReal.continuous_ofReal.comp (actMoment_continuous E ω)).tendsto _).comp
          ((tendsto_upperTime (τ ω)).add_const u)
  have hlim0 := hlim 0 bot_le
  simp only [add_zero] at hlim0
  exact le_of_tendsto_of_tendsto' (hlim r le_rfl)
    ((ENNReal.Tendsto.const_mul hlim0 (Or.inr ENNReal.ofReal_ne_top)).add
      tendsto_const_nhds) (fun q ↦ rounded_moment E floor D hτ q r hA)

include floor D in
/-- The native conditional second-moment inequality holds from every finite
stopping origin. The bounded proof localizes only the time and initial activity. -/
theorem stopped_moment (r : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(mind E).activity.ν * r)) *
        (∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ) +
      ENNReal.ofReal ((1 - Real.exp (-(mind E).activity.ν * r)) * momentStar E G) *
        μ A := by
  let U := fun k : ℕ ↦ A ∩ {ω | τ ω ≤ (k : ℝ≥0)} ∩ {ω | actMoment E 0 ω ≤ (k : ℝ)}
  have hU (k) : MeasurableSet[hτ.measurableSpace] (U k) := by
    have h := hτ.measurableSet_le' (k : ℝ≥0)
    simp only [WithTop.coe_le_coe] at h
    exact (hA.inter h).inter
      (hτ.le_measurableSpace_of_const_le (i := 0) (fun _ ↦ bot_le) _
        (measurableSet_le (actMoment_adapted E 0) measurable_const))
  have hmono : Monotone U := by
    intro j k h ω hω
    rcases hω with ⟨⟨hAω, hτj⟩, hXj⟩
    exact ⟨⟨hAω, hτj.trans (show (j : ℝ≥0) ≤ k by exact_mod_cast h)⟩,
      hXj.trans (show (j : ℝ) ≤ k by exact_mod_cast h)⟩
  have hcov : (⋃ k, U k) = A := by
    ext ω
    simp only [mem_iUnion, U, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨h, _⟩, _⟩ ↦ h, fun h ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge (max (τ ω : ℝ) (actMoment E 0 ω))
      exact ⟨k, ⟨h, by exact_mod_cast ((le_max_left _ _).trans hk)⟩,
        (le_max_right _ _).trans hk⟩⟩
  conv_lhs => rw [← hcov, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  apply iSup_le
  intro k
  refine (stopped_moment_bounded E floor D hτ r k (hU k) (fun ω hω ↦ ⟨hω.1.2, hω.2⟩)).trans ?_
  have hsub : U k ⊆ A := fun _ h ↦ h.1.1
  gcongr

end
end MindFormal.A1647OwnNoiseCover
