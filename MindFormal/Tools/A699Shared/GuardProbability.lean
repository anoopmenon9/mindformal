import MindFormal.Tools.A699Shared.FreshBounded
import MindFormal.Tools.A699Shared.ReferenceCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

def keepPrice (ν G H d : ℝ) : ℝ :=
  min 1 (2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G H)))

theorem keepPrice_nonneg (ν G H d : ℝ) : 0 ≤ keepPrice ν G H d := by
  unfold keepPrice
  positivity

theorem keepPrice_le_one (ν G H d : ℝ) : keepPrice ν G H d ≤ 1 := min_le_left _ _

/-- Conditional guard retention for a bounded, possibly state-dependent
original activity row. The entry event is known at its actual stopping
time; its probability is retained as a multiplicative factor. -/
theorem guard_failure_bound (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) {ν G d guard need : ℝ}
    (hν : 0 < ν) (hG : 0 < G) (hd : 0 < d) (hg : 0 ≤ guard)
    (x w : Ω → C(HorizonTime (H : ℝ), ℝ)) (T : Ω → ℝ → ℝ)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 ≤ G ^ 2)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (x ω) (w ω)
      (fun s ↦ ν * (T ω s - (x ω).IccExtend H.coe_nonneg s)))
    (hw : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ),
      w ω t - w ω ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H f ⟨t, t.property.1⟩ ω)
    (hT : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (H : ℝ), 0 ≤ T ω t)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτH : ∀ ω, τ ω ≤ H) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hentry : ∀ᵐ ω ∂μ, ω ∈ A → guard ≤ x ω ⟨τ ω, (τ ω).coe_nonneg, hτH ω⟩)
    (hmargin : need + d ≤ guard * Real.exp (-ν * H)) :
    μ.real {ω | ω ∈ A ∧ x ω ⟨H, H.coe_nonneg, le_rfl⟩ < need} ≤
      keepPrice ν G H d * μ.real A := by
  let E := {ω | ω ∈ A ∧ x ω ⟨H, H.coe_nonneg, le_rfl⟩ < need}
  let D := {ω | ω ∈ A ∧ ∃ t ≤ H,
    d / 2 ≤ |stoppedProcess (itoVecCont B H f)
      (fun ω ↦ (τ ω : WithTop ℝ≥0) + H) t ω -
        stoppedProcess (itoVecCont B H f) (fun ω ↦ (τ ω : WithTop ℝ≥0)) t ω|}
  have hsub : E ≤ᵐ[μ] D := by
    filter_upwards [hx, hw, hT, hentry] with ω hx hw hT he hω
    let c : HorizonTime (H : ℝ) := ⟨τ ω, (τ ω).coe_nonneg, hτH ω⟩
    let e : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
    have hct : c ≤ e := hτH ω
    have hinc (s : HorizonTime (H : ℝ)) (hs : c ≤ s) :
        stoppedProcess (itoVecCont B H f)
            (fun ω ↦ (τ ω : WithTop ℝ≥0) + H) ⟨s, s.property.1⟩ ω -
          stoppedProcess (itoVecCont B H f) (fun ω ↦ (τ ω : WithTop ℝ≥0))
            ⟨s, s.property.1⟩ ω = w ω s - w ω c := by
      have hsH : (⟨s, s.property.1⟩ : ℝ≥0) ≤ H := s.property.2
      have hle : (⟨s, s.property.1⟩ : ℝ≥0) ≤ τ ω + H := hsH.trans le_add_self
      have hge : τ ω ≤ (⟨s, s.property.1⟩ : ℝ≥0) := hs
      rw [stoppedProcess_eq_of_le (by exact_mod_cast hle),
        stoppedProcess_eq_of_ge (by exact_mod_cast hge)]
      change itoVecCont B H f ⟨s, s.property.1⟩ ω - itoVecCont B H f (τ ω) ω = _
      have hcw := hw c
      change w ω c - w ω ⟨0, le_rfl, H.coe_nonneg⟩ = itoVecCont B H f (τ ω) ω at hcw
      rw [← hw s, ← hcw]
      ring
    by_contra hn
    have hcap (s : HorizonTime (H : ℝ)) (hs : s ∈ Icc c e) : |w ω s - w ω c| ≤ d / 2 := by
      by_contra! hbad
      apply hn
      refine ⟨hω.1, ⟨s, s.property.1⟩, s.property.2, ?_⟩
      rw [hinc s hs.1]
      exact hbad.le
    have hk := guard_keeps_high H.coe_nonneg hν hd.le hg (x ω) (w ω)
      (fun s ↦ ν * (T ω s - (x ω).IccExtend H.coe_nonneg s)) (T ω) hx
      (fun s ↦ by simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val])
      c e hct (he hω.1) hmargin (fun s _ ↦ hT s) hcap
    exact (not_le_of_gt hω.2) hk
  have hraw := fresh_bounded_duration hB f hτ H hH hA hG (by positivity : 0 < d / 2) hf
  have hp : μ.real E ≤
      2 * Real.exp (-d ^ 2 / (8 * ReflectedOU.clock ν G H)) * μ.real A :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (hraw.trans (mul_le_mul_of_nonneg_right (deviation_price_le_clock hν hG hH)
        ENNReal.toReal_nonneg))
  have he : μ.real E ≤ μ.real A := measureReal_mono fun _ hω ↦ hω.1
  rw [keepPrice, min_mul_of_nonneg _ _ (show 0 ≤ μ.real A from ENNReal.toReal_nonneg), one_mul]
  exact le_min he hp

end
end MindFormal.A699Shared
