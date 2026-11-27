import MindFormal.Tools.A617Settling.ContinuousAverages
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Continuous-time ergodic components from the constructed unit-shift components. -/
namespace MindFormal.A617Settling.FlowAverage
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {S : Type*} [MeasurableSpace S]
variable {F : ℝ≥0 → S → S} {ρ : Measure S} [IsProbabilityMeasure ρ]

theorem continuous_pointwise
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (ha : ∀ s t x, F t (F s x) = F (s+t) x) (hρ : Ergodic (F 1) ρ)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂phaseLaw F ρ, Tendsto (fun T : ℝ ↦ timeAverage F f T x) atTop
      (𝓝 (∫ y, f y ∂phaseLaw F ρ)) := by
  have hκ := A617Market.ErgodicAverage.bounded_pointwise hρ
    (occupation_measurable hm hf) hC (occupation_bound hb)
  rw [occupation_integral hm hf hb] at hκ
  have hg (x : S) : Measurable (fun t : ℝ ↦ f (F t.toNNReal x)) :=
    hf.comp ((phase_map_measurable hm).comp measurable_prodMk_right)
  have hnmeas (n : ℕ) : Measurable (fun x ↦ timeAverage F f n x) := by
    have he : (fun x ↦ timeAverage F f n x) =
        birkhoffAverage ℝ (F 1) (occupation F f) n :=
      funext fun x ↦ (average_occupation hm ha hf hb n x).symm
    rw [he]
    exact A617Market.ErgodicAverage.average_measurable hρ.measurable
      (occupation_measurable hm hf) n
  have hκreal : ∀ᵐ x ∂ρ, Tendsto (fun T : ℝ ↦ timeAverage F f T x) atTop
      (𝓝 (∫ y, f y ∂phaseLaw F ρ)) := by
    filter_upwards [hκ] with x hx
    simp_rw [average_occupation hm ha hf hb] at hx
    exact integralAverage_limit (hg x) hC (fun t ↦ hb (F t.toNNReal x)) hx
  have hn : ∀ᵐ x ∂phaseLaw F ρ, Tendsto (fun n : ℕ ↦ timeAverage F f n x) atTop
      (𝓝 (∫ y, f y ∂phaseLaw F ρ)) := by
    have hs := measurableSet_tendsto (l := (atTop : Filter ℕ))
      (𝓝 (∫ y, f y ∂phaseLaw F ρ)) hnmeas
    apply (ae_map_iff (phase_map_measurable hm).aemeasurable hs).mpr
    apply (Measure.ae_prod_iff_ae_ae (hs.preimage (phase_map_measurable hm))).mpr
    exact .of_forall fun t ↦ hκreal.mono fun x hx ↦ by
      have hh := integralAverage_shift_limit (hg x) (fun t ↦ hb (F t.toNNReal x))
        t.toNNReal.coe_nonneg hx
      have hh' := hh.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      exact hh'.congr' (.of_forall fun n ↦
        (timeAverage_shift ha f t.toNNReal (Nat.cast_nonneg n) x).symm)
  exact hn.mono fun x hx ↦ integralAverage_limit (hg x) hC
    (fun t ↦ hb (F t.toNNReal x)) hx

/-- Ergodicity of the continuous semiflow, including invariance modulo null sets. -/
def ErgodicFlow (F : ℝ≥0 → S → S) (ν : Measure S) : Prop :=
  (∀ t, MeasurePreserving (F t) ν ν) ∧
  ∀ E, MeasurableSet E → (∀ t, F t ⁻¹' E =ᵐ[ν] E) → ν E = 0 ∨ ν E = 1

theorem phaseLaw_ergodic [MeasurableSpace.CountablyGenerated S]
    (hm : Measurable (fun p : ℝ≥0 × S ↦ F p.1 p.2))
    (ha : ∀ s t x, F t (F s x) = F (s+t) x) (hρ : Ergodic (F 1) ρ) :
    ErgodicFlow F (phaseLaw F ρ) := by
  have : IsProbabilityMeasure (phaseLaw F ρ) := phaseLaw_probability hm
  refine ⟨phaseLaw_preserves hm ha hρ.toMeasurePreserving, ?_⟩
  intro E hE hInv
  let f : S → ℝ := E.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hE
  have hb (x : S) : |f x| ≤ 1 := by by_cases hx : x ∈ E <;> simp [f,hx]
  have hlim := continuous_pointwise hm ha hρ hf zero_le_one hb
  have he : ∀ᵐ x ∂phaseLaw F ρ, ∀ᵐ t : ℝ,
      f (F t.toNNReal x) = f x := by
    have hs : MeasurableSet {p : ℝ × S | f (F p.1.toNNReal p.2) = f p.2} :=
      measurableSet_eq_fun (hf.comp (phase_map_measurable hm)) (hf.comp measurable_snd)
    apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := phaseLaw F ρ)
      (p := fun (t : ℝ) (x : S) ↦ f (F t.toNNReal x) = f x) hs).mp
    exact .of_forall fun t ↦ (hInv t.toNNReal).mono fun x hx ↦ by
      change (F t.toNNReal x ∈ E) = (x ∈ E) at hx
      simp only [f, indicator_apply, hx]
  obtain ⟨x, hxlim, hxe⟩ := (hlim.and he).exists
  have hav (T : ℝ) (hT : 0 < T) : timeAverage F f T x = f x := by
    unfold timeAverage
    rw [intervalIntegral.integral_congr_ae (hxe.mono fun _ ht _ ↦ ht)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hc : f x = ∫ y, f y ∂phaseLaw F ρ :=
    tendsto_nhds_unique tendsto_const_nhds (hxlim.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ hav T hT))
  change f x = ∫ y, E.indicator (1 : S → ℝ) y ∂phaseLaw F ρ at hc
  rw [integral_indicator_one hE] at hc
  by_cases hx : x ∈ E
  · right
    have hc' : (phaseLaw F ρ E).toReal = (1 : ENNReal).toReal := by
      simpa [f, hx, measureReal_def] using hc.symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp hc'
  · left
    have hc' : (phaseLaw F ρ E).toReal = (0 : ENNReal).toReal := by
      simpa [f, hx, measureReal_def] using hc.symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp hc'

end
end MindFormal.A617Settling.FlowAverage
