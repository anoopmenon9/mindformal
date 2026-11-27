import MindFormal.Tools.ReflectedOU.Consequences
import MindFormal.Tools.CalibrationTransfer.LinearTube
import MindFormal.Tools.BrownianAbsorption.Realization
import MindFormal.Tools.A617Transaction.Gaussian

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory CalibrationTransfer ReflectedOU A617Market A617Transaction
open scoped NNReal ENNReal

/-- A zero-start zero-target reflected OU driven by the *same* innovation
lies below any nonnegative-target activity with the ordinary zero floor.
No independence or deterministic-target condition is used. -/
theorem zeroOU_below {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hx : NormalDynamics hH (some 0) none x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hT : ∀ s ∈ Icc 0 H, 0 ≤ T s) (t : HorizonTime H) :
    scalarOU hH ν 0 0 w t ≤ x t := by
  have hd := scalarOU_dynamics hH ν 0 (le_rfl : (0 : ℝ) ≤ 0) w
  have hu := hx.upper_absent rfl
  have hc := scalar_dissipative_upper_comparison hH
    (scalarOU hH ν 0 0 w) x w w _ _ hd hx.integrable
    (hx.lower_bound 0 rfl) ⟨hx.lower,hx.lower_mono,by
      intro s
      simpa only [hu,ContinuousMap.zero_apply,sub_zero] using hx.equation s⟩
    t (le_rfl : (0 : ℝ) ≤ 0)
    (by rw [scalarOU_initial hH ν 0 le_rfl w]; linarith [hx.lower_bound 0 rfl ⟨0,le_rfl,hH⟩])
    (by intro s _; simp)
    (by
      intro s _ hs
      simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val]
      have ht := hT s s.property
      nlinarith [ν.coe_nonneg])
  linarith

theorem ordinary_to_scalar {H : ℝ} {hH : 0 ≤ H}
    {x w : C(HorizonTime H, ℝ)} {f : ℝ → ℝ}
    (hx : NormalDynamics hH (some 0) none x w f) :
    ScalarDynamics hH x w f := by
  have hu := hx.upper_absent rfl
  have hz : hx.lower ⟨0,le_rfl,hH⟩ = 0 := by
    have he := hx.equation ⟨0,le_rfl,hH⟩
    simp only [hu,ContinuousMap.zero_apply,intervalIntegral.integral_same,sub_self,
      add_zero,sub_zero] at he
    linarith
  refine ⟨hx.integrable,⟨hx.lower,hz,hx.lower_mono,hx.lower_flat 0 rfl,?_⟩,
    hx.lower_bound 0 rfl⟩
  intro t
  simpa only [hu,ContinuousMap.zero_apply,sub_zero] using hx.equation t

/-- A rough integrable upper envelope is sufficient for the moment
statement. Bounded endogenous targets do not require any moment of W or v. -/
theorem activity_below_integrable_envelope {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hx : NormalDynamics hH (some 0) none x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (hT : ∀ s ∈ Icc 0 H, T s ≤ 1) (t : HorizonTime H) :
    x t ≤ scalarOU hH ν 0 0 w t + 2*x ⟨0,le_rfl,hH⟩ + 3 := by
  let z := scalarOU hH ν 0 0 w
  let y : C(HorizonTime H, ℝ) := z + ContinuousMap.const _ 1
  have hd := scalarOU_dynamics hH ν 0 (le_rfl : (0 : ℝ) ≤ 0) w
  obtain ⟨k,_,hkm,_,hke⟩ := hd.regulator
  have h0 := hx.lower_bound 0 rfl ⟨0,le_rfl,hH⟩
  have hz0 : z ⟨0,le_rfl,hH⟩ = 0 := scalarOU_initial hH ν 0 le_rfl w
  have hc := scalar_dissipative_upper_comparison hH x y w w _ _
    (ordinary_to_scalar hx) hd.integrable
    (fun s ↦ by change 0 ≤ z s+1; linarith [hd.nonnegative s])
    ⟨k,hkm,by
      intro s
      change z s+1=(z ⟨0,le_rfl,hH⟩+1)+_+_+k s
      rw [hke s]
      ring⟩ t (show 0 ≤ x ⟨0,le_rfl,hH⟩+1 by linarith)
    (by change x _-(z _+1) ≤ _; rw [hz0]; linarith)
    (by intro s _; simp only [sub_self,abs_zero]; linarith)
    (by
      intro s _ hs
      simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val]
      change z s+1 ≤ x s at hs
      have ht := hT s s.property
      nlinarith [ν.coe_nonneg])
  change x t-(z t+1) ≤ _ at hc
  linarith

/-- The positive normal tail is contained in the corresponding absolute
normal tail. This keeps a strict read inequality, including level zero. -/
theorem normal_tail_below_halfNormal {a : ℝ} (ha : 0 < a) (b : ℝ) :
    normalCDF (-b/a) ≤ (halfNormal a).real (Ioi b) := by
  have hv : (a^2).toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos ha))
  have hg := gaussian_above (HasLaw.id (μ := gaussianReal 0 (a^2).toNNReal)) hv b
  simp only [id_eq,zero_sub,Real.coe_toNNReal _ (sq_nonneg a),Real.sqrt_sq ha.le] at hg
  rw [← hg,halfNormal,map_measureReal_apply measurable_abs measurableSet_Ioi]
  exact measureReal_mono (fun z hz ↦ lt_of_lt_of_le hz (le_abs_self z))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Domination transfers the exact positive Gaussian price without an
actual-activity density premise. The stronger half-normal comparison is
only an internal proof device. -/
theorem dominated_halfNormal_read {X Z : Ω → ℝ} {a χ p ε : ℝ}
    (ha : 0 < a) (hχ : 0 < χ) (hZ : HasLaw Z (halfNormal a) μ)
    (domination : ∀ᵐ ω ∂μ, Z ω ≤ X ω) :
    normalCDF (-(χ*(p+ε))/a) ≤ μ.real {ω | p+ε < X ω/χ} ∧
      0 < μ.real {ω | p+ε < X ω/χ} ∧
      ¬ (∀ᵐ ω ∂μ, X ω/χ=p) := by
  have hs : ∀ᵐ ω ∂μ, ω ∈ Z ⁻¹' Ioi (χ*(p+ε)) →
      ω ∈ {ω | p+ε < X ω/χ} := by
    filter_upwards [domination] with ω hω hz
    exact (lt_div_iff₀ hχ).mpr (by simpa only [mul_comm] using lt_of_lt_of_le hz hω)
  have hm : μ.real (Z ⁻¹' Ioi (χ*(p+ε))) ≤ μ.real {ω | p+ε < X ω/χ} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  have hl : normalCDF (-(χ*(p+ε))/a) ≤ μ.real {ω | p+ε < X ω/χ} := by
    calc
      _ ≤ (halfNormal a).real (Ioi (χ*(p+ε))) := normal_tail_below_halfNormal ha _
      _ = μ.real (Z ⁻¹' Ioi (χ*(p+ε))) := (hZ.measureReal_eq measurableSet_Ioi).symm
      _ ≤ _ := hm
  refine ⟨hl,(normalCDF_pos _).trans_le hl,?_⟩
  intro hc
  have hs0 : ∀ᵐ ω ∂μ, ω ∈ Z ⁻¹' Ioi (χ*p) → False := by
    filter_upwards [domination,hc] with ω hd he hz
    have hx : X ω = p*χ := (div_eq_iff hχ.ne').mp he
    change χ*p < Z ω at hz
    nlinarith
  have hz0 : μ (Z ⁻¹' Ioi (χ*p)) = 0 := by
    simpa only [imp_false,not_not,Set.ofPred_mem_eq] using (ae_iff.mp hs0)
  have hz : μ.real (Z ⁻¹' Ioi (χ*p)) = 0 := by
    rw [measureReal_def,hz0,ENNReal.toReal_zero]
  have hb := normal_tail_below_halfNormal ha (χ*p)
  have heq : μ.real (Z ⁻¹' Ioi (χ*p)) = (halfNormal a).real (Ioi (χ*p)) :=
    hZ.measureReal_eq measurableSet_Ioi
  rw [← heq,hz] at hb
  exact (not_le_of_gt (normalCDF_pos _)) hb

omit [IsProbabilityMeasure μ] in
/-- The expectation statement keeps its integrability hold explicit;
the nonnegative extended-expectation version follows by lintegral monotonicity. -/
theorem dominated_halfNormal_mean {X Z : Ω → ℝ} {a : ℝ}
    (ha : 0 < a) (hZ : HasLaw Z (halfNormal a) μ)
    (hX : Integrable X μ) (domination : ∀ᵐ ω ∂μ, Z ω ≤ X ω) :
    a*Real.sqrt (2/Real.pi) ≤ ∫ ω, X ω ∂μ := by
  have hi := hZ.integrable (halfNormal_integrable ha.le)
  calc
    _ = ∫ ω, Z ω ∂μ := (hZ.integral_eq.trans (halfNormal_mean ha.le)).symm
    _ ≤ _ := integral_mono_ae hi hX domination

end
end MindFormal.A640Standards
