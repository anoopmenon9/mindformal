import MindFormal.Tools.A735HeldSurvival.Entire
import MindFormal.Tools.A699Shared.OUCappedMean
import MindFormal.Tools.A699Shared.StoppedCosine
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, the killed Laplace moment of the held reflected path. On every
finite horizon, stopped Itô applied to `e^{-χ t} 𝒰_χ(X_t)` on the actual
reflected OU equation gives `E[e^{-χ τ_H} 𝒰_χ(X_{τ_H})] = 1`, with `τ_H` the
capped first hit of the requirement. Reflection drops because `𝒰_χ'(0) = 0`. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open MindFormal.A699Shared
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

theorem timeIntegral_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, deriv g (s : ℝ) ∂timeMeasure) = g t - g 0 := by
  rw [StieltjesParts.setIntegral_timeMeasure_eq_interval (deriv g)
    (show (0 : ℝ≥0) ≤ t from zero_le)]
  simp only [NNReal.coe_zero]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hg.differentiable (by norm_num)).differentiableAt)
    ((hg.continuous_deriv (by norm_num)).intervalIntegrable _ _)

theorem timeIntegral_after {τ H : ℝ≥0} (hτ : τ ≤ H) (φ : ℝ≥0 → ℝ)
    (hφ : IntegrableOn φ (Ioc 0 H) timeMeasure) :
    (∫ s in Ioc 0 H, (if s ≤ τ then 0 else φ s) ∂timeMeasure) =
      (∫ s in Ioc 0 H, φ s ∂timeMeasure) - ∫ s in Ioc 0 τ, φ s ∂timeMeasure := by
  have h1 := timePrimitive_stopped H τ hτ φ H
  rw [timePrimitive, min_self, min_eq_right hτ] at h1
  have hi : IntegrableOn (fun s ↦ if s ≤ τ then φ s else 0) (Ioc 0 H) timeMeasure :=
    hφ.indicator measurableSet_Iic
  have he : (fun s ↦ if s ≤ τ then (0 : ℝ) else φ s) =
      fun s ↦ φ s - (if s ≤ τ then φ s else 0) := by
    funext s
    split_ifs <;> ring
  rw [he, integral_sub hφ hi, h1]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The held reflected path from rest: the global solution of I at held
target `T`, rate `ν`, amplitude `ς`, reflected at zero only. -/
def heldGlobal (ν : ℝ≥0) (T ς : ℝ) (B : Unit → ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  globalScalar ν T 0 (fun s ↦ ς * B () s ω) ((hc ω).const_mul ς) t

set_option maxHeartbeats 2000000 in
-- The stopped original-row equation carries dependent continuity proofs.
/-- The killed Laplace moment on every finite horizon. Takes the original
filtered Brownian source with continuous paths, a positive amplitude, a
positive Laplace parameter and a positive requirement. Stopped Itô on the
constructed path and its physical floor push gives the identity; neither a
passage law nor a martingale property is supplied. -/
theorem held_killed_laplace (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (H ν : ℝ≥0) (T : ℝ) {ς χ c : ℝ}
    (hς : ς ≠ 0) (hχ : 0 < χ) (hcpos : 0 < c) :
    let X := heldGlobal ν T ς B hc
    (∫ ω, Real.exp (-χ * cappedLevelHit X c H ω) *
      passageU ν T ς χ (X (cappedLevelHit X c H ω) ω) ∂μ) = 1 := by
  intro X
  have hν : (0 : ℝ) ≤ ν := ν.coe_nonneg
  have hXa : StronglyAdapted ℱ X := globalScalar_adapted ℱ ν T 0 _
    (fun ω ↦ (hc ω).const_mul ς) (fun t ↦ stronglyMeasurable_const.mul ((hB.adapted ()) t))
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω :=
    globalScalar_continuous ν T le_rfl _ ((hc ω).const_mul ς)
  have hX0 (ω : Ω) : X 0 ω = 0 := globalScalar_zero ν T le_rfl _ ((hc ω).const_mul ς)
  have hx (ω : Ω) := globalScalar_dynamics ν T le_rfl _ ((hc ω).const_mul ς) H
  let τ := cappedLevelHit X c H
  have hτ := isStoppingTime_cappedLevelHit hXa hXc c H
  have hτH (ω : Ω) : τ ω ≤ H := cappedLevelHit_le X c H ω
  have hτm : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t (τ ω)) ω
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B () (min t (τ ω)) ω
  have hZe : Z = stoppedProcess X (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [Z, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hWe : W = stoppedProcess (B ()) (fun ω ↦ (τ ω : WithTop ℝ≥0)) := by
    funext t ω
    simp only [W, stoppedProcess, ← WithTop.coe_min]
    rfl
  have hZa : StronglyAdapted ℱ Z := hZe ▸ hXa.stoppedProcess hXc hτ
  have hWa : StronglyAdapted ℱ W := hWe ▸ (hB.adapted ()).stoppedProcess hc hτ
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    (hXc ω).comp (continuous_id.min continuous_const)
  have hZ0 (ω : Ω) : Z 0 ω = 0 := by
    simpa only [Z, min_eq_left (show (0 : ℝ≥0) ≤ τ ω from bot_le)] using hX0 ω
  have hZrange (t : ℝ≥0) (ω : Ω) : Z t ω ∈ Icc 0 c := by
    constructor
    · exact globalScalar_nonneg ν T le_rfl _ ((hc ω).const_mul ς) _
    · change X (min t (τ ω)) ω ≤ c
      exact cappedLevelHit_before_le (hXc ω) ((hX0 ω).trans_le hcpos.le) (min_le_right _ _)
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦
    scalarCompensator H ν T 0 (fun s ↦ X s ω) (fun s ↦ ς * B () s ω) t
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ K (min t (τ ω)) ω
  have hKc (ω : Ω) : Continuous fun t ↦ K t ω :=
    scalarCompensator_continuous H ν T 0 _ _ (hXc ω) ((hc ω).const_mul ς)
  have hKfloor (ω : Ω) := scalarCompensator_floor H ν T 0 _ _
    (hXc ω) ((hc ω).const_mul ς) (hX0 ω) (hx ω)
  have hQc (ω : Ω) : Continuous fun t ↦ Q t ω :=
    (hKc ω).comp (continuous_id.min continuous_const)
  have hQfloor (ω : Ω) := floor_push_stopped (hτH ω) (fun t ↦ X t ω) (fun t ↦ K t ω)
    (hKfloor ω).2.1 (hKfloor ω).2.2
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z t ω - 0 - ς * (W t ω - B () 0 ω)
  have hAm (t : ℝ≥0) : Measurable (A t) :=
    (((hZa t).mono (ℱ.le t)).measurable.sub measurable_const).sub
      (measurable_const.mul (((hWa t).mono (ℱ.le t)).measurable.sub
        (((hB.adapted ()) 0).mono (ℱ.le 0)).measurable))
  let b : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ τ ω then ν * (T - Z t ω) else 0
  have hAK (ω : Ω) (s : ℝ≥0) :
      A s ω = timePrimitive H (fun t ↦ b t ω) s + Q s ω := by
    change A s ω = timePrimitive H (fun t ↦ if t ≤ τ ω then ν * (T - Z t ω) else 0) s + Q s ω
    rw [timePrimitive_stopped H (τ ω) (hτH ω)]
    have he : (∫ t in Ioc 0 (min s (τ ω)), ν * (T - Z t ω) ∂timeMeasure) =
        timePrimitive H (fun t ↦ ν * (T - X t ω)) (min s (τ ω)) := by
      rw [timePrimitive, min_eq_left ((min_le_right _ _).trans (hτH ω))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [Z, min_eq_left (ht.2.trans (min_le_right _ _))]
    rw [he]
    dsimp only [A, Q, K, scalarCompensator, Z, W]
    rw [min_eq_left ((min_le_right _ _).trans (hτH ω))]
    ring
  have hb (ω : Ω) : IntegrableOn (fun s ↦ b s ω) (Ioc 0 H) timeMeasure := by
    have hc' : Continuous fun s ↦ ν * (T - Z s ω) :=
      (continuous_const.sub (hZc ω)).const_mul ν
    exact (hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic
  have hQv (ω : Ω) : BoundedVariationOn (fun s ↦ Q s ω) (Icc 0 H) := by
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hQc ω).continuousOn
      (s := Icc (0 : ℝ≥0) H)
    exact (hQfloor ω).1.boundedVariationOn fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hD s hs
  have hAc (ω : Ω) : ContinuousOn (fun s ↦ A s ω) (Icc 0 H) :=
    ((timePrimitive_continuous H _ (hb ω)).continuousOn.add (hQc ω).continuousOn).congr
      (fun s _ ↦ hAK ω s)
  have hAv (ω : Ω) : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 H) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr (fun s _ ↦ hAK ω s)]
    exact boundedVariationOn_add_real (timePrimitive_boundedVariation H _ (hb ω)) (hQv ω)
  -- the timed test
  let f := passageU ν T ς χ
  have hf : ContDiff ℝ 2 f := passageU_contDiff hν hς
  let g := exponentialClock (-χ)
  have hg : ContDiff ℝ 2 g := by unfold g exponentialClock; fun_prop
  obtain ⟨Df, hDf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    (s := Icc (0 : ℝ) c)
  obtain ⟨Df', hDf'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv (by norm_num)).continuousOn (s := Icc (0 : ℝ) c)
  have hg1 (s : ℝ) (hs : 0 ≤ s) : |g s| ≤ 1 := by
    unfold g exponentialClock
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hgderiv : deriv g = fun t ↦ -χ * g t := exponentialClock_deriv (-χ)
  have hCt (s : ℝ≥0) (ω : Ω) :
      |deriv g (min s H : ℝ≥0) * f (Z s ω)| ≤ χ * |Df| + |Df'| := by
    rw [hgderiv, abs_mul, abs_mul, abs_neg, abs_of_pos hχ]
    have h1 := hg1 _ (min s H).coe_nonneg
    have h2 : |f (Z s ω)| ≤ |Df| := by
      have := hDf _ (hZrange s ω)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc χ * |g (min s H : ℝ≥0)| * |f (Z s ω)| ≤ χ * 1 * |Df| := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hχ.le) h2 (abs_nonneg _) (by positivity)
      _ ≤ χ * |Df| + |Df'| := by linarith [abs_nonneg Df']
  have hCx (s : ℝ≥0) (ω : Ω) :
      |g (min s H : ℝ≥0) * deriv f (Z s ω)| ≤ χ * |Df| + |Df'| := by
    rw [abs_mul]
    have h1 := hg1 _ (min s H).coe_nonneg
    have h2 : |deriv f (Z s ω)| ≤ |Df'| := by
      have := hDf' _ (hZrange s ω)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc |g (min s H : ℝ≥0)| * |deriv f (Z s ω)| ≤ 1 * |Df'| :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ ≤ χ * |Df| + |Df'| := by nlinarith [abs_nonneg Df, abs_nonneg Df']
  let r := stoppedScalarRow (μ := μ) H ς hτ
  have hXdec : ∀ᵐ ω ∂μ, ∀ s, Z s ω = 0 + A s ω + rowCont hB H r s ω := by
    filter_upwards [stoppedScalarRow_integral hB H ς hτ hτH] with ω hr s
    rw [hr s]
    dsimp only [A, W]
    ring
  have hp : IsStronglyPredictable ℱ Z :=
    hZa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hZc ω).continuousWithinAt
  obtain ⟨M, hMi, hM0, hi⟩ := timed_scalar_ito hB H r (fun _ ↦ 0) A Z hXdec
    measurable_const hAm (Eventually.of_forall hAc) (Eventually.of_forall hAv) hp
    (Eventually.of_forall hZc) hg hf hCt hCx
  have hcontact (ω : Ω) (hh : ∃ t ≤ H, c ≤ X t ω) : X (τ ω) ω = c :=
    cappedLevelHit_contact (hXc ω) ((hX0 ω).trans_le hcpos.le) hh
  have hid : ∀ᵐ ω ∂μ, g (τ ω) * f (X (τ ω) ω) - 1 = M ω := by
    filter_upwards [hi, stoppedScalarRow_energy_sections H ς hτ] with ω hi hene
    -- the Stieltjes part splits into the drift and the vanishing floor push
    have hgf : ContinuousOn (fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) * deriv f (Z s ω)) (Icc 0 H) := by
      have h1 : Continuous fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) := by
        unfold g exponentialClock
        fun_prop
      exact (h1.mul ((hf.continuous_deriv (by norm_num)).comp (hZc ω))).continuousOn
    have hzero : StieltjesParts.localIntegral H (fun s ↦ Q s ω)
        (fun s ↦ g (min s H : ℝ≥0) * deriv f (Z s ω)) = 0 := by
      apply floor_stieltjes_zero H _ (fun s ↦ Z s ω) _ (hQfloor ω).1 (hQc ω).continuousOn hgf
        (fun s _ ↦ (hZrange s ω).1)
      · intro s _ hs
        simp only [hs, passageU_deriv_zero hν hς, mul_zero, f]
      · exact (hQfloor ω).2
    have hsplit : StieltjesParts.localIntegral H (fun s ↦ A s ω)
        (fun s ↦ g (min s H : ℝ≥0) * deriv f (Z s ω)) =
          ∫ s in Ioc 0 H, g (min s H : ℝ≥0) * deriv f (Z s ω) * b s ω ∂timeMeasure := by
      rw [StieltjesParts.localIntegral_congr H _ (fun s _ ↦ hAK ω s),
        A605Feature.stieltjes_add H _ _ _ (timePrimitive_boundedVariation H _ (hb ω)) (hQv ω)
          (timePrimitive_continuous H _ (hb ω)).continuousOn (hQc ω).continuousOn hgf,
        localIntegral_timePrimitive H _ _ (hb ω) hgf, hzero, add_zero]
    rw [hsplit] at hi
    -- combine the three time integrals pointwise
    have hτω := hτH ω
    let φ : ℝ≥0 → ℝ := fun s ↦ deriv g (s : ℝ) * f (X (τ ω) ω)
    have hφ : IntegrableOn φ (Ioc 0 H) timeMeasure := by
      have : Continuous φ := by
        dsimp only [φ]
        rw [hgderiv]
        unfold g exponentialClock
        fun_prop
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI1 : IntegrableOn (fun s : ℝ≥0 ↦ deriv g (min s H : ℝ≥0) * f (Z s ω)) (Ioc 0 H)
        timeMeasure := by
      have : Continuous fun s : ℝ≥0 ↦ deriv g (min s H : ℝ≥0) * f (Z s ω) := by
        rw [hgderiv]
        unfold g exponentialClock
        have he : Continuous fun s : ℝ≥0 ↦ -χ * Real.exp (-χ * ((min s H : ℝ≥0) : ℝ)) := by
          fun_prop
        exact he.mul (hf.continuous.comp (hZc ω))
      exact this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hI2 : IntegrableOn (fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) * deriv f (Z s ω) * b s ω)
        (Ioc 0 H) timeMeasure := by
      have hcont : ContinuousOn (fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) * deriv f (Z s ω)) (Icc 0 H) :=
        hgf
      exact IntegrableOn.continuousOn_mul_of_subset hcont (hb ω) isCompact_Icc
        measurableSet_Ioc Ioc_subset_Icc_self
    -- the quadratic term on the actual stopped energy
    let ψ3 : ℝ≥0 → ℝ := fun s ↦ if s ≤ τ ω then
      g (min s H : ℝ≥0) * deriv (deriv f) (Z s ω) * ς ^ 2 else 0
    have hI3e : (∫ s in Ioc 0 H, g (min s H : ℝ≥0) * deriv (deriv f) (Z s ω) *
        rowEnergyDensity r (s, ω) ∂timeMeasure) = ∫ s in Ioc 0 H, ψ3 s ∂timeMeasure := by
      apply integral_congr_ae
      filter_upwards [hene] with s hs
      rw [hs]
      dsimp only [ψ3]
      split_ifs <;> ring
    have hI3 : IntegrableOn ψ3 (Ioc 0 H) timeMeasure := by
      have : Continuous fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) * deriv (deriv f) (Z s ω) * ς ^ 2 := by
        have h1 : Continuous fun s : ℝ≥0 ↦ g (min s H : ℝ≥0) := by
          unfold g exponentialClock
          fun_prop
        have h2 : Continuous (deriv (deriv f)) := by
          rw [passageU_second hν hς]
          exact (passageU_entire hν hς).shift.shift.differentiable.continuous
        exact (h1.mul (h2.comp (hZc ω))).mul continuous_const
      exact (this.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic
    rw [hI3e] at hi
    have hcomb : (∫ s in Ioc 0 H, deriv g (min s H : ℝ≥0) * f (Z s ω) ∂timeMeasure) +
        (∫ s in Ioc 0 H, g (min s H : ℝ≥0) * deriv f (Z s ω) * b s ω ∂timeMeasure) +
          (1 / 2 : ℝ) * (∫ s in Ioc 0 H, ψ3 s ∂timeMeasure) =
        ∫ s in Ioc 0 H, (if s ≤ τ ω then 0 else φ s) ∂timeMeasure := by
      have hI12 : IntegrableOn (fun s : ℝ≥0 ↦ deriv g (min s H : ℝ≥0) * f (Z s ω) +
          g (min s H : ℝ≥0) * deriv f (Z s ω) * b s ω) (Ioc 0 H) timeMeasure := hI1.add hI2
      have hJ := integral_add hI12 (hI3.const_mul (1 / 2 : ℝ))
      rw [integral_add hI1 hI2, integral_const_mul] at hJ
      rw [← hJ]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hsH : min s H = s := min_eq_left hs.2
      dsimp only [ψ3, b, φ]
      rw [hsH]
      by_cases hst : s ≤ τ ω
      · simp only [hst, ite_true]
        have he := passageU_equation (T := T) (χ := χ) hν hς (Z s ω)
        rw [hgderiv]
        change -χ * g s * f (Z s ω) + g s * deriv f (Z s ω) * (ν * (T - Z s ω)) +
          1 / 2 * (g s * deriv (deriv f) (Z s ω) * ς ^ 2) = 0
        linear_combination (g s) * he
      · simp only [hst, ite_false, mul_zero, add_zero]
        have hZs : Z s ω = X (τ ω) ω := by
          simp only [Z, min_eq_right (le_of_not_ge hst)]
        rw [hZs]
    have hafter : (∫ s in Ioc 0 H, (if s ≤ τ ω then 0 else φ s) ∂timeMeasure) =
        f (X (τ ω) ω) * (g H - g (τ ω)) := by
      rw [timeIntegral_after hτω φ hφ]
      dsimp only [φ]
      rw [integral_mul_const, integral_mul_const,
        timeIntegral_deriv (hg.of_le (by norm_num)) H,
        timeIntegral_deriv (hg.of_le (by norm_num)) (τ ω)]
      ring
    have hZH : Z H ω = X (τ ω) ω := by simp only [Z, min_eq_right hτω]
    have hg0 : g 0 = 1 := by simp [g, exponentialClock]
    rw [hZH, hZ0 ω, hg0] at hi
    have hf0 : f 0 = 1 := passageU_at_zero
    rw [hf0] at hi
    have := hcomb
    rw [hafter] at this
    linarith
  have hgτ (ω : Ω) : g (τ ω) = Real.exp (-χ * τ ω) := rfl
  have hfm : Measurable (fun ω ↦ g (τ ω) * f (X (τ ω) ω)) := by
    have h1 : Measurable fun ω ↦ g (τ ω) :=
      (by unfold g exponentialClock; fun_prop : Continuous g).measurable.comp
        (NNReal.continuous_coe.measurable.comp hτm)
    have h2 : Measurable fun ω ↦ X (τ ω) ω := by
      have hm := ((hZa H).mono (ℱ.le H)).measurable
      have he : (fun ω ↦ X (τ ω) ω) = Z H := by
        funext ω
        simp only [Z, min_eq_right (hτH ω)]
      rw [he]
      exact hm
    exact h1.mul (hf.continuous.measurable.comp h2)
  have hfi : Integrable (fun ω ↦ g (τ ω) * f (X (τ ω) ω)) μ := by
    refine (integrable_const |Df|).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hg1 _ (τ ω).coe_nonneg
    have hr : X (τ ω) ω ∈ Icc 0 c := by
      have := hZrange H ω
      simpa only [Z, min_eq_right (hτH ω)] using this
    have h2 : |f (X (τ ω) ω)| ≤ |Df| := by
      have := hDf _ hr
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc |g (τ ω)| * |f (X (τ ω) ω)| ≤ 1 * |Df| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = |Df| := one_mul _
  have he := integral_congr_ae hid
  rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, hM0] at he
  have : (∫ ω, g (τ ω) * f (X (τ ω) ω) ∂μ) = 1 := by linarith
  simpa only [hgτ] using this

end
end MindFormal.A735HeldSurvival
