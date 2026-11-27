import MindTag
import MindFormal.Tools.A640Standards.NoiseFloor
import MindFormal.Tools.ReflectedOU.Clock
import MindFormal.Chapters.Ch17.A640Standards.NativeEvents

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open ReflectedOU A617Market
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- A continuous version of the *selected original* Brownian source.
No independence from the target or other coordinates is introduced. -/
def sourceVersion (j : J) : ℝ≥0 → Ω → ℝ :=
  (hB.brownian j).toIsPreBrownianReal.mk

def nativeOUFloor (a : A) (j : J) (σ : ℝ) (H : ℝ≥0) : Ω → ℝ :=
  ReflectedOU.endpoint
    ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ σ
    (hB.brownian j).toIsPreBrownianReal.continuous_mk H

theorem nativeOUFloor_law (a : A) (j : J) {σ : ℝ} (hσ : 0 < σ)
    {H : ℝ≥0} (hH : 0 < H) :
    HasLaw (nativeOUFloor E a j σ H)
      (halfNormal (chi (E.observed.member a).activity.ν σ H)) μ := by
  let W := (hB.brownian j).toIsPreBrownianReal.mk
  have hm := (hB.brownian j).toIsPreBrownianReal.measurable_mk
  have hb := BrownianAbsorption.scalarBrownianFiltration
    (hB.brownian j).toIsPreBrownianReal.isBrownianReal_mk hm
  exact endpoint_hasLaw hb (ν := ⟨(E.observed.member a).activity.ν,
    (E.observed.member a).activity.ν_pos.le⟩)
    (by exact_mod_cast (E.observed.member a).activity.ν_pos) hσ
    (hB.brownian j).toIsPreBrownianReal.continuous_mk hm
    (Filter.Eventually.of_forall (fun _ _ ↦ rfl)) hH

/-- The subclass premise is the source's actual additive innovation
identity, not an OU law or a successful read. All other original rows and
all four moving parts remain arbitrary. -/
theorem nativeOUFloor_domination [Finite J] (a : A) (i : Fin (N a))
    (j : J) (σ : ℝ) (H : ℝ≥0)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω)) :
    ∀ᵐ ω ∂μ, nativeOUFloor E a j σ H ω ≤ activity E.observed a H ω i := by
  filter_upwards [native_geometry E a H,additive,(hB.brownian j).mk_ae_forall_eq]
    with ω hg hξ hw
  let G := Classical.choice hg
  let T : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
  have hd := (G.dynamics (.inr (.inl i))).linearize T (by intro s; rfl)
  rw [lower,upper] at hd
  have hn : G.noise (.inr (.inl i)) = ReflectedOU.loadedPath σ
      (hB.brownian j).toIsPreBrownianReal.continuous_mk H ω := by
    ext s
    rw [G.noise_actual,hξ _ (Real.toNNReal_le_iff_le_coe.mpr s.property.2)]
    change σ*(B j s.val.toNNReal ω-B j 0 ω) =
      σ*((hB.brownian j).toIsPreBrownianReal.mk (B j) ⟨s,s.property.1⟩ ω-
        (hB.brownian j).toIsPreBrownianReal.mk (B j) 0 ω)
    rw [hw,hw,Real.toNNReal_of_nonneg s.property.1]
    rfl
  rw [hn] at hd
  have ht : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ T s := by
    intro s _
    exact (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
        (E.observed.path a s.toNNReal ω) i).1
  have hc := zeroOU_below H.coe_nonneg
    ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ _ _ T hd ht
      ⟨H,H.coe_nonneg,le_rfl⟩
  simpa only [nativeOUFloor,ReflectedOU.endpoint,nativeCoordinate,activity,mindActivity,
    ContinuousMap.coe_mk,Real.toNNReal_coe] using hc

/-- A bounded endogenous target and an integrable entering activity give
an integrable endpoint. The other moving coordinates require no moments. -/
theorem nativeOUFloor_upper [Finite J] (a : A) (i : Fin (N a))
    (j : J) (σ : ℝ) (H : ℝ≥0)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω)) :
    ∀ᵐ ω ∂μ, 0 ≤ activity E.observed a H ω i ∧
      activity E.observed a H ω i ≤ nativeOUFloor E a j σ H ω +
        2*activity E.observed a 0 ω i+3 := by
  filter_upwards [native_geometry E a H,additive,(hB.brownian j).mk_ae_forall_eq]
    with ω hg hξ hw
  let G := Classical.choice hg
  let T : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
  have hd := (G.dynamics (.inr (.inl i))).linearize T (by intro s; rfl)
  rw [lower,upper] at hd
  have hn : G.noise (.inr (.inl i)) = ReflectedOU.loadedPath σ
      (hB.brownian j).toIsPreBrownianReal.continuous_mk H ω := by
    ext s
    rw [G.noise_actual,hξ _ (Real.toNNReal_le_iff_le_coe.mpr s.property.2)]
    change σ*(B j s.val.toNNReal ω-B j 0 ω) =
      σ*((hB.brownian j).toIsPreBrownianReal.mk (B j) ⟨s,s.property.1⟩ ω-
        (hB.brownian j).toIsPreBrownianReal.mk (B j) 0 ω)
    rw [hw,hw,Real.toNNReal_of_nonneg s.property.1]
    rfl
  rw [hn] at hd
  have ht : ∀ s ∈ Icc (0 : ℝ) H, T s ≤ 1 := by
    intro s _
    have hb := (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
        (E.observed.path a s.toNNReal ω) i).2
    exact hb.le.trans (by linarith [(E.observed.member a).drift.activity.g_pos])
  have hc := activity_below_integrable_envelope H.coe_nonneg
    ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ _ _ T hd ht
      ⟨H,H.coe_nonneg,le_rfl⟩
  constructor
  · simpa only [nativeCoordinate,activity,mindActivity,ContinuousMap.coe_mk,
      Real.toNNReal_coe] using hd.lower_bound 0 rfl ⟨H,H.coe_nonneg,le_rfl⟩
  · simpa only [nativeOUFloor,ReflectedOU.endpoint,nativeCoordinate,activity,mindActivity,
      ContinuousMap.coe_mk,Real.toNNReal_coe,Real.toNNReal_zero] using hc

theorem native_activity_moments [Finite J] (a : A) (i : Fin (N a))
    (j : J) {σ : ℝ} (hσ : 0 < σ) {H : ℝ≥0} (hH : 0 < H)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω))
    (preparation : Integrable (fun ω ↦ activity E.observed a 0 ω i) μ) :
    Integrable (fun ω ↦ activity E.observed a H ω i) μ ∧
      chi (E.observed.member a).activity.ν σ H * Real.sqrt (2/Real.pi) ≤
        ∫ ω, activity E.observed a H ω i ∂μ := by
  have hs := chi_pos (E.observed.member a).activity.ν_pos hσ
    (show (0 : ℝ) < H from hH)
  have hl := nativeOUFloor_law E a j hσ hH
  have hi := hl.integrable (halfNormal_integrable hs.le)
  have hb := nativeOUFloor_upper E a i j σ H lower upper additive
  have hX : Integrable (fun ω ↦ activity E.observed a H ω i) μ := by
    apply ((hi.add (preparation.const_mul 2)).add (integrable_const 3)).mono'
      (((activity_adapted E.observed a i H).mono (ℱ.le H)).measurable.aestronglyMeasurable)
    filter_upwards [hb] with ω hω
    simpa only [Real.norm_eq_abs,abs_of_nonneg hω.1,Pi.add_apply] using hω.2
  exact ⟨hX,dominated_halfNormal_mean hs hl hX
    (nativeOUFloor_domination E a i j σ H lower upper additive)⟩

/-- The extended expectation bound needs no integrable preparation. -/
theorem native_activity_extended_mean [Finite J] (a : A) (i : Fin (N a))
    (j : J) {σ : ℝ} (hσ : 0 < σ) {H : ℝ≥0} (hH : 0 < H)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω)) :
    ENNReal.ofReal (chi (E.observed.member a).activity.ν σ H * Real.sqrt (2/Real.pi)) ≤
      ∫⁻ ω, ENNReal.ofReal (activity E.observed a H ω i) ∂μ := by
  have hs := chi_pos (E.observed.member a).activity.ν_pos hσ
    (show (0 : ℝ) < H from hH)
  have hl := nativeOUFloor_law E a j hσ hH
  have hz : ∀ᵐ ω ∂μ, 0 ≤ nativeOUFloor E a j σ H ω := by
    apply Filter.Eventually.of_forall
    intro ω
    exact (scalarOU_dynamics H.coe_nonneg
      ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ 0
      (le_rfl : (0 : ℝ) ≤ 0)
      (ReflectedOU.loadedPath σ (hB.brownian j).toIsPreBrownianReal.continuous_mk H ω)).nonnegative
        ⟨H,H.coe_nonneg,le_rfl⟩
  rw [← halfNormal_mean hs.le,← hl.integral_eq,
    ofReal_integral_eq_lintegral_ofReal (hl.integrable (halfNormal_integrable hs.le)) hz]
  exact lintegral_mono_ae ((nativeOUFloor_domination E a i j σ H lower upper additive).mono
    (fun _ h ↦ ENNReal.ofReal_le_ofReal h))

/-- SM2.1's fixed-scale positive-time error floor on the complete moving
mind. The filtered normal variance is positive; its strict tail is paid at
every finite allowance. Calmness and preparation duration do not enter.
The endpoint law belongs only to the internally constructed lower process. -/
@[clause "19.62" 1]
theorem result_19_62_1_L641 [Finite J] (a : A) (i : Fin (N a))
    (j : J) {σ χ : ℝ} (hσ : 0 < σ) (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω)) (p : ℝ) :
    let s := chi (E.observed.member a).activity.ν σ H
    0 < s ∧ s^2=σ^2*(1-Real.exp (-2*(E.observed.member a).activity.ν*H)) /
      (2*(E.observed.member a).activity.ν) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      normalCDF (-(χ*(p+ε))/s) ≤
        μ.real {ω | p+ε < likelihood E.observed a χ H ω i} ∧
      0 < μ.real {ω | p+ε < likelihood E.observed a χ H ω i}) ∧
    ¬ (∀ᵐ ω ∂μ, likelihood E.observed a χ H ω i=p) := by
  have hs := chi_pos (E.observed.member a).activity.ν_pos hσ
    (show (0 : ℝ) < H from hH)
  have hl := nativeOUFloor_law E a j hσ hH
  have hd := nativeOUFloor_domination E a i j σ H lower upper additive
  refine ⟨hs,chi_sq (E.observed.member a).activity.ν_pos H.coe_nonneg,?_,?_⟩
  · intro ε _
    exact ⟨(dominated_halfNormal_read hs hχ hl hd).1,
      (dominated_halfNormal_read hs hχ hl hd).2.1⟩
  · exact (dominated_halfNormal_read (p := p) (ε := 0) hs hχ hl hd).2.2

/-- A calm-world guarantee containing exact event calibration is
impossible in this admitted additive subclass. This applies to any
conjunction of standards, without claiming every C2 covariance has the
same one-time obstruction. -/
@[clause "19.62" 2]
theorem result_19_62_2_L641 [Finite J] (a : A) (i : Fin (N a))
    (j : J) {σ χ : ℝ} (hσ : 0 < σ) (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H)
    (lower : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (upper : (E.normal.range a).upper (.inr (.inl i)) = none)
    (additive : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω =
        σ * (B j t ω - B j 0 ω)) (p : ℝ) (otherStandards : Prop) :
    ¬ ((∀ᵐ ω ∂μ, likelihood E.observed a χ H ω i=p) ∧ otherStandards) :=
  fun h ↦ (result_19_62_1_L641 E a i j hσ hχ hH lower upper additive p).2.2.2 h.1

/-- Increasing the deterministic read duration leaves a positive noise
scale; longer preparation does not enter this limit. -/
@[clause "19.62" 1]
theorem result_noise_limit_19_62_1_L641 (a : A) {σ : ℝ} (hσ : 0 < σ) :
    Filter.Tendsto (chi (E.observed.member a).activity.ν σ) Filter.atTop
      (nhds (σ/Real.sqrt (2*(E.observed.member a).activity.ν))) ∧
    0 < σ/Real.sqrt (2*(E.observed.member a).activity.ν) :=
  ⟨chi_tendsto (E.observed.member a).activity.ν_pos,
    div_pos hσ (Real.sqrt_pos.mpr (by linarith [(E.observed.member a).activity.ν_pos]))⟩

end
end MindFormal.A640Standards
