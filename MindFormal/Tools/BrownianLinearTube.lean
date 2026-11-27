import MindFormal.Tools.BrownianSmallBall
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
set_option linter.style.header false

/-! Translated Brownian tubes from endpoint/bridge independence, without assuming a
continuous Girsanov theorem. This file starts with linear translations on a finite horizon. -/

namespace MindFormal.BrownianTube
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The finite-horizon Brownian bridge, as a process indexed by its horizon interval. -/
def bridge (T : ℝ≥0) (t : Icc (0 : ℝ≥0) T) (ω : Ω) : ℝ :=
  B t ω - (t : ℝ≥0) / (T : ℝ) * B T ω

/-- The bridge and terminal value are jointly Gaussian, because each read is a finite
linear combination of values of the actual Brownian source. -/
theorem bridge_endpoint_gaussian (hB : IsBrownianReal B μ) (T : ℝ≥0) :
    IsGaussianProcess (Sum.elim (bridge (B := B) T) (fun _ : Unit ↦ B T)) μ := by
  classical
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro u
  cases u with
  | inl t =>
    refine ⟨{(t : ℝ≥0), T},
      { toFun := fun x ↦ x ⟨t, by simp⟩ - (t : ℝ≥0) / (T : ℝ) * x ⟨T, by simp⟩
        map_add' := by intros; dsimp; ring
        map_smul' := by intros; dsimp; ring }, ?_⟩
    intro ω
    rfl
  | inr _ =>
    refine ⟨{T}, ContinuousLinearMap.proj ⟨T, by simp⟩, ?_⟩
    intro ω
    rfl

/-- The whole bridge is independent of the endpoint, at any positive horizon. -/
theorem bridge_indep_endpoint (hB : IsBrownianReal B μ) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun ω t ↦ bridge (B := B) T t ω) (B T) μ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hi := (bridge_endpoint_gaussian hB T).indepFun_of_covariance_eq_zero
    (fun t ↦ (hB.isGaussianProcess.aemeasurable t).sub
      ((hB.isGaussianProcess.aemeasurable T).const_mul _))
    (fun _ ↦ hB.isGaussianProcess.aemeasurable T) (fun t _ ↦ ?_)
  · exact hi.comp measurable_id (measurable_pi_apply ())
  · unfold bridge
    rw [covariance_fun_sub_left (brownian_memLp_two hB t)
      ((brownian_memLp_two hB T).const_mul _) (brownian_memLp_two hB T),
      covariance_const_mul_left, hB.covariance_fun_eval, hB.covariance_fun_eval,
      min_eq_left t.2.2, min_self]
    have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
    ring

/-- The bridge as a continuous path for an everywhere-continuous realization. -/
def bridgePath (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0)
    (ω : Ω) : C(Icc (0 : ℝ≥0) T, ℝ) :=
  ⟨fun t ↦ bridge (B := B) T t ω, by
    unfold bridge
    fun_prop⟩

/-- The continuous bridge path and endpoint are independent. -/
theorem bridgePath_indep_endpoint (hB : IsBrownianReal B μ)
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (bridgePath hc T) (B T) μ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le_left
    ((IndepFun_iff_Indep _ _ _).mp (bridge_indep_endpoint hB hT))
  apply Measurable.comap_le
  let : MeasurableSpace Ω := MeasurableSpace.comap
    (fun ω t ↦ bridge (B := B) T t ω) inferInstance
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply t).comp (show Measurable
    (fun ω t ↦ bridge (B := B) T t ω) from Measurable.of_comap_le le_rfl)

/-- Every open interval has positive mass under a nondegenerate centered Gaussian. -/
theorem gaussian_Ioo_pos {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Ioo a b) := by
  apply pos_iff_ne_zero.mpr
  intro h
  have hz := gaussianReal_absolutelyContinuous' 0 hv.ne' h
  rw [Real.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz

/-- **Translated linear tube.** A Brownian path stays within any positive radius of
`a*t` on any positive finite horizon with positive probability. Endpoint/bridge
independence supplies the translation; no changed-measure theorem is assumed. -/
theorem brownian_linearTube_of_continuous (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {T : ℝ≥0} (hT : 0 < T) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ T, |B t ω - a * t| < ε} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let A := {ω | ‖bridgePath hc T ω‖ < ε / 2}
  let C := (B T) ⁻¹' Ioo (a * T - ε / 2) (a * T + ε / 2)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hratio (t : Icc (0 : ℝ≥0) T) : 0 ≤ (t : ℝ≥0) / (T : ℝ) ∧
      (t : ℝ≥0) / (T : ℝ) ≤ 1 :=
    ⟨div_nonneg (NNReal.coe_nonneg _) hTr.le,
      (div_le_one hTr).mpr (by exact_mod_cast t.2.2)⟩
  have hA : 0 < μ A := by
    apply (brownian_smallBall_of_continuous hB hm hc T (by linarith : 0 < ε / 4)).trans_le
    apply measure_mono
    intro ω hω
    have hb : ‖bridgePath hc T ω‖ ≤ 2 * ‖horizonPath B hc T ω‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      change |B t ω - (t : ℝ≥0) / (T : ℝ) * B T ω| ≤ _
      calc
        _ ≤ |B t ω| + |(t : ℝ≥0) / (T : ℝ) * B T ω| := abs_sub _ _
        _ ≤ ‖horizonPath B hc T ω‖ + ‖horizonPath B hc T ω‖ := by
          gcongr
          · exact (horizonPath B hc T ω).norm_coe_le_norm t
          · rw [abs_mul, abs_of_nonneg (hratio t).1]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hratio t).2).trans
              ((horizonPath B hc T ω).norm_coe_le_norm ⟨T, bot_le, le_rfl⟩)
        _ = _ := by ring
    exact lt_of_le_of_lt hb (by dsimp at hω; linarith)
  have hC : 0 < μ C := by
    have he := (hB.toIsPreBrownianReal.hasLaw_eval T).map_eq
    have hp := gaussian_Ioo_pos hT (by linarith : a * T - ε/2 < a*T + ε/2)
    rw [← he, Measure.map_apply (hm T) measurableSet_Ioo] at hp
    exact hp
  have hAmeas : MeasurableSet[MeasurableSpace.comap (bridgePath hc T) inferInstance] A :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.preimage
      (Measurable.of_comap_le le_rfl)
  have hCmeas : MeasurableSet[MeasurableSpace.comap (B T) inferInstance] C :=
    measurableSet_Ioo.preimage (Measurable.of_comap_le le_rfl)
  have hAC : 0 < μ (A ∩ C) := by
    rw [(bridgePath_indep_endpoint hB hc hT).meas_inter hAmeas hCmeas]
    exact ENNReal.mul_pos hA.ne' hC.ne'
  apply hAC.trans_le (measure_mono ?_)
  intro ω ⟨hωA, hωC⟩ t ht
  let t' : Icc (0 : ℝ≥0) T := ⟨t, bot_le, ht⟩
  have hb : |bridge (B := B) T t' ω| < ε / 2 :=
    ((bridgePath hc T ω).norm_coe_le_norm t').trans_lt hωA
  have he : |B T ω - a * T| < ε / 2 := by
    apply abs_lt.mpr
    change a*T-ε/2 < B T ω ∧ B T ω < a*T+ε/2 at hωC
    constructor <;> linarith [hωC.1, hωC.2]
  have heq : B t ω - a*t = bridge (B := B) T t' ω +
      (t : ℝ) / T * (B T ω - a*T) := by
    dsimp [bridge, t']
    field_simp
    ring
  rw [heq]
  apply (abs_add_le _ _).trans_lt
  have hrem : |(t : ℝ) / T * (B T ω - a*T)| ≤ |B T ω - a*T| := by
    rw [abs_mul, abs_of_nonneg (hratio t').1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hratio t').2
  linarith

/-- Linear translation for an arbitrary almost-surely continuous Brownian realization. -/
theorem brownian_linearTube (hB : IsBrownianReal B μ) {T : ℝ≥0} (hT : 0 < T)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ T, |B t ω - a * t| < ε} := by
  let D := hB.toIsPreBrownianReal.mk B
  have hp := brownian_linearTube_of_continuous hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk hT a hε
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.mk_ae_forall_eq] with ω hω h t ht
  rw [← hω t]
  exact h t ht

/-- Linear translations of all finitely many sources at once have positive tube probability.
The radii and slopes may differ; source-path independence is the ground's actual joint one. -/
theorem joint_brownian_linearTube {J : Type*} [Finite J]
    {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ)
    {T : ℝ≥0} (hT : 0 < T) (a ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    0 < μ {ω | ∀ j t, t ≤ T → |B j t ω - a j * t| < ε j} := by
  let := Fintype.ofFinite J
  let D := fun j ↦ (hB j).toIsPreBrownianReal.mk (B j)
  have hD (j) := (hB j).toIsPreBrownianReal.isBrownianReal_mk
  have hm (j) := (hB j).toIsPreBrownianReal.measurable_mk
  have hc (j) := (hB j).toIsPreBrownianReal.continuous_mk
  have hi : iIndepFun (fun j ω ↦ fun t ↦ D j t ω) μ := by
    apply hind.congr
    intro j
    filter_upwards [(hB j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  let X := fun j ↦ horizonPath (D j) (hc j) T
  let L : J → C(Icc (0 : ℝ≥0) T, ℝ) := fun j ↦ ⟨fun t ↦ a j * t, by fun_prop⟩
  have hiX : iIndepFun X μ := by
    rw [iIndepFun_iff_iIndep]
    apply iIndep_of_iIndep_of_le hi.iIndep
    intro j
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ D j t ω) inferInstance
    apply Measurable.comap_le
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply (t : ℝ≥0)).comp (show Measurable
      (fun ω t ↦ D j t ω) from Measurable.of_comap_le le_rfl)
  let A := fun j ↦ {ω | ‖X j ω - L j‖ < ε j}
  have hAm (j) : MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (A j) :=
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet.preimage
      (Measurable.of_comap_le le_rfl)
  have he (j) : A j = {ω | ∀ t ≤ T, |D j t ω - a j * t| < ε j} := by
    ext ω
    change ‖X j ω - L j‖ < ε j ↔ _
    rw [ContinuousMap.norm_lt_iff _ (hε j)]
    constructor
    · intro h t ht
      exact h ⟨t, bot_le, ht⟩
    · intro h t
      exact h t t.2.2
  have hp : 0 < μ (⋂ j, A j) := by
    rw [hiX.meas_iInter hAm]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [he]
    exact (brownian_linearTube_of_continuous (hD j) (hm j) (hc j) hT (a j) (hε j)).ne'
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.mpr fun j ↦ (hB j).mk_ae_forall_eq] with ω hω h j t ht
  have hj := Set.mem_iInter.mp h j
  rw [he] at hj
  rw [← hω j t]
  exact hj t ht

end
end MindFormal.BrownianTube
