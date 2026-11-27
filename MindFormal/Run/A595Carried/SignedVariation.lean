import MindFormal.Run.FullReferenceEvent
import MindFormal.Run.ReflectedLikelihoodPath.Activity
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ReflectedLikelihoodPath
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def signedRemainder (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (t : ℝ≥0) : ℝ := G.state t c-G.driver t c

theorem signed_remainder_regular (G : PhysicalGlobalData N n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : mindFloor c=false) (H : ℝ≥0) :
    ContinuousOn (signedRemainder G c) (Icc 0 H) ∧
      BoundedVariationOn (signedRemainder G c) (Icc 0 H) := by
  let d := fun s : ℝ ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c
  have hi : IntervalIntegrable d volume 0 H :=
    physicalGlobal_drift_coordinate_integrable G c le_rfl H.coe_nonneg
  have hac := hi.absolutelyContinuousOnInterval_intervalIntegral
    (show (0:ℝ)∈uIcc (0:ℝ) H by simp)
  have hr := OwnNoiseToolkit.regularity_of_absolutelyContinuous H
    (fun t : ℝ ↦ ∫ s in (0:ℝ)..t,d s) hac
  have hv := GroupsWorld.boundedVariationOn_add_real
    (GroupsWorld.boundedVariationOn_const_real (D:=ℝ≥0) (G.state 0 c) (Icc 0 H)) hr.2
  have he : EqOn (signedRemainder G c)
      (fun t : ℝ≥0 ↦ G.state 0 c+∫ s in (0:ℝ)..(t:ℝ),d s) (Icc 0 H) := by
    intro t _
    have hh := physicalGlobal_increment G c hc le_rfl t.coe_nonneg
    simp only [Real.toNNReal_zero,Real.toNNReal_coe,G.driver_zero,Pi.zero_apply,sub_zero] at hh
    dsimp only [signedRemainder,d]
    linarith
  refine ⟨?_,?_⟩
  · exact (((continuous_apply c).comp
      (G.state.continuous.comp NNReal.continuous_coe)).sub
      ((continuous_apply c).comp G.driver.continuous)).continuousOn
  · unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hv

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

def signedCoordinate (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (t : ℝ≥0) (z : Ω) : ℝ :=
  (E.supportHistory z).state t c

theorem signed_coordinate_measurable (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) (t : ℝ≥0) : Measurable (signedCoordinate E c t) := by
  have hp := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
  have hm : Measurable (fun z ↦ (E.supportHistory z).path t) :=
    hp.mono (E.ground.filtration.le t) le_rfl
  unfold signedCoordinate
  simpa only [PhysicalGlobalData.state,PhysicalGlobalData.realPath,
    ContinuousMap.coe_mk,Real.toNNReal_coe,Function.comp_def] using
    (measurable_pi_apply c).comp (measurable_subtype_coe.comp hm)

/-- The full signed II/III coordinate has the quadratic variation of its
original constant loading. Its native drift remainder has finite variation. -/
theorem signed_coordinate_variation (E : StateExperiment Ω N n T Λ J)
    (A : ConstantInstanceNoise E.mind) (c : CoordinateIndex (Fin N) n T Λ)
    (hc : mindFloor c=false) (ha : 0<loadNormSq (A.matrix c))
    (u T : ℝ≥0) (hUT : u+T≤ E.horizon) :
    TendstoInMeasure E.ground.μ
      (BrownianFiltration.quadraticSum (fun t z ↦ signedCoordinate E c (u+t) z) T)
      atTop (fun _ ↦ loadNormSq (A.matrix c)*T) := by
  let := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian,E.ground.adapted,E.ground.joint_independent,E.ground.future_independent⟩
  have hreg : ∀ᵐ z ∂E.ground.μ,
      ContinuousOn (fun t ↦ signedCoordinate E c t z-
        loadedSum (A.matrix c) E.ground.brownian t z) (Icc 0 (u+T)) ∧
      BoundedVariationOn (fun t ↦ signedCoordinate E c t z-
        loadedSum (A.matrix c) E.ground.brownian t z) (Icc 0 (u+T)) := by
    filter_upwards [E.ownPath_constant A,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with z hn hg
    have he : EqOn (fun t ↦ signedCoordinate E c t z-
        loadedSum (A.matrix c) E.ground.brownian t z)
        (signedRemainder (E.supportHistory z) c) (Icc 0 (u+T)) := by
      intro t ht
      dsimp only [signedCoordinate,signedRemainder]
      rw [E.own_driver_eq hg,hn t (ht.2.trans hUT)]
    have hr := signed_remainder_regular (E.supportHistory z) c hc (u+T)
    refine ⟨hr.1.congr (fun t ht ↦ he ht),?_⟩
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hr.2
  exact shifted_variation hB (A.matrix c) ha (signedCoordinate E c) u T
    (signed_coordinate_measurable E c) (hreg.mono fun _ h ↦ h.1) (hreg.mono fun _ h ↦ h.2)

theorem signed_coordinate_not_constant (E : StateExperiment Ω N n T Λ J)
    (A : ConstantInstanceNoise E.mind) (c : CoordinateIndex (Fin N) n T Λ)
    (hc : mindFloor c=false) (ha : 0<loadNormSq (A.matrix c))
    (u T : ℝ≥0) (hT : 0<T) (hUT : u+T≤ E.horizon) :
    ∀ᵐ z ∂E.ground.μ,∀ χ : ℝ,¬∀ t∈Icc (0:ℝ≥0) T,
      signedCoordinate E c (u+t) z=χ := by
  exact not_constant_of_positive_qv _ T (mul_pos ha (by exact_mod_cast hT))
    (signed_coordinate_variation E A c hc ha u T hUT)

theorem signed_coordinate_not_constant_on_interval (E : StateExperiment Ω N n T Λ J)
    (A : ConstantInstanceNoise E.mind) (c : CoordinateIndex (Fin N) n T Λ)
    (hc : mindFloor c=false) (ha : 0<loadNormSq (A.matrix c))
    (u v : ℝ≥0) (huv : u<v) (hv : v≤ E.horizon) :
    ∀ᵐ z ∂E.ground.μ,∀ χ : ℝ,¬∀ t∈Icc u v,signedCoordinate E c t z=χ := by
  have hh : u+(v-u)=v := add_tsub_cancel_of_le huv.le
  filter_upwards [signed_coordinate_not_constant E A c hc ha u (v-u)
    (tsub_pos_iff_lt.mpr huv) (hh.le.trans hv)] with z hz χ he
  apply hz χ
  intro t ht
  exact he (u+t) ⟨le_add_of_nonneg_right ht.1,
    (add_le_add le_rfl ht.2).trans_eq hh⟩

/-- One full-measure set covers every interval, including intervals selected
from the observed path. The original innovations, not new probe noise, give
the positive variation. -/
theorem signed_coordinate_no_flat_intervals (E : StateExperiment Ω N n T Λ J)
    (A : ConstantInstanceNoise E.mind) (c : CoordinateIndex (Fin N) n T Λ)
    (hc : mindFloor c=false) (ha : 0<loadNormSq (A.matrix c)) :
    ∀ᵐ z ∂E.ground.μ,∀ u v : ℝ≥0,u<v → v≤ E.horizon →
      ∀ χ : ℝ,¬∀ t∈Icc u v,signedCoordinate E c t z=χ := by
  have hr (p q : ℚ) : ∀ᵐ z ∂E.ground.μ,
      (p:ℝ).toNNReal<(q:ℝ).toNNReal → (q:ℝ).toNNReal≤ E.horizon →
      ∀ χ : ℝ,¬∀ t∈Icc (p:ℝ).toNNReal (q:ℝ).toNNReal,
        signedCoordinate E c t z=χ := by
    by_cases h : (p:ℝ).toNNReal<(q:ℝ).toNNReal ∧ (q:ℝ).toNNReal≤ E.horizon
    · exact (signed_coordinate_not_constant_on_interval E A c hc ha _ _ h.1 h.2).mono
        (fun _ hz _ _ ↦ hz)
    · exact .of_forall (fun _ h₁ h₂ ↦ (h ⟨h₁,h₂⟩).elim)
  have hall : ∀ᵐ z ∂E.ground.μ,∀ p q : ℚ,
      (p:ℝ).toNNReal<(q:ℝ).toNNReal → (q:ℝ).toNNReal≤ E.horizon →
      ∀ χ : ℝ,¬∀ t∈Icc (p:ℝ).toNNReal (q:ℝ).toNNReal,
        signedCoordinate E c t z=χ :=
    ae_all_iff.mpr (fun p ↦ ae_all_iff.mpr (fun q ↦ hr p q))
  filter_upwards [hall] with z hz u v huv hv χ he
  obtain ⟨p,hup,hpv⟩ := exists_rat_btwn (show (u:ℝ)<v from huv)
  obtain ⟨q,hpq,hqv⟩ := exists_rat_btwn hpv
  have hp : 0≤ (p:ℝ) := u.coe_nonneg.trans hup.le
  have hq : 0≤ (q:ℝ) := hp.trans hpq.le
  have hup' : u≤ (p:ℝ).toNNReal := by
    change (u:ℝ)≤ ((p:ℝ).toNNReal:ℝ)
    simpa only [Real.coe_toNNReal _ hp] using hup.le
  have hpq' : (p:ℝ).toNNReal<(q:ℝ).toNNReal := by
    change ((p:ℝ).toNNReal:ℝ)<((q:ℝ).toNNReal:ℝ)
    simpa only [Real.coe_toNNReal _ hp,Real.coe_toNNReal _ hq] using hpq
  have hqv' : (q:ℝ).toNNReal≤ v := by
    change ((q:ℝ).toNNReal:ℝ)≤ (v:ℝ)
    simpa only [Real.coe_toNNReal _ hq] using hqv.le
  exact hz p q hpq' (hqv'.trans hv) χ
    (fun t ht ↦ he t ⟨hup'.trans ht.1,ht.2.trans hqv'⟩)

end
end MindFormal.A595Carried
