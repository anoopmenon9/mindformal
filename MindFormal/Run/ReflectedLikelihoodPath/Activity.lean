import MindFormal.Run.ChapterBundles
import MindFormal.Run.ActualWriting
import MindFormal.Run.OwnNoiseToolkit.NativeReflectionParts
import MindFormal.Tools.ReflectedLikelihoodPath.Variation
set_option linter.style.header false

/-! The named finite constant-loading comparison family, on its original
ground. No target is frozen and no native equation or variation is assumed. -/
namespace MindFormal.ReflectedLikelihoodPath
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

abbrev history (E : AdmittedExperiment Ω N n T Λ J) (ω : Ω) :=
  E.data.toPhysicalNoiseData.globalData ω

/-- Distinct physical contents use distinct original standard sources with
positive constant activity amplitudes. All other native rows remain present
through the experiment's admission; no independence from its state is assumed. -/
structure IndependentAtoms (E : AdmittedExperiment Ω N n T Λ J) (K : Type*) where
  label : K → Fin N
  distinct : Function.Injective label
  source : K → J
  source_distinct : Function.Injective source
  σ : K → ℝ
  positive : ∀ k, 0 < σ k
  loading : ∀ k j, E.constant.matrix (.inr (.inl (label k))) j =
    if j = source k then σ k else 0

variable {K : Type*} [Fintype K]

def atomSum (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, (history E ω).state t (.inr (.inl (C.label k)))

def combinedLoading (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    (j : J) : ℝ := ∑ k, E.constant.matrix (.inr (.inl (C.label k))) j

theorem combined_norm (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K) :
    loadNormSq (combinedLoading E C) = ∑ k, C.σ k ^ 2 := by
  change loadNormSq (fun j ↦ ∑ k, E.constant.matrix (.inr (.inl (C.label k))) j) = _
  simp_rw [C.loading]
  exact independent_combined_norm C.source C.source_distinct C.σ

theorem combined_norm_positive [Nonempty K] (E : AdmittedExperiment Ω N n T Λ J)
    (C : IndependentAtoms E K) : 0 < loadNormSq (combinedLoading E C) := by
  rw [combined_norm]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨Classical.ofNonempty, Finset.mem_univ _, sq_pos_of_pos (C.positive _)⟩

theorem driver_original (E : AdmittedExperiment Ω N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t c,
      (history E ω).driver t c = loadedSum (E.constant.matrix c) E.ground.brownian t ω := by
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData] with ω hω t c
  simp only [history, PhysicalNoiseData.globalData, hω, dite_true]
  rfl

theorem atomSum_measurable (E : AdmittedExperiment Ω N n T Λ J)
    (C : IndependentAtoms E K) (t : ℝ≥0) : Measurable (atomSum E C t) := by
  have hp := (physicalBrownian_adapted_stopping E.data.toPhysicalNoiseData).1 t
  have hm : Measurable (fun ω ↦ (history E ω).path t) :=
    hp.mono (E.ground.filtration.le t) le_rfl
  unfold atomSum
  apply Finset.measurable_sum
  intro k _
  simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
    ContinuousMap.coe_mk, Real.toNNReal_coe, Function.comp_def] using
    (measurable_pi_apply (.inr (.inl (C.label k)))).comp
      (measurable_subtype_coe.comp hm)

def nativeRemainder (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ≥0) : ℝ :=
  G.state t (.inr (.inl i)) - G.driver t (.inr (.inl i))

/-- The complete drift integral and the actual minimal normal floor push
have finite variation, even when the push is singular in time. -/
theorem nativeRemainder_regular (G : PhysicalGlobalData N n T Λ) (i : Fin N) (H : ℝ≥0) :
    ContinuousOn (nativeRemainder G i) (Icc 0 H) ∧
      BoundedVariationOn (nativeRemainder G i) (Icc 0 H) := by
  let c : CoordinateIndex (Fin N) n T Λ := .inr (.inl i)
  let d := fun s : ℝ ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c
  have hi : IntervalIntegrable d volume 0 H :=
    physicalGlobal_drift_coordinate_integrable G c le_rfl H.coe_nonneg
  have hac := hi.absolutelyContinuousOnInterval_intervalIntegral
    (show (0 : ℝ) ∈ uIcc (0 : ℝ) H by simp)
  have hr := OwnNoiseToolkit.regularity_of_absolutelyContinuous H
    (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, d s) hac
  have hp := OwnNoiseToolkit.native_push_boundedVariation G i H
  have hb := GroupsWorld.boundedVariationOn_add_real
    (GroupsWorld.boundedVariationOn_add_real
      (GroupsWorld.boundedVariationOn_const_real (D := ℝ≥0) (G.state 0 c) (Icc 0 H)) hr.2) hp
  have he : EqOn (nativeRemainder G i)
      (fun t : ℝ≥0 ↦ (G.state 0 c + ∫ s in (0 : ℝ)..(t : ℝ), d s) + G.push t i)
      (Icc 0 H) := by
    intro t _
    have hh := physicalGlobal_coordinate_equation G t t.coe_nonneg c
    simp only [PhysicalGlobalData.realPush, ContinuousMap.coe_mk,
      Real.toNNReal_coe] at hh
    change G.state t c - G.driver t c = (G.state 0 c + ∫ s in (0 : ℝ)..(t : ℝ), d s) +
      G.push t i
    dsimp only [d] at *
    linarith
  refine ⟨?_, ?_⟩
  · exact (((continuous_apply c).comp
      (G.state.continuous.comp NNReal.continuous_coe)).sub
      ((continuous_apply c).comp G.driver.continuous)).continuousOn
  · unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hb

theorem remainder_regular (E : AdmittedExperiment Ω N n T Λ J)
    (C : IndependentAtoms E K) (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ,
      ContinuousOn (fun t ↦ atomSum E C t ω -
        loadedSum (combinedLoading E C) E.ground.brownian t ω) (Icc 0 H) ∧
      BoundedVariationOn (fun t ↦ atomSum E C t ω -
        loadedSum (combinedLoading E C) E.ground.brownian t ω) (Icc 0 H) := by
  filter_upwards [driver_original E] with ω hω
  have he (t : ℝ≥0) : atomSum E C t ω -
      loadedSum (combinedLoading E C) E.ground.brownian t ω =
      ∑ k, nativeRemainder (history E ω) (C.label k) t := by
    simp only [atomSum, nativeRemainder, Finset.sum_sub_distrib]
    congr 1
    simp_rw [hω t]
    simp only [loadedSum, combinedLoading, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [he]
  refine ⟨?_, bv_sum Finset.univ _ _ (fun k _ ↦
    (nativeRemainder_regular (history E ω) (C.label k) H).2)⟩
  exact continuousOn_finsetSum _ (fun k _ ↦
    (nativeRemainder_regular (history E ω) (C.label k) H).1)

/-- The actual atom sum, on any translated finite interval, has bracket
(sum of squared original activity amplitudes) times interval length. -/
theorem atomSum_variation [Nonempty K] (E : AdmittedExperiment Ω N n T Λ J)
    (C : IndependentAtoms E K) (u H : ℝ≥0) :
    TendstoInMeasure E.ground.μ
      (BrownianFiltration.quadraticSum (fun t ω ↦ atomSum E C (u + t) ω) H)
      atTop (fun _ ↦ (∑ k, C.σ k ^ 2) * H) := by
  let := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent,
      E.ground.future_independent⟩
  have h := shifted_variation hB (combinedLoading E C) (combined_norm_positive E C)
    (atomSum E C) u H (atomSum_measurable E C)
    ((remainder_regular E C (u + H)).mono fun _ h ↦ h.1)
    ((remainder_regular E C (u + H)).mono fun _ h ↦ h.2)
  simpa only [combined_norm E C] using h

theorem atomSum_not_constant_on_interval [Nonempty K]
    (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    (u v : ℝ≥0) (huv : u < v) :
    ∀ᵐ ω ∂E.ground.μ, ∀ χ : ℝ, ¬ ∀ t ∈ Icc u v, atomSum E C t ω = χ := by
  have hp : 0 < (∑ k, C.σ k ^ 2) * ((v - u : ℝ≥0) : ℝ) := by
    have hs := combined_norm_positive E C
    rw [combined_norm] at hs
    exact mul_pos hs (by exact_mod_cast (tsub_pos_iff_lt.mpr huv))
  filter_upwards [not_constant_of_positive_qv
    (fun t ω ↦ atomSum E C (u + t) ω) (v - u) hp
    (atomSum_variation E C u (v - u))] with ω hω χ hc
  apply hω χ
  intro t ht
  apply hc (u + t)
  exact ⟨le_add_of_nonneg_right ht.1,
    (add_le_add le_rfl ht.2).trans_eq (add_tsub_cancel_of_le huv.le)⟩

/-- A single full-measure set excludes a constant atom sum on every interval.
Thus a path-dependent or stopped interior interval is covered whenever its
endpoints are distinct; no assumption about an interior event is needed. -/
theorem atomSum_no_flat_intervals [Nonempty K]
    (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K) :
    ∀ᵐ ω ∂E.ground.μ, ∀ u v : ℝ≥0, u < v →
      ∀ χ : ℝ, ¬ ∀ t ∈ Icc u v, atomSum E C t ω = χ := by
  have hr (p q : ℚ) : ∀ᵐ ω ∂E.ground.μ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal →
        ∀ χ : ℝ, ¬ ∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
          atomSum E C t ω = χ := by
    by_cases h : (p : ℝ).toNNReal < (q : ℝ).toNNReal
    · exact (atomSum_not_constant_on_interval E C _ _ h).mono (fun _ hω _ ↦ hω)
    · exact .of_forall (fun _ h' ↦ (h h').elim)
  have hall : ∀ᵐ ω ∂E.ground.μ, ∀ p q : ℚ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal →
        ∀ χ : ℝ, ¬ ∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
          atomSum E C t ω = χ :=
    ae_all_iff.mpr (fun p ↦ ae_all_iff.mpr (fun q ↦ hr p q))
  filter_upwards [hall] with ω hω u v huv χ hc
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn (show (u : ℝ) < v from huv)
  obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
  have hp : 0 ≤ (p : ℝ) := u.coe_nonneg.trans hup.le
  have hq : 0 ≤ (q : ℝ) := hp.trans hpq.le
  have hup' : u ≤ (p : ℝ).toNNReal := by
    change (u : ℝ) ≤ ((p : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp] using hup.le
  have hpq' : (p : ℝ).toNNReal < (q : ℝ).toNNReal := by
    change ((p : ℝ).toNNReal : ℝ) < ((q : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using hpq
  have hqv' : (q : ℝ).toNNReal ≤ v := by
    change ((q : ℝ).toNNReal : ℝ) ≤ (v : ℝ)
    simpa only [Real.coe_toNNReal _ hq] using hqv.le
  exact hω p q hpq' χ (fun t ht ↦ hc t ⟨hup'.trans ht.1, ht.2.trans hqv'⟩)

end
end MindFormal.ReflectedLikelihoodPath
