import MindFormal.Tools.BrownianRestart
import MindFormal.Tools.LoadedBrownian
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
set_option linter.style.header false

/-! Positivity of centered Brownian tubes. The proof uses two independent copies and
separability of continuous path space; it needs no killed heat kernel or support premise. -/
namespace MindFormal.BrownianTube
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Pulling a Brownian process back by a measure-preserving map preserves its law and
almost-sure path continuity. -/
theorem brownian_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) {f : Ω' → Ω} (hf : MeasurePreserving f ν μ) :
    IsBrownianReal (fun t ω ↦ B t (f ω)) ν := by
  refine ⟨⟨fun I ↦ (hB.hasLaw I).comp hf.hasLaw⟩, hf.quasiMeasurePreserving.ae hB.cont⟩

/-- A continuous realization as a random element of the compact-horizon path space. -/
def horizonPath {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) (ω : Ω) :
    C(Set.Icc (0 : ℝ≥0) T, ℝ) :=
  ⟨fun t ↦ B t ω, (hc ω).comp continuous_subtype_val⟩

theorem measurable_horizonPath {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (T : ℝ≥0) :
    Measurable (horizonPath B hc T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ hm t

/-- Equality of product-coordinate path laws implies equality of the continuous-path laws.
There is no assertion that the continuous paths form a measurable subset of the full product. -/
theorem map_horizonPath_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω' → ℝ}
    (hmB : ∀ t, Measurable (B t)) (hmD : ∀ t, Measurable (D t))
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) (hcD : ∀ ω, Continuous (fun t ↦ D t ω))
    (hlaw : μ.map (fun ω t ↦ B t ω) = ν.map (fun ω t ↦ D t ω)) (T : ℝ≥0) :
    μ.map (horizonPath B hcB T) = ν.map (horizonPath D hcD T) := by
  let E : Type := Set.Icc (0 : ℝ≥0) T
  have he : (inferInstance : MeasurableSpace C(E, ℝ)) =
      MeasurableSpace.comap (fun f : C(E, ℝ) ↦ (f : E → ℝ)) inferInstance := by
    change borel C(E, ℝ) = _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  ext A hA
  change @MeasurableSet C(E, ℝ) _ A at hA
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun f : C(E, ℝ) ↦ (f : E → ℝ)) inferInstance] A := he ▸ hA
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA'
  have hr : Measurable (fun f : ℝ≥0 → ℝ ↦ fun t : E ↦ f t) := by fun_prop
  have h := congrArg (fun ρ : Measure (ℝ≥0 → ℝ) ↦ ρ.map (fun f ↦ fun t : E ↦ f t)) hlaw
  rw [Measure.map_map hr (Measurable.of_eval hmB),
    Measure.map_map hr (Measurable.of_eval hmD)] at h
  rw [Measure.map_apply (measurable_horizonPath hmB hcB T)
      (hS.preimage (Measurable.of_eval ContinuousMap.measurable_eval)),
    Measure.map_apply (measurable_horizonPath hmD hcD T)
      (hS.preimage (Measurable.of_eval ContinuousMap.measurable_eval))]
  have hs := congrArg (fun ρ : Measure (E → ℝ) ↦ ρ S) h
  rw [Measure.map_apply (hr.comp (Measurable.of_eval hmB)) hS,
    Measure.map_apply (hr.comp (Measurable.of_eval hmD)) hS] at hs
  convert hs using 1 <;> congr 1

/-- Every positive-radius centered tube on a finite horizon has positive Brownian probability,
first for a measurable realization continuous on every sample. -/
theorem brownian_smallBall_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ‖horizonPath B hc T ω‖ < ε} := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let ν := μ.map (horizonPath B hc T)
  have hpath := measurable_horizonPath hm hc T
  have : IsProbabilityMeasure ν := inferInstance
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := ν) (by exact NeZero.ne ν)
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  let r := ε / (3*c)
  have hr : 0 < r := div_pos hε (by positivity)
  have hball : 0 < ν (Metric.ball x r) :=
    ((Measure.mem_support_iff_forall x).mp hx) _ (Metric.ball_mem_nhds x hr)
  let P : Measure (Fin 2 → Ω) := Measure.pi (fun _ ↦ μ)
  let W : Fin 2 → ℝ≥0 → (Fin 2 → Ω) → ℝ := fun j t ω ↦ B t (ω j)
  have hW (j : Fin 2) : IsBrownianReal (W j) P :=
    brownian_comp_measurePreserving hB (measurePreserving_eval (fun _ : Fin 2 ↦ μ) j)
  have hWi : iIndepFun (fun j ω ↦ fun t ↦ W j t ω) P :=
    iIndepFun_pi (fun _ ↦ (Measurable.of_eval hm).aemeasurable)
  let a : Fin 2 → ℝ := ![1, -1]
  have ha : loadNormSq a = 2 := by norm_num [loadNormSq, a, Fin.sum_univ_two]
  have hD := loaded_isBrownianReal hW hWi a (by rw [ha]; norm_num)
  let D : ℝ≥0 → (Fin 2 → Ω) → ℝ := fun t ω ↦ c * (B t (ω 0) - B t (ω 1))
  have hDe : (fun t ω ↦ (Real.sqrt (loadNormSq a))⁻¹ * loadedSum a W t ω) = D := by
    funext t ω
    simp [D, c, ha, loadedSum, a, W, Fin.sum_univ_two, sub_eq_add_neg]
  rw [hDe] at hD
  have hmD (t) : Measurable (D t) := by
    exact (((hm t).comp (measurable_pi_apply 0)).sub
      ((hm t).comp (measurable_pi_apply 1))).const_mul c
  have hcD (ω) : Continuous (fun t ↦ D t ω) :=
    ((hc (ω 0)).sub (hc (ω 1))).const_mul c
  have hlaw : P.map (horizonPath D hcD T) = ν := by
    apply map_horizonPath_eq hmD hm hcD hc
    rw [hD.toIsPreBrownianReal.hasLaw_gaussianLimit (Measurable.of_eval hmD).aemeasurable |>.map_eq,
      hB.toIsPreBrownianReal.hasLaw_gaussianLimit (Measurable.of_eval hm).aemeasurable |>.map_eq]
  let A := (horizonPath B hc T) ⁻¹' Metric.ball x r
  have hA : MeasurableSet A := hpath Metric.isOpen_ball.measurableSet
  have hpA : 0 < μ A := by
    simpa only [ν, Measure.map_apply hpath Metric.isOpen_ball.measurableSet] using hball
  have hpos : 0 < P (Set.univ.pi (fun _ : Fin 2 ↦ A)) := by
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hpA.ne')
  have hsub : Set.univ.pi (fun _ : Fin 2 ↦ A) ⊆
      {ω | ‖horizonPath D hcD T ω‖ < ε} := by
    intro ω hω
    have h0 : dist (horizonPath B hc T (ω 0)) x < r := hω 0 (Set.mem_univ _)
    have h1 : dist (horizonPath B hc T (ω 1)) x < r := hω 1 (Set.mem_univ _)
    have he : horizonPath D hcD T ω =
        c • (horizonPath B hc T (ω 0) - horizonPath B hc T (ω 1)) := by ext t; rfl
    rw [Set.mem_ofPred_eq, he, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos,
      ← dist_eq_norm]
    have ht := dist_triangle (horizonPath B hc T (ω 0)) x (horizonPath B hc T (ω 1))
    rw [dist_comm x] at ht
    have hh : c * (2*r) < ε := by
      dsimp [r]
      field_simp
      nlinarith
    exact (mul_lt_mul_of_pos_left (lt_of_le_of_lt ht (add_lt_add h0 h1)) hcpos).trans
      (by simpa only [two_mul] using hh)
  have hp := hpos.trans_le (measure_mono hsub)
  have hmset : MeasurableSet {f : C(Set.Icc (0 : ℝ≥0) T, ℝ) | ‖f‖ < ε} :=
    isOpen_lt continuous_norm continuous_const |>.measurableSet
  change 0 < P ((horizonPath D hcD T) ⁻¹' {f | ‖f‖ < ε}) at hp
  rw [← Measure.map_apply (measurable_horizonPath hmD hcD T) hmset, hlaw] at hp
  simp only [ν, Measure.map_apply hpath hmset] at hp
  convert hp using 1
  congr 1

/-- A Brownian realization with only almost-sure continuity has positive chance to remain
in every centered tube of positive radius, for any finite horizon. -/
theorem brownian_smallBall {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | ∀ t ≤ T, |B t ω| < ε} := by
  let D := hB.toIsPreBrownianReal.mk B
  have hD := hB.toIsPreBrownianReal.isBrownianReal_mk
  have hm := hB.toIsPreBrownianReal.measurable_mk
  have hc := hB.toIsPreBrownianReal.continuous_mk
  have hp := brownian_smallBall_of_continuous hD hm hc T hε
  apply hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hB.mk_ae_forall_eq] with ω hω
  intro hn t ht
  have he := (horizonPath D hc T ω).norm_coe_le_norm ⟨t, bot_le, ht⟩
  change ‖D t ω‖ ≤ _ at he
  have hnorm : |D t ω| < ε := he.trans_lt hn
  simpa only [D, hω] using hnorm

/-- The centered tube for every source simultaneously has positive probability. Radius may
differ by source; no restriction on the ratio of horizon to radius is needed. -/
theorem joint_brownian_smallBall {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ)
    (T : ℝ≥0) (ε : J → ℝ) (hε : ∀ j, 0 < ε j) :
    0 < μ {ω | ∀ j t, t ≤ T → |B j t ω| < ε j} := by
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
  let A := fun j ↦ {ω | ‖X j ω‖ < ε j}
  have hAm (j) : MeasurableSet[MeasurableSpace.comap (X j) inferInstance] (A j) := by
    exact (isOpen_lt continuous_norm continuous_const).measurableSet.preimage
      (Measurable.of_comap_le le_rfl)
  have hpos : 0 < μ (⋂ j, A j) := by
    rw [hiX.meas_iInter hAm]
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (brownian_smallBall_of_continuous (hD j) (hm j) (hc j) T (hε j)).ne'
  apply hpos.trans_le (measure_mono_ae ?_)
  have he : ∀ᵐ ω ∂μ, ∀ j t, D j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB j).mk_ae_forall_eq
  filter_upwards [he] with ω hω
  intro hn j t ht
  have hj : ‖X j ω‖ < ε j := Set.mem_iInter.mp hn j
  have hb := (X j ω).norm_coe_le_norm ⟨t, bot_le, ht⟩
  rw [← hω j t]
  exact hb.trans_lt hj

end
end MindFormal.BrownianTube
