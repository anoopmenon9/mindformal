import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! Whole compact-horizon tube events, including their original-source versions.
These definitions do not identify their probability with a spectral series. -/

namespace MindFormal.BrownianAbsorption
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- 02.20 / 03.19: the strict tube includes time zero and contact at the terminal
time is excluded. The time argument is nonnegative throughout. -/
def tube {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (r : ℝ) : Set Ω :=
  {ω | ∀ t ≤ H, |B t ω| < r}

/-- 02.20 / 03.19: no path belongs to a strict tube with nonpositive radius,
because the test at zero already fails. No division by the radius is made. -/
theorem tube_nonpos {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (H : ℝ≥0)
    {r : ℝ} (hr : r ≤ 0) : tube B H r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ω hω
  exact (not_lt_of_ge (hr.trans (abs_nonneg _))) (hω 0 bot_le)

/-- 02.20 / 03.19: on a compact horizon and for positive radius, the strict
whole-path tube is exactly the open ball of radius r about the zero path. -/
theorem tube_iff_norm {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (H : ℝ≥0) {r : ℝ} (hr : 0 < r)
    (ω : Ω) : ω ∈ tube B H r ↔ ‖BrownianTube.horizonPath B hc H ω‖ < r := by
  rw [ContinuousMap.norm_lt_iff _ hr]
  constructor
  · intro h t
    exact h t t.2.2
  · intro h t ht
    exact h ⟨t, bot_le, ht⟩

/-- 02.20 / 03.19: continuous, measurable source paths have a measurable strict
whole-path event. Compactness, rather than a countable test with a lost strict
inequality, justifies this event. Nonpositive radii are handled separately. -/
theorem measurableSet_tube {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t ↦ B t ω)) (H : ℝ≥0) (r : ℝ) :
    MeasurableSet (tube B H r) := by
  by_cases hr : 0 < r
  · have he : tube B H r = {ω | ‖BrownianTube.horizonPath B hc H ω‖ < r} :=
      Set.ext fun ω ↦ tube_iff_norm hc H hr ω
    rw [he]
    exact measurableSet_lt
      (BrownianTube.measurable_horizonPath hm hc H).norm measurable_const
  · rw [tube_nonpos B H (le_of_not_gt hr)]
    exact MeasurableSet.empty

/-- 02.20 / 03.19: replacing a Brownian motion by its continuous measurable
version preserves the whole-path tube on one common event, at every horizon
and radius. No intersection of uncountably many null exceptions is taken. -/
theorem tube_version {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (H : ℝ≥0) (r : ℝ) :
    tube (hB.toIsPreBrownianReal.mk B) H r =ᵐ[μ] tube B H r := by
  filter_upwards [hB.mk_ae_forall_eq] with ω hω
  exact propext (by simp only [tube, mem_ofPred_eq, hω])

/-- 02.20 / 03.19: on an arbitrary original Brownian ground the strict event
is null measurable. Ordinary measurability additionally needs a measurable
continuous realization or completion; it is not silently assumed here. -/
theorem nullMeasurableSet_tube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (H : ℝ≥0) (r : ℝ) :
    NullMeasurableSet (tube B H r) μ := by
  exact (measurableSet_tube hB.toIsPreBrownianReal.measurable_mk
    hB.toIsPreBrownianReal.continuous_mk H r).nullMeasurableSet.congr
      (tube_version hB H r)

/-- 02.20 / 03.19: the zero-horizon strict tube has probability one for a
positive radius on the original Brownian ground, even if paths are only
almost surely continuous and the measure has not been completed. -/
theorem measure_tube_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {r : ℝ} (hr : 0 < r) :
    μ (tube B 0 r) = 1 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have he : tube B 0 r =ᵐ[μ] univ := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    apply propext
    simp only [tube, mem_ofPred_eq, mem_univ, iff_true]
    intro t ht
    have ht0 : t = 0 := le_antisymm ht bot_le
    simpa only [ht0, hω, abs_zero] using hr
  rw [measure_congr he, measure_univ]

/-- 02.20 / 03.19: equal Brownian finite-dimensional laws give equal strict
whole-path tube probabilities on the original grounds. The path-space step
uses continuous measurable versions and compact-path Borel measurability. -/
theorem measure_tube_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B μ) (hD : IsBrownianReal D ν) (H : ℝ≥0) (r : ℝ) :
    μ (tube B H r) = ν (tube D H r) := by
  by_cases hr : 0 < r
  · let X := hB.toIsPreBrownianReal.mk B
    let Y := hD.toIsPreBrownianReal.mk D
    have hmX := hB.toIsPreBrownianReal.measurable_mk
    have hmY := hD.toIsPreBrownianReal.measurable_mk
    have hcX := hB.toIsPreBrownianReal.continuous_mk
    have hcY := hD.toIsPreBrownianReal.continuous_mk
    have hX := hB.toIsPreBrownianReal.isBrownianReal_mk
    have hY := hD.toIsPreBrownianReal.isBrownianReal_mk
    have hp := BrownianTube.map_horizonPath_eq hmX hmY hcX hcY
      ((hX.toIsPreBrownianReal.hasLaw_gaussianLimit
        (Measurable.of_eval hmX).aemeasurable).map_eq.trans
        (hY.toIsPreBrownianReal.hasLaw_gaussianLimit
          (Measurable.of_eval hmY).aemeasurable).map_eq.symm) H
    have hA : MeasurableSet {f : C(Icc (0 : ℝ≥0) H, ℝ) | ‖f‖ < r} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have he := congrArg (fun ρ ↦ ρ {f : C(Icc (0 : ℝ≥0) H, ℝ) | ‖f‖ < r}) hp
    rw [Measure.map_apply (BrownianTube.measurable_horizonPath hmX hcX H) hA,
      Measure.map_apply (BrownianTube.measurable_horizonPath hmY hcY H) hA] at he
    have hBX : μ (tube B H r) = μ {ω | ‖BrownianTube.horizonPath X hcX H ω‖ < r} := by
      rw [← measure_congr (tube_version hB H r)]
      congr 1
      exact Set.ext fun ω ↦ tube_iff_norm hcX H hr ω
    have hDY : ν (tube D H r) = ν {ω | ‖BrownianTube.horizonPath Y hcY H ω‖ < r} := by
      rw [← measure_congr (tube_version hD H r)]
      congr 1
      exact Set.ext fun ω ↦ tube_iff_norm hcY H hr ω
    exact hBX.trans (he.trans hDY.symm)
  · rw [tube_nonpos B H (le_of_not_gt hr), tube_nonpos D H (le_of_not_gt hr)]
    simp

/-- 02.20 / 03.19: the strict rectangular event factors on the original joint
Brownian ground. The common scalar factor is a whole-path survival probability,
not an endpoint marginal. This lemma does not identify its numerical series. -/
theorem measure_rectangular {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {B : J → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ) (H : ℝ≥0) (r : ℝ) :
    μ {ω | ∀ j, ω ∈ tube (B j) H r} = ∏ j, μ (tube (B j) H r) := by
  let D := fun j ↦ (hB j).toIsPreBrownianReal.mk (B j)
  have hm (j) := (hB j).toIsPreBrownianReal.measurable_mk
  have hc (j) := (hB j).toIsPreBrownianReal.continuous_mk
  have hi : iIndepFun (fun j ω ↦ fun t ↦ D j t ω) μ := by
    apply hind.congr
    intro j
    filter_upwards [(hB j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  have hA (j) : MeasurableSet[MeasurableSpace.comap
      (fun ω t ↦ D j t ω) inferInstance] (tube (D j) H r) := by
    let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ D j t ω) inferInstance
    apply measurableSet_tube _ (hc j) H r
    intro t
    exact (measurable_pi_apply t).comp (show Measurable (fun ω t ↦ D j t ω) from
      Measurable.of_comap_le le_rfl)
  have he : {ω | ∀ j, ω ∈ tube (D j) H r} =ᵐ[μ]
      {ω | ∀ j, ω ∈ tube (B j) H r} := by
    filter_upwards [ae_all_iff.mpr (fun j ↦ tube_version (hB j) H r)] with ω hω
    exact propext (forall_congr' fun j ↦ Iff.of_eq (hω j))
  calc
    _ = μ (⋂ j, tube (D j) H r) := by
      rw [← measure_congr he]
      congr 1
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
    _ = ∏ j, μ (tube (D j) H r) := hi.meas_iInter hA
    _ = _ := Finset.prod_congr rfl fun j _ ↦ measure_congr (tube_version (hB j) H r)

/-- 02.20 / 03.19: the original joint rectangular probability is a scalar
survival probability to the number of independent sources. The scalar
realization is arbitrary, and an empty source family gives the empty product. -/
theorem measure_rectangular_pow {Ω Ω' J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype J]
    {μ : Measure Ω} {ν : Measure Ω'}
    {B : J → ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω' → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j ω ↦ fun t ↦ B j t ω) μ)
    (hD : IsBrownianReal D ν) (H : ℝ≥0) (r : ℝ) :
    μ {ω | ∀ j, ω ∈ tube (B j) H r} = ν (tube D H r) ^ Fintype.card J := by
  rw [measure_rectangular hB hind]
  calc
    _ = ∏ _j : J, ν (tube D H r) :=
      Finset.prod_congr rfl fun j _ ↦ measure_tube_eq (hB j) hD H r
    _ = _ := by simp

/-- 02.20: a strict open alternative in a separable metric path space has
positive probability exactly when it meets the actual distribution's support.
This statement does not apply to an outcome confined to a tie boundary. -/
theorem open_pos_iff_meets_support {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X]
    [MeasurableSpace X] (μ : Measure X) {A : Set X} (hA : IsOpen A) :
    0 < μ A ↔ (A ∩ μ.support).Nonempty := by
  constructor
  · exact Measure.nonempty_inter_support_of_pos
  · rintro ⟨x, hx, hs⟩
    exact (Measure.mem_support_iff_forall x).mp hs A (hA.mem_nhds hx)

end
end MindFormal.BrownianAbsorption
