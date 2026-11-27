import MindFormal.Chapters.Ch06.A753ReadRepairs.NormRow
import MindFormal.Tools.ItoPartsStopped
import MindFormal.Tools.A699Shared.UnitBrownian
import MindFormal.Tools.A699Shared.GaussianRows
import MindFormal.Tools.GroupsWorld.TimeCut
import MindFormal.Tools.StieltjesTimeIntegral
import MindFormal.Tools.DeterministicItoGaussian
import MindFormal.Tools.ReflectedOU.Exponential
import MindFormal.Tools.ReflectedOU.IntegralIdentification
import MindFormal.Tools.A753ReadRepairs.NormClock

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 11.11's deterministic-norm evaluation: the integrating-factor transform of the content's actual
innovation is the integral of the weighted native row `e^{νs}Γ(s)`. When the row's norm is a
deterministic function `χ(s)`, every cut of that row has the deterministic bracket
`𝒱(z) = ∫₀^z e^{2νw}χ(w)² dw`, so the transforms at finitely many times are jointly Gaussian. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory MindFormal.A699Shared MindFormal.A617Settling
open MindFormal.ReflectedOU (lift pred_time_mem)
open MindFormal.StieltjesParts (setIntegral_timeMeasure_eq_interval)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

/-- The integrating factor as a deterministic weight. -/
def expW {Ω : Type*} (ν : ℝ) : ℝ → Ω → ℝ := fun s _ ↦ Real.exp (ν * s)

theorem expW_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    (ν : ℝ) : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ expW (Ω := Ω) ν t) := by
  apply StronglyMeasurable.comp_measurable
    (show StronglyMeasurable (fun s : ℝ≥0 ↦ Real.exp (ν * s)) from
      (by fun_prop : Continuous (fun s : ℝ≥0 ↦ Real.exp (ν * s))).stronglyMeasurable)
  exact predictable_fst

theorem expW_bound {Ω : Type*} {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ≥0) :
    ∀ t ∈ Icc (0 : ℝ≥0) T, ∀ ω : Ω, |expW ν t ω| ≤ Real.exp (ν * T) := by
  intro t ht ω
  rw [expW, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) hν)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The deterministic-norm premise of content `i`: its actual loading row has squared norm
`χ(t)²` at every time, almost surely. -/
def DeterministicNorm (a : A) (i : Fin (N a)) (χ : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, ∑ j, ((E.observed.member a).amplitude
    (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
      (.inr (.inl i)) j) ^ 2 = χ t ^ 2

/-- The weighted native activity row `e^{νs}Γ(s)` on the horizon `T`. -/
def eRowFun (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ≥0) :
    J → Lp ℝ 2 (predMeasure ℱ μ T) :=
  fun j ↦ mulWeightOn T (fun t ↦ expW ν t) (expW_predictable ν) (expW_bound hν T)
    (actRow E a i T j)

def eRow (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ≥0) : OriginalRow ℱ μ T J :=
  finiteRow T (eRowFun E a i hν T)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
/-- On finitely many sources the vector integral is the row process. -/
theorem itoVecCont_rowCont (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    itoVecCont B T f t =ᵐ[μ] rowCont hB T (finiteRow T f) t := by
  have h1 := finiteIntegral_version hB T f Finset.univ t
  have h2 := rowCont_version hB T t (finiteRow T f)
  have h3 : rowSlice hB T t (finiteRow T f) = ∑ j, itoAt hB j T (min t T) (f j) :=
    tendsto_nhds_unique (rowSlice_finiteSums hB T t (finiteRow T f))
      (hasSum_fintype (fun j ↦ itoAt hB j T (min t T) (f j)))
  rw [h3] at h2
  exact h1.trans h2.symm

/-- The integrating-factor transform of the content's actual driver, at each time of a finite
horizon `H`, is the weighted native row's integral up to that time, on any Itô horizon `T ≥ H`. -/
theorem lift_nativeDriver (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {H T : ℝ≥0}
    (hHT : H ≤ T) (z : HorizonTime (H : ℝ)) :
    (fun ω ↦ lift H.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) H ω) z) =ᵐ[μ]
      rowCont hB T (eRow E a i hν T) (z : ℝ).toNNReal := by
  set zt : ℝ≥0 := (z : ℝ).toNNReal with hzt_def
  have hzt : zt ≤ H := Real.toNNReal_le_iff_le_coe.mpr z.property.2
  have hzr : (zt : ℝ) = z := Real.coe_toNNReal _ z.property.1
  let f : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun j ↦ actRow E a i T j
  have hderiv (ω : Ω) (x : ℝ) : HasDerivAt (fun t ↦ expW (Ω := Ω) ν t ω) (ν * Real.exp (ν * x)) x := by
    have h := ((hasDerivAt_id x).const_mul ν).exp
    simp only [id_eq, mul_one] at h
    unfold expW
    exact h.congr_deriv (by ring)
  have hp := itoVecCont_mulWeightOn_parts_at hB T zt (hzt.trans hHT) (expW ν)
    (fun s _ ↦ ν * Real.exp (ν * s)) (expW_predictable ν) (expW_bound hν T)
    (ae_of_all _ fun _ ↦ by fun_prop) (ae_of_all _ fun ω x _ ↦ hderiv ω x) f
  have hrow : finiteRow T f = actRow E a i T := rfl
  have hall : ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T f t ω = rowCont hB T (actRow E a i T) t ω :=
    ae_forall_eq_of_continuous (itoVecCont_spec hB T f).1 (rowCont_continuous hB T _)
      (fun t ↦ by simpa only [hrow] using itoVecCont_rowCont hB T f t)
  have hint := progressiveIntegral_horizon (actLoading_progressive E a i) (actBound E a)
    (actLoading_bound E a i) hB T
  have hd := nativeDriver_actIntegral E a i H
  have hb := itoVecCont_rowCont hB T (eRowFun E a i hν T) zt
  filter_upwards [hp, hall, hint, hd, hb] with ω hpω hallω hintω hdω hbω
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      itoVecCont B T f t.toNNReal ω = nativeDriver E a (.inr (.inl i)) H ω ⟨t, ht⟩ := by
    have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
    rw [hallω, hdω ⟨t, ht⟩]
    exact (hintω _ (htH.trans hHT)).symm
  change _ = rowCont hB T (finiteRow T (eRowFun E a i hν T)) zt ω
  rw [← hbω]
  change _ = itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ expW ν t) (expW_predictable ν)
    (expW_bound hν T) (f j)) zt ω
  rw [hpω]
  simp only [lift, ContinuousMap.coe_mk, expW, hzr]
  congr 1
  · rw [hzt_def, hX z z.property]
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le z.property.1] at hx
    have hxH : x ∈ Icc (0 : ℝ) H := ⟨hx.1, hx.2.trans z.property.2⟩
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ hxH]
    rw [hX x hxH]
    ring

/-- With a deterministic norm, the weighted row's energy density is `e^{2νs}χ(s)²`. -/
theorem eRow_energy (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ) (T : ℝ≥0) :
    rowEnergyDensity (eRow E a i hν T) =ᵐ[predMeasure ℱ μ T]
      fun p ↦ Real.exp (2 * ν * p.1) * χ p.1 ^ 2 := by
  let u := actLoading E a i
  have hu := actLoading_progressive E a i
  have hb := actLoading_bound E a i
  have hm := stronglyMeasurable_boundedPredVersion hu (actBound E a) hb
    (measurable_progressive_path hu)
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  have hsq (t : ℝ) : Real.exp (ν * t) ^ 2 = Real.exp (2 * ν * t) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he : ∀ᵐ p ∂predMeasure ℱ μ T,
      ∑ j, (Real.exp (ν * p.1) * boundedPredVersion (actBound E a) u p j) ^ 2 =
        Real.exp (2 * ν * p.1) * χ p.1 ^ 2 := by
    apply ae_predMeasure_of_ae_ae
    · exact measurableSet_eq_fun (Finset.measurable_sum _ fun j _ ↦
        ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul
          ((measurable_pi_apply j).comp hm.measurable)).pow_const 2)
        ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul ((hχ.comp hfst).pow_const 2))
    · filter_upwards [actLoading_original E a i, hn] with ω ho hnω
      filter_upwards [ae_boundedPredVersion_eq hb (measurable_progressive_path hu) ω] with t ht
      rw [ht, ho t]
      simp only [mul_pow, ← Finset.mul_sum, hnω t, hsq]
  filter_upwards [he, ae_all_iff.mpr fun j ↦ coeFn_mulWeightOn T (fun t ↦ expW ν t)
      (expW_predictable ν) (expW_bound hν T) (actRow E a i T j),
    ae_all_iff.mpr fun j ↦ progressiveRow_ae (μ := μ) hu (actBound E a) hb T j] with p hp hw hr
  rw [rowEnergyDensity_eq, tsum_fintype]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hp
  change (eRowFun E a i hν T j p) ^ 2 = _
  simp only [eRowFun]
  rw [hw j]
  have hr' : ((actRow E a i T j : Lp ℝ 2 (predMeasure ℱ μ T)) : ℝ≥0 × Ω → ℝ) p =
      boundedPredVersion (actBound E a) u p j := hr j
  rw [hr']
  rfl

/-- The weighted row is bounded by `e^{νT}` times the admitted loading bound. -/
theorem eRow_bound (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ≥0) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |eRow E a i hν T j p| ≤ Real.exp (ν * T) * actBound E a := by
  have hu := actLoading_progressive E a i
  have hb := actLoading_bound E a i
  filter_upwards [coeFn_mulWeightOn T (fun t ↦ expW ν t) (expW_predictable ν) (expW_bound hν T)
      (actRow E a i T j), progressiveRow_ae (μ := μ) hu (actBound E a) hb T j,
    pred_time_mem (μ := μ) (ℱ := ℱ) T] with p hw hr ht
  change |eRowFun E a i hν T j p| ≤ _
  simp only [eRowFun]
  have hr' : ((actRow E a i T j : Lp ℝ 2 (predMeasure ℱ μ T)) : ℝ≥0 × Ω → ℝ) p =
      boundedPredVersion (actBound E a) (actLoading E a i) p j := hr
  rw [hw, hr', abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (Real.exp_pos _).le
  · rw [expW, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hν)
  · exact (norm_le_pi_norm (boundedPredVersion (actBound E a) (actLoading E a i) p) j).trans
      (norm_boundedPredVersion_le _ _ _)

/-- Every two cuts of the weighted row have the deterministic bracket `𝒱` at the earlier time. -/
theorem eRow_cut_cross (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ) {T s t : ℝ≥0} (hs : s ≤ T) :
    rowCovPath (cutRow T s (eRow E a i hν T)) (cutRow T t (eRow E a i hν T)) T =ᵐ[μ]
      fun _ ↦ normClock ν χ (min s t : ℝ≥0) := by
  let f := eRow E a i hν T
  have hd := driftPath_congr_pred T (rowCovDensity_measurable (cutRow T s f) (cutRow T t f))
    (rowEnergyDensity_measurable (cutRow T (min s t) f)) (cut_cross_density f s t)
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  have hdens : Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ Real.exp (2 * ν * p.1) * χ p.1 ^ 2) :=
    (Real.measurable_exp.comp (measurable_const.mul hfst)).mul ((hχ.comp hfst).pow_const 2)
  have he := driftPath_congr_pred T (rowEnergyDensity_measurable f) hdens
    (eRow_energy E a i hν hχ hn T)
  filter_upwards [hd, rowEnergyPath_cut f (min s t), he] with ω hdω hcω heω
  have hm1 : min T (min s t) = min s t := min_eq_right ((min_le_left s t).trans hs)
  have hm2 : min (min s t) T = min s t := min_eq_left ((min_le_left s t).trans hs)
  change driftPath _ T T ω = _
  rw [hdω T, ← rowEnergyPath, cutRow, hcω T, hm1, rowEnergyPath, heω, driftPath, hm2]
  have hi := setIntegral_timeMeasure_eq_interval (fun x ↦ Real.exp (2 * ν * x) * χ x ^ 2)
    (bot_le : (0 : ℝ≥0) ≤ min s t)
  exact hi

/-- At finitely many times inside a horizon, the cut integrals of the weighted row are jointly
Gaussian: the bracket is deterministic. -/
theorem eRow_cut_gaussian (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ) {I : Type*} [Fintype I] (T : ℝ≥0)
    (z : I → ℝ≥0) (hz : ∀ k, z k ≤ T) :
    HasGaussianLaw (fun ω k ↦ (rowIntegral hB T (cutRow T (z k) (eRow E a i hν T)) : Ω → ℝ) ω) μ :=
  deterministic_cross_bracket_gaussian hB T (fun k ↦ cutRow T (z k) (eRow E a i hν T))
    (Real.exp (ν * T) * actBound E a) (by positivity)
    (fun k j ↦ cutRow_bound _ (by positivity) (eRow_bound E a i hν T) (z k) j)
    (fun k l ↦ normClock ν χ (min (z k) (z l) : ℝ≥0))
    (fun k l ↦ eRow_cut_cross E a i hν hχ hn (t := z l) (hz k))

end
end MindFormal.A753ReadRepairs
