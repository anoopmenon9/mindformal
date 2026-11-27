import MindFormal.Chapters.Ch06.A753ReadRepairs.NormGauss
import MindFormal.Tools.A753ReadRepairs.ClockRows
import MindFormal.Tools.DeterministicBrownianShift.TubePrice

set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 11.11's deterministic-norm SE4: on a horizon `H` the integrating-factor transform of the
content's actual innovation, followed after `H` by an original source's increments, has the
deterministic bracket `𝒱` spliced with unit speed. Read on that clock's inverse it is a standard
Brownian motion `Z` on the original ground, and `Z(𝒱(z))` is the transform at every `z ≤ H` on
every sample. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory MindFormal.A699Shared MindFormal.A617Settling
open MindFormal.ReflectedOU (lift pred_time_mem unitClass_coe)
open MindFormal.StieltjesParts (setIntegral_timeMeasure_eq_interval)
open MindFormal.ItoFiltration (predictable_fst)
open MindFormal.DeterministicBrownianShift.Joint (continuousSource continuousSource_continuous
  common_source_version)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- With a deterministic norm, its square is bounded by the admitted loading bound. -/
theorem detNorm_sq_le (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hn : DeterministicNorm E a i χ)
    (t : ℝ) (ht : 0 ≤ t) : χ t ^ 2 ≤ Fintype.card J * (actBound E a : ℝ) ^ 2 := by
  obtain ⟨ω, hnω, hoω⟩ := (hn.and (actLoading_original E a i)).exists
  have h := hnω t.toNNReal
  rw [Real.coe_toNNReal _ ht] at h
  rw [← h]
  have hb := actLoading_bound E a i t.toNNReal ω
  rw [hoω t.toNNReal] at hb
  calc _ ≤ ∑ _j : J, (actBound E a : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj := (norm_le_pi_norm _ j).trans hb
          rw [Real.norm_eq_abs] at hj
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    _ = _ := by simp

omit [Fintype J] in
/-- The unit row of the original source `j0` on the horizon `T`. -/
def unitRow (T : ℝ≥0) (j0 : J) : OriginalRow ℱ μ T J := singleRow T j0 (ScalarExit.unitClass T)

theorem unitRow_energy (T : ℝ≥0) (j0 : J) :
    rowEnergyDensity (unitRow (μ := μ) (ℱ := ℱ) T j0) =ᵐ[predMeasure ℱ μ T] fun _ ↦ 1 := by
  filter_upwards [unitClass_coe (ℱ := ℱ) (μ := μ) T,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := predMeasure ℱ μ T)] with p hu hz
  rw [rowEnergyDensity_eq, tsum_fintype, Finset.sum_eq_single j0]
  · rw [show unitRow (μ := μ) (ℱ := ℱ) T j0 j0 = ScalarExit.unitClass T from
      singleRow_apply_self T j0 _, hu]
    norm_num
  · intro k _ hk
    rw [show unitRow (μ := μ) (ℱ := ℱ) T j0 k = 0 from singleRow_apply_ne T j0 k hk _, hz]
    simp
  · simp

omit [Fintype J] in
theorem unitRow_bound (T : ℝ≥0) (j0 : J) (j : J) :
    ∀ᵐ p ∂predMeasure ℱ μ T, |unitRow (μ := μ) (ℱ := ℱ) T j0 j p| ≤ 1 := by
  filter_upwards [unitClass_coe (ℱ := ℱ) (μ := μ) T,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := predMeasure ℱ μ T)] with p hu hz
  by_cases hj : j = j0
  · subst hj
    rw [show unitRow (μ := μ) (ℱ := ℱ) T j j = ScalarExit.unitClass T from
      singleRow_apply_self T j _, hu]
    norm_num
  · rw [show unitRow (μ := μ) (ℱ := ℱ) T j0 j = 0 from singleRow_apply_ne T j0 j hj _, hz]
    simp

/-- The spliced row: the weighted native row up to `H`, the unit row of the source `j0` after. -/
def combRow (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (H T : ℝ≥0) (j0 : J) :
    OriginalRow ℱ μ T J :=
  cutRow T H (eRow E a i hν T) + (unitRow T j0 - cutRow T H (unitRow T j0))

/-- The spliced row's bracket path is the spliced clock. -/
theorem combRow_energyPath (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ) (H T : ℝ≥0) (j0 : J) {t : ℝ≥0}
    (ht : t ≤ T) :
    rowEnergyPath (combRow E a i hν H T j0) t =ᵐ[μ] fun _ ↦ (extClock ν χ H t : ℝ) := by
  have hC := detNorm_sq_le E a i hn
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  let D : ℝ≥0 × Ω → ℝ := fun p ↦
    if p ∈ cutSet (Ω := Ω) H then Real.exp (2 * ν * p.1) * χ p.1 ^ 2 else 1
  have hDm : Measurable[ℱ.predictable] D :=
    Measurable.ite (measurableSet_cutSet ℱ H)
      ((Real.measurable_exp.comp (measurable_const.mul hfst)).mul ((hχ.comp hfst).pow_const 2))
      measurable_const
  have hcomb : rowEnergyDensity (combRow E a i hν H T j0) =ᵐ[predMeasure ℱ μ T] D := by
    filter_upwards [splice_energy H (eRow E a i hν T) (unitRow T j0),
      eRow_energy E a i hν hχ hn T, unitRow_energy T j0] with p hs he hu
    rw [combRow, hs]
    by_cases hp : p ∈ cutSet (Ω := Ω) H
    · simp only [hp, ↓reduceIte, D, he]
    · simp only [hp, ↓reduceIte, D, hu]
  have hd := driftPath_congr_pred T (rowEnergyDensity_measurable (combRow E a i hν H T j0)) hDm
    hcomb
  filter_upwards [hd] with ω hω
  rw [rowEnergyPath, hω t, driftPath, min_eq_left ht]
  let v : ℝ → ℝ := fun x ↦ if x ≤ H then Real.exp (2 * ν * x) * χ x ^ 2 else 1
  have hDv : ∫ s in Ioc 0 t, D (s, ω) ∂timeMeasure = ∫ s in Ioc 0 t, v s ∂timeMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hmem : (s, ω) ∈ cutSet (Ω := Ω) H ↔ (s : ℝ) ≤ H := by
      simp only [cutSet, mem_prod, mem_Ioc, mem_univ, and_true, NNReal.coe_le_coe]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs.1, h⟩⟩
    by_cases h : (s : ℝ) ≤ H
    · simp only [D, v, hmem.mpr h, h, ↓reduceIte]
    · simp only [D, v, (hmem.not).mpr h, h, ↓reduceIte]
  rw [hDv, setIntegral_timeMeasure_eq_interval v (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero,
    extClock_coe hχ hC]
  set m : ℝ := min (t : ℝ) H with hm
  have hm0 : 0 ≤ m := le_min t.coe_nonneg H.coe_nonneg
  have hmt : m ≤ t := min_le_left _ _
  have hmH : m ≤ H := min_le_right _ _
  have hint1 : IntervalIntegrable v volume 0 m :=
    (clockRate_intervalIntegrable (ν := ν) hχ hC le_rfl hm0).congr (fun x hx ↦ by
      rw [uIoc_of_le hm0] at hx
      simp only [v, hx.2.trans hmH, ↓reduceIte])
  have hint2 : IntervalIntegrable v volume m t :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr (fun x hx ↦ by
      rw [uIoc_of_le hmt] at hx
      have hxH : ¬ x ≤ H := by
        intro hxH
        rcases le_total (t : ℝ) H with htH | htH
        · have : m = t := min_eq_left htH
          linarith [hx.1, hx.2]
        · have : m = H := min_eq_right htH
          linarith [hx.1]
      simp only [v, hxH, ↓reduceIte])
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ x in (0 : ℝ)..m, v x = normClock ν χ m := by
    unfold normClock
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hm0] at hx
    simp only [v, hx.2.trans hmH, ↓reduceIte]
  have h2 : ∫ x in m..(t : ℝ), v x = max ((t : ℝ) - H) 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le hmt] at hx
      have hxH : ¬ x ≤ H := by
        intro hxH
        rcases le_total (t : ℝ) H with htH | htH
        · have : m = t := min_eq_left htH
          linarith [hx.1, hx.2]
        · have : m = H := min_eq_right htH
          linarith [hx.1]
      simp only [v, hxH, ↓reduceIte])]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rcases le_total (t : ℝ) H with htH | htH
    · rw [hm, min_eq_left htH, max_eq_right (by linarith)]; ring
    · rw [hm, min_eq_right htH, max_eq_left (by linarith)]
  rw [h1, h2]

theorem combRow_bound (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) (H T : ℝ≥0) (j0 : J)
    (j : J) : ∀ᵐ p ∂predMeasure ℱ μ T,
      |combRow E a i hν H T j0 j p| ≤ Real.exp (ν * T) * actBound E a + 1 :=
  splice_bound H _ _ (by positivity) zero_le_one (eRow_bound E a i hν T) (unitRow_bound T j0) j

omit [Fintype J] in
/-- The unit row's process is the source's increment from zero. -/
theorem unitRow_rowCont (T : ℝ≥0) (j0 : J) {s : ℝ≥0} (hs : s ≤ T) :
    rowCont hB T (unitRow (μ := μ) (ℱ := ℱ) T j0) s =ᵐ[μ] fun ω ↦ B j0 s ω - B j0 0 ω := by
  let R : RowRectangle ℱ T J := ⟨j0, 0, T, zero_le, le_rfl, univ, MeasurableSet.univ⟩
  have h := rowCont_rectangle_at hB R s
  filter_upwards [h] with ω hω
  change rowCont hB T (rectangleRow R) s ω = _
  rw [hω]
  simp [R, min_eq_left hs]

/-- The horizon-clamped time. -/
def clampH (H : ℝ≥0) (t : ℝ≥0) : HorizonTime (H : ℝ) :=
  ⟨min (t : ℝ) H, le_min t.coe_nonneg H.coe_nonneg, min_le_right _ _⟩

theorem clampH_continuous (H : ℝ≥0) : Continuous (clampH H) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The process read on the clock: the transformed actual driver up to `H`, then the increments
of the source `j0`'s continuous version. Defined and continuous on every sample. -/
def clockDriver (a : A) (i : Fin (N a)) (ν : ℝ) (H : ℝ≥0) (j0 : J) (t : ℝ≥0) (ω : Ω) : ℝ :=
  lift H.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) H ω) (clampH H t) +
    (continuousSource hB j0 t ω - continuousSource hB j0 (min t H) ω)

omit [Fintype J] in
theorem clockDriver_continuous (a : A) (i : Fin (N a)) (ν : ℝ) (H : ℝ≥0) (j0 : J) (ω : Ω) :
    Continuous fun t ↦ clockDriver E a i ν H j0 t ω :=
  ((lift H.coe_nonneg ν _).continuous.comp (clampH_continuous H)).add
    ((continuousSource_continuous hB j0 ω).sub
      ((continuousSource_continuous hB j0 ω).comp (continuous_id.min continuous_const)))

omit [Fintype J] in
theorem clockDriver_of_le (a : A) (i : Fin (N a)) (ν : ℝ) {H : ℝ≥0} (j0 : J) {t : ℝ≥0}
    (ht : t ≤ H) (ω : Ω) :
    clockDriver E a i ν H j0 t ω =
      lift H.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) H ω) (clampH H t) := by
  rw [clockDriver, min_eq_left ht, sub_self, add_zero]

/-- On every horizon `T ≥ H` the clock process is the spliced row's integral. -/
theorem clockDriver_rowCont (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {H T : ℝ≥0}
    (hHT : H ≤ T) (j0 : J) {t : ℝ≥0} (ht : t ≤ T) :
    clockDriver E a i ν H j0 t =ᵐ[μ] rowCont hB T (combRow E a i hν H T j0) t := by
  have hmH : min t H ≤ T := (min_le_right t H).trans hHT
  have hz : ((clampH H t : ℝ)).toNNReal = min t H := by
    simp only [clampH]
    rw [← NNReal.coe_min, Real.toNNReal_coe]
  have hl := lift_nativeDriver E a i hν hHT (clampH H t)
  rw [hz] at hl
  filter_upwards [hl, rowCont_add hB T (cutRow T H (eRow E a i hν T))
      (unitRow T j0 - cutRow T H (unitRow T j0)),
    rowCont_sub hB T (unitRow (μ := μ) (ℱ := ℱ) T j0) (cutRow T H (unitRow T j0)),
    rowCont_cutRow hB T H (eRow E a i hν T) t, rowCont_cutRow hB T H (unitRow T j0) t,
    unitRow_rowCont (hB := hB) T j0 ht, unitRow_rowCont (hB := hB) T j0 hmH,
    common_source_version hB] with ω hlω haω hsω hceω hcuω hu1 hu2 hcs
  rw [combRow, haω t, ← hsω t, hceω, hcuω, hu1, hu2, ← hlω, clockDriver, hcs j0 t, hcs j0]
  ring

/-- Content `i`'s activity noise read on its own clock up to `H`, then a source's increments. -/
def clockBM (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (H : ℝ≥0) (j0 : J) : ℝ≥0 → Ω → ℝ :=
  fun v ↦ clockDriver E a i ν H j0 ((extIso hν hχ (detNorm_sq_le E a i hn) hlow H).symm v)

/-- The clock reading is a standard Brownian motion on the original ground. -/
theorem clockBM_isBrownian (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) :
    IsBrownianReal (clockBM E a i hν hχ hn hlow H j0) μ :=
  isBrownian_of_clock_rows hB (extIso hν hχ (detNorm_sq_le E a i hn) hlow H)
    (clockDriver E a i ν H j0) (ae_of_all _ (clockDriver_continuous E a i ν H j0)) H
    (fun T hT ↦ ⟨combRow E a i hν H T j0, Real.exp (ν * T) * actBound E a + 1, by positivity,
      combRow_bound E a i hν H T j0,
      fun _ ht ↦ combRow_energyPath E a i hν hχ hn H T j0 ht,
      fun _ ht ↦ clockDriver_rowCont E a i hν hT j0 ht⟩)

theorem clockBM_continuous (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (ω : Ω) :
    Continuous fun v ↦ clockBM E a i hν hχ hn hlow H j0 v ω :=
  (clockDriver_continuous E a i ν H j0 ω).comp (OrderIso.continuous _)

/-- On every sample, the clock reading at `𝒱(z)` is the transformed actual driver at `z ≤ H`. -/
theorem clockBM_clock (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ)
    (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t) (H : ℝ≥0) (j0 : J) (ω : Ω)
    (z : HorizonTime (H : ℝ)) :
    clockBM E a i hν hχ hn hlow H j0 (normClock ν χ z).toNNReal ω =
      lift H.coe_nonneg ν (nativeDriver E a (.inr (.inl i)) H ω) z := by
  have hC := detNorm_sq_le E a i hn
  set zt : ℝ≥0 := (z : ℝ).toNNReal with hzt
  have hztr : (zt : ℝ) = z := Real.coe_toNNReal _ z.property.1
  have hztH : zt ≤ H := Real.toNNReal_le_iff_le_coe.mpr z.property.2
  have hiso : (extIso hν hχ hC hlow H) zt = (normClock ν χ z).toNNReal := by
    apply NNReal.coe_injective
    change (extClock ν χ H zt : ℝ) = _
    rw [extClock_of_le hχ hC hztH, hztr,
      Real.coe_toNNReal _ (normClock_nonneg hχ hC z.property.1)]
  have hsymm : (extIso hν hχ hC hlow H).symm (normClock ν χ z).toNNReal = zt := by
    rw [← hiso, OrderIso.symm_apply_apply]
  change clockDriver E a i ν H j0 ((extIso hν hχ hC hlow H).symm (normClock ν χ z).toNNReal) ω = _
  rw [hsymm, clockDriver_of_le E a i ν j0 hztH]
  congr 1
  apply Subtype.ext
  change min (zt : ℝ) H = z
  rw [hztr, min_eq_left z.property.2]

end
end MindFormal.A753ReadRepairs
