import MindFormal.Tools.A699Shared.FiniteLevelHit
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- A finite observation grid gives the conditional exponential budget
on the original filtration, without a completion assumption. -/
theorem event_grid_exp_bound (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0)
    (S : Finset ℝ≥0) (hS : ∀ s ∈ S, s ≤ H)
    {σ a V : ℝ} (hσ : |σ| = 1) (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ∈ S, a ≤ σ * itoVecCont B T f t ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  let X := fun t ω ↦ σ * itoVecCont B T f t ω
  have hX : StronglyAdapted ℱ X := fun t ↦
    stronglyMeasurable_const.mul ((itoVecCont_spec hB T f).2.2.1 t)
  let ρ := finiteLevelHit X a H S
  have hρ : IsStoppingTime ℱ (fun ω ↦ (ρ ω : WithTop ℝ≥0)) :=
    finiteLevelHit_stopping hX a H S
  let C := stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0))
  have hC : MeasurableSet[ℱ.predictable] C := measurableSet_stopSet hρ
  let g := fun j ↦ restrictPred C hC (f j)
  have hgoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, g j (s, ω) = 0 := by
    filter_upwards [ae_restrictPred_time f hC, hoff] with ω hg hf hnot
    filter_upwards [hg, hf hnot] with s hs hz j
    rw [show g j (s, ω) = C.indicator (fun z ↦ f j z) (s, ω) from hs j]
    by_cases hin : (s, ω) ∈ C
    · rw [indicator_of_mem hin, hz j]
    · rw [indicator_of_notMem hin]
  let F := {ω | ω ∈ A ∧ (∃ t ∈ S, a ≤ X t ω) ∧
    sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
  have hF : MeasurableSet F := by
    apply hA.inter
    apply MeasurableSet.inter
    · have hm : MeasurableSet (⋃ t ∈ S, {ω | a ≤ X t ω}) :=
        Finset.measurableSet_biUnion S (fun t _ ↦ measurableSet_le measurable_const
          ((hX t).measurable.mono (ℱ.le t) le_rfl))
      convert hm using 1
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq]
      change (∃ t ∈ S, a ≤ X t ω) ↔ _
      simp only [exists_prop]
    · exact measurableSet_le (measurable_sqIntegral (measurable_pi_iff.mpr fun j ↦
        ((Lp.stronglyMeasurable (f j)).measurable).mono ℱ.predictable_le_prod le_rfl))
        measurable_const
  let l := a / V
  let θ := σ * l
  have hl : 0 < l := div_pos ha hV
  have hs2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have hθ2 : θ ^ 2 = l ^ 2 := by simp [θ, mul_pow, hs2]
  have hexp : l * a - l ^ 2 * V / 2 = a ^ 2 / (2 * V) := by
    dsimp [l]
    field_simp
    ring
  let Z := fun ω ↦ ENNReal.ofReal (Real.exp (θ * itoVecCont B T g H ω -
    θ ^ 2 * (sqIntegral H (fun z j ↦ g j z) ω).toReal / 2))
  have hbound : ∀ᵐ ω ∂μ, ω ∈ F → ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) ≤ Z ω := by
    filter_upwards [itoVecCont_stopSet hB T f hρ,
      ae_sqIntegral_restrictPred_le f hC] with ω hi hq hω
    have hc := finiteLevelHit_contact X a H S hS ω hω.2.1
    have hstop : stoppedProcess (itoVecCont B T f)
        (fun ω ↦ (ρ ω : WithTop ℝ≥0)) H ω = itoVecCont B T f (ρ ω) ω := by
      have ht : (ρ ω : WithTop ℝ≥0) ≤ (H : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (finiteLevelHit_le X a H S ω)
      rw [stoppedProcess_eq_of_ge (u := itoVecCont B T f)
        (τ := fun ω ↦ (ρ ω : WithTop ℝ≥0)) (i := H) (ω := ω) ht]
      rfl
    have hival : a ≤ σ * itoVecCont B T g H ω := by
      rw [show itoVecCont B T g H ω = stoppedProcess (itoVecCont B T f)
        (fun ω ↦ (ρ ω : WithTop ℝ≥0)) H ω from hi H, hstop]
      exact hc
    have henergy : (sqIntegral H (fun z j ↦ g j z) ω).toReal ≤ V := by
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hq H hH).trans hω.2.2)
      simpa only [ENNReal.toReal_ofReal hV.le] using hr
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hθ2, ← hexp]
    dsimp only [θ]
    nlinarith [mul_le_mul_of_nonneg_left hival hl.le,
      mul_le_mul_of_nonneg_left henergy (sq_nonneg l)]
  have hbudget : ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) * μ F ≤ μ A := by
    calc
      _ = ∫⁻ _ω in F, ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) ∂μ := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in F, Z ω ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem hF] with ω hb hω
        exact hb hω
      _ ≤ ∫⁻ ω in A, Z ω ∂μ := lintegral_mono_set fun _ hω ↦ hω.1
      _ ≤ μ A := setLIntegral_itoVecCont_exp_le hB hH g hA hgoff θ
  have hr := ENNReal.toReal_mono (measure_ne_top μ A) hbudget
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  change Real.exp (a ^ 2 / (2 * V)) * μ.real F ≤ μ.real A at hr
  calc
    _ ≤ μ.real A / Real.exp (a ^ 2 / (2 * V)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hr)
    _ = _ := by
      rw [show -a ^ 2 / (2 * V) = -(a ^ 2 / (2 * V)) by ring]
      simp only [div_eq_mul_inv, Real.exp_neg, mul_comm]

end
end MindFormal.A699Shared
