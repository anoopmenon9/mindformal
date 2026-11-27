import MindFormal.Tools.ContinuousExponentialMean
import MindFormal.Tools.StoppedEventIntegral
import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Event-localized exponential estimates for the existing multi-source integral.
All predictable cuts use `restrictPred`; all stochastic integrals are the existing
`itoVecCont`. The null-set completion hypothesis below is the one already supplied
by every `StateExperiment`.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

omit [Fintype J] in
/-- A predictable cut has its indicator representative at almost every time on
almost every path of the horizon. -/
theorem ae_restrictPred_time [Countable J] {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[ℱ.predictable] S) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ j,
      restrictPred S hS (f j) (s, ω) = S.indicator (fun z ↦ f j z) (s, ω) := by
  apply ae_ae_of_ae_predMeasure (ℱ := ℱ) (μ := μ) (T := T)
    (P := fun z ↦ ∀ j, restrictPred S hS (f j) z = S.indicator (fun z ↦ f j z) z)
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (Lp.stronglyMeasurable (restrictPred S hS (f j))).measurableSet_eq_fun
        ((Lp.stronglyMeasurable (f j)).indicator hS)
  · exact ae_all_iff.mpr fun j ↦ coeFn_indicatorCLM S hS (f j)

/-- Cutting an integrand can only decrease its path energy, simultaneously for
every subhorizon. -/
theorem ae_sqIntegral_restrictPred_le {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[ℱ.predictable] S) :
    ∀ᵐ ω ∂μ, ∀ H ≤ T,
      sqIntegral H (fun z j ↦ restrictPred S hS (f j) z) ω ≤
        sqIntegral H (fun z j ↦ f j z) ω := by
  filter_upwards [ae_restrictPred_time f hS] with ω hω H hH
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) hω]
    with s hs
  apply Finset.sum_le_sum
  intro j _
  rw [hs j]
  by_cases hz : (s, ω) ∈ S
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    simp

omit [IsProbabilityMeasure μ] in
/-- A loading zero off a history event has zero energy there. The loading
condition concerns coefficients, before any stochastic estimate is made. -/
theorem ae_sqIntegral_eq_zero_off_event {T H : ℝ≥0} (hH : H ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {A : Set Ω}
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0) :
    ∀ᵐ ω ∂μ, ω ∉ A → sqIntegral H (fun z j ↦ f j z) ω = 0 := by
  filter_upwards [hoff] with ω hω hnot
  unfold sqIntegral
  rw [lintegral_congr_ae (show (fun s ↦ ∑ j, ‖f j (s, ω)‖ₑ ^ 2) =ᵐ[
      timeMeasure.restrict (Ioc 0 H)] fun _ ↦ 0 from by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right hH) (hω hnot)] with s hs
    simp [hs])]
  simp

/-- An exponential of mean at most one, equal to one off `A`, has mean at most
the mass of `A` when integrated on `A`. -/
theorem setLIntegral_le_mass_of_one_off {Z : Ω → ℝ≥0∞} {A : Set Ω}
    (hA : MeasurableSet A) (htotal : (∫⁻ ω, Z ω ∂μ) ≤ 1)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → Z ω = 1) : (∫⁻ ω in A, Z ω ∂μ) ≤ μ A := by
  have hc : (∫⁻ ω in Aᶜ, Z ω ∂μ) = μ Aᶜ := by
    calc
      _ = ∫⁻ _ω in Aᶜ, (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hoff, ae_restrict_mem hA.compl] with ω hω hAc
        exact hω hAc
      _ = _ := by simp
  have hs := lintegral_add_compl Z hA (μ := μ)
  rw [hc] at hs
  apply ENNReal.le_of_add_le_add_right (measure_ne_top μ Aᶜ)
  rw [measure_add_measure_compl hA, measure_univ, hs]
  exact htotal

/-- The terminal exponential of a loading supported on a history event has the
event's probability as its mean budget, without independence of future loadings. -/
theorem setLIntegral_itoVecCont_exp_le (hB : BrownianFiltration μ ℱ B)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0) (l : ℝ) :
    (∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * itoVecCont B T f H ω -
      l ^ 2 * (sqIntegral H (fun z j ↦ f j z) ω).toReal / 2)) ∂μ) ≤ μ A := by
  apply setLIntegral_le_mass_of_one_off hA (lintegral_itoVecCont_terminal_exp_le hB hH f l)
  filter_upwards [ae_sqIntegral_eq_zero_off_event hH f hoff,
    itoVecCont_eq_zero_of_sqIntegral hB f] with ω hQ hI hnot
  rw [hQ hnot, hI H hH (hQ hnot) H le_rfl]
  simp

/-- The one-sided maximal estimate for a loading supported on `A`. Null-set
completion only supplies an everywhere-continuous representative for the native
first-excursion time; the estimate concerns the original integral. -/
theorem itoVecCont_exp_bound_on_event (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {T H : ℝ≥0} (hH : H ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {A : Set Ω} (hA : MeasurableSet A)
    (hoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, f j (s, ω) = 0) {σ a V : ℝ} (hσ : |σ| = 1) (ha : 0 < a) (hV : 0 < V) :
    μ.real {ω | ω ∈ A ∧ (∃ t ≤ H, a ≤ σ * itoVecCont B T f t ω) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V} ≤
      Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
  classical
  let C := {ω | Continuous (fun t ↦ itoVecCont B T f t ω)}
  have hCae : ∀ᵐ ω ∂μ, ω ∈ C := (itoVecCont_spec hB T f).1
  have hC0 : MeasurableSet[ℱ 0] C := by
    simpa only [compl_compl] using (hnull Cᶜ (ae_iff.mp hCae)).compl
  let X := fun t ↦ C.indicator (fun ω ↦ σ * itoVecCont B T f t ω)
  have hX : StronglyAdapted ℱ X := fun t ↦
    (stronglyMeasurable_const.mul ((itoVecCont_spec hB T f).2.2.1 t)).indicator
      (ℱ.mono (zero_le : 0 ≤ t) _ hC0)
  have hXc : ∀ ω, Continuous (fun t ↦ X t ω) := by
    intro ω
    by_cases hω : ω ∈ C
    · simp only [X, Set.indicator_of_mem hω]
      exact (show Continuous (fun t ↦ itoVecCont B T f t ω) from hω).const_mul σ
    · simpa only [X, Set.indicator_of_notMem hω] using
        (continuous_const : Continuous (fun _t : ℝ≥0 ↦ (0 : ℝ)))
  have hXeq : ∀ᵐ ω ∂μ, ∀ t, X t ω = σ * itoVecCont B T f t ω :=
    hCae.mono fun ω hω t ↦ Set.indicator_of_mem hω _
  have hX0 : ∀ ω, X 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ C <;> simp [X, hω, (itoVecCont_spec hB T f).2.1 ω]
  let ρ := cappedLevelHit X a H
  have hρ : IsStoppingTime ℱ (fun ω ↦ (ρ ω : WithTop ℝ≥0)) :=
    isStoppingTime_cappedLevelHit hX hXc a H
  let S := stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0))
  have hS : MeasurableSet[ℱ.predictable] S := measurableSet_stopSet hρ
  let g := fun j ↦ restrictPred S hS (f j)
  have hgoff : ∀ᵐ ω ∂μ, ω ∉ A → ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
      ∀ j, g j (s, ω) = 0 := by
    filter_upwards [ae_restrictPred_time f hS, hoff] with ω hg hf hnot
    filter_upwards [hg, hf hnot] with s hs hz j
    rw [show g j (s, ω) = S.indicator (fun z ↦ f j z) (s, ω) from hs j]
    by_cases hin : (s, ω) ∈ S
    · rw [Set.indicator_of_mem hin, hz j]
    · rw [Set.indicator_of_notMem hin]
  let F := A ∩ {ω | levelHit X a ω ≤ H} ∩
    {ω | sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal V}
  have hF : MeasurableSet F :=
    (hA.inter (ℱ.le H _ (isStoppingTime_levelHit hX hXc a H))).inter
      (measurableSet_le (measurable_sqIntegral (measurable_pi_iff.mpr fun j ↦
        ((Lp.stronglyMeasurable (f j)).measurable).mono ℱ.predictable_le_prod le_rfl))
        measurable_const)
  let l := a / V
  let θ := σ * l
  have hs2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
  have hθ2 : θ ^ 2 = l ^ 2 := by simp [θ, mul_pow, hs2]
  have hexp : l * a - l ^ 2 * V / 2 = a ^ 2 / (2 * V) := by
    dsimp [l]
    field_simp
    ring
  let Z := fun ω ↦ ENNReal.ofReal (Real.exp (θ * itoVecCont B T g H ω -
    θ ^ 2 * (sqIntegral H (fun z j ↦ g j z) ω).toReal / 2))
  have hbound : ∀ᵐ ω ∂μ, ω ∈ F → ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) ≤ Z ω := by
    filter_upwards [hXeq, itoVecCont_stopSet hB T f hρ,
      ae_sqIntegral_restrictPred_le f hS] with ω hx hi hq hω
    have hh := (levelHit_le_iff (hXc ω) a H).mp hω.1.2
    have hc := cappedLevelHit_contact (hXc ω) (by rw [hX0]; exact ha.le) hh
    have hstop : stoppedProcess (itoVecCont B T f)
        (fun ω ↦ (ρ ω : WithTop ℝ≥0)) H ω = itoVecCont B T f (ρ ω) ω := by
      have ht : (ρ ω : WithTop ℝ≥0) ≤ (H : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr (cappedLevelHit_le X a H ω)
      rw [stoppedProcess_eq_of_ge (u := itoVecCont B T f)
        (τ := fun ω ↦ (ρ ω : WithTop ℝ≥0)) (i := H) (ω := ω) ht]
      rfl
    have hival : σ * itoVecCont B T g H ω = a := by
      rw [show itoVecCont B T g H ω = stoppedProcess (itoVecCont B T f)
        (fun ω ↦ (ρ ω : WithTop ℝ≥0)) H ω from hi H, hstop]
      exact (hx (ρ ω)).symm.trans hc
    have henergy : (sqIntegral H (fun z j ↦ g j z) ω).toReal ≤ V := by
      have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hq H hH).trans hω.2)
      simpa only [ENNReal.toReal_ofReal hV.le] using hr
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hθval : θ * itoVecCont B T g H ω = l * a := by
      calc
        _ = l * (σ * itoVecCont B T g H ω) := by dsimp [θ]; ring
        _ = _ := by rw [hival]
    rw [hθ2, hθval]
    rw [← hexp]
    nlinarith [mul_le_mul_of_nonneg_left henergy (sq_nonneg l)]
  have hbudget : ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) * μ F ≤ μ A := by
    calc
      _ = ∫⁻ _ω in F, ENNReal.ofReal (Real.exp (a ^ 2 / (2 * V))) ∂μ := by
        rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in F, Z ω ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hbound, ae_restrict_mem hF] with ω hb hω
        exact hb hω
      _ ≤ ∫⁻ ω in A, Z ω ∂μ := lintegral_mono_set fun _ hω ↦ hω.1.1
      _ ≤ μ A := setLIntegral_itoVecCont_exp_le hB hH g hA hgoff θ
  have hr := ENNReal.toReal_mono (measure_ne_top μ A) hbudget
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  change Real.exp (a ^ 2 / (2 * V)) * μ.real F ≤ μ.real A at hr
  have hFbound : μ.real F ≤ Real.exp (-a ^ 2 / (2 * V)) * μ.real A := by
    have hd : μ.real F ≤ μ.real A / Real.exp (a ^ 2 / (2 * V)) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hr)
    calc
      _ ≤ μ.real A / Real.exp (a ^ 2 / (2 * V)) := hd
      _ = _ := by
        rw [show -a ^ 2 / (2 * V) = -(a ^ 2 / (2 * V)) by ring]
        simp only [div_eq_mul_inv, Real.exp_neg, mul_comm]
  apply le_trans _ hFbound
  apply ENNReal.toReal_mono (measure_ne_top μ F)
  apply measure_mono_ae
  filter_upwards [hXeq] with ω hx hω
  exact ⟨⟨hω.1, (levelHit_le_iff (hXc ω) a H).mpr (by
    obtain ⟨t, ht, ha⟩ := hω.2.1
    exact ⟨t, ht, (hx t).symm ▸ ha⟩)⟩, hω.2.2⟩

end ItoFiltration
end
end MindFormal
