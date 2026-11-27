import MindFormal.Example.A595Carried.ExactRecallComparison
import MindFormal.Example.A595Carried.ActiveNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.ExactRecall
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def failure : ℝ := 36*Real.exp (-20)

theorem failure_numeric : failure<(7.5e-8:ℝ) := by
  have h1 : (1957/720:ℝ)≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 7
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    exact h
  have h20 : (480000000:ℝ)< Real.exp 20 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1957/720) h1 20
    have he : Real.exp 1^20=Real.exp 20 := by rw [←Real.exp_nat_mul]; norm_num
    rw [he] at h
    exact (by norm_num : (480000000:ℝ)<(1957/720)^20).trans_le h
  have hn : Real.exp (-20)<(1:ℝ)/480000000 := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (Real.exp_pos 20) (by norm_num : (0:ℝ)<480000000)).mpr h20
  unfold failure
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (high : Bool)

def bad : Set Ω := (experiment B hB high).ownExcursion Active.noiseRow
  (fun _ ↦ allowance) (fun _ ↦ 0) horizon

/-- All eighteen original nontrace rows, including the six vector-value
rows, receive the printed allowance. D4 has exactly zero loading. -/
theorem noise_price : B.μ.real (bad B hB high)≤ failure := by
  have h := (experiment B hB high).ownExcursion_probability (constantNoise noise)
    Active.noiseRow (fun _ ↦ allowance) (fun _ ↦ by norm_num [allowance])
    (isStoppingTime_const B.filtration (0:ℝ≥0)) horizon (by norm_num [horizon])
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,episodeExperiment,EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : Active.NoiseRows ↦
      (constantNoise noise).matrix (Active.noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact Active.row_nonzero (by norm_num [noise]) d
  change B.μ.real (bad B hB high)≤_ at h
  rw [hf] at h
  simp only [constantNoise,Active.row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  norm_num [noise,allowance,horizon,failure] at h ⊢
  nlinarith

theorem noise_window : ∀ᵐ z ∂B.μ,z∉bad B hB high →
    ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB high).supportHistory z).toFinite horizon).driver t‖≤ allowance := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with z hz hn t
  have htNN : (t:ℝ).toNNReal=⟨(t:ℝ),t.property.1⟩ :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1)
  apply (pi_norm_le_iff_of_nonneg (by norm_num [allowance])).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB high).driver_of_no_excursion Active.noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inl (i,j)))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB high).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,
      Active.noiseRow,PageFamily.billedRow] using h
  · have h := (experiment B hB high).driver_of_no_excursion Active.noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inr i))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB high).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,
      Active.noiseRow,PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB high).driver_of_no_excursion Active.noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inr (i,b))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB high).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,
      Active.noiseRow] using h
  · have h := ((experiment B hB high).supportHistory z).driver_trace ⟨(t:ℝ),t.property.1⟩ i l
    change |(((experiment B hB high).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))|≤ allowance
    change (((experiment B hB high).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))=0 at h
    rw [h]
    norm_num [allowance]

theorem actual_corridor (z : Ω)
    (hg : (experiment B hB high).own.data.toPhysicalNoiseData.Good z)
    (hw : ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB high).supportHistory z).toFinite horizon).driver t‖≤ allowance) :
    ∀ t : HorizonTime (horizon:ℝ),
      ‖((experiment B hB high).supportHistory z).state t-(reference high).path t‖≤
        stateError allowance := by
  apply global_corridor _ high rfl (actual_initial B hB high z)
    (fun _ hs ↦ actual_return B hB high z hg ⟨hs.1,hs.2.le⟩)
    (fun _ hs ↦ actual_pulse B hB high z ⟨hs.1.le,hs.2.le⟩)
    (by norm_num [allowance]) le_rfl hw

end
end MindFormal.A595Carried.ExactRecall
