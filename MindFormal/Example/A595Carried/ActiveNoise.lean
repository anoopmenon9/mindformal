import MindFormal.Example.A595Carried.ActiveNative
import MindFormal.Example.PageBankNoise
import MindFormal.Example.PageRoleNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev NoiseRows := PageFamily.Billed 3 ⊕ (Fin 3 × Fin 2)

def noiseRow : NoiseRows → Coord
  | .inl d => PageFamily.billedRow d
  | .inr (i,b) => .inr (.inr (.inl (i,b,())))

theorem row_square (ε : ℝ) (d : NoiseRows) :
    loadNormSq (PageFamily.matrix ε (noiseRow d))=ε^2 := by
  rcases d with d | ⟨i,b⟩
  · exact PageFamily.billed_row_square ε d
  · simp [loadNormSq,PageFamily.matrix,noiseRow]

theorem row_nonzero {ε : ℝ} (hε : 0<ε) (d : NoiseRows) :
    PageFamily.matrix ε (noiseRow d)≠0 := by
  intro h
  have hs := row_square ε d
  rw [h] at hs
  norm_num [loadNormSq] at hs
  nlinarith

def constantNoise (ε ω : ℝ) : ConstantInstanceNoise (mind ε ω) :=
  ⟨PageFamily.matrix ε,amplitude_eq ε ω⟩

def noise : ℝ := 1/100000000

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (ω : ℝ)

def bad : Set Ω := (experiment B hB ε ω hε).ownExcursion noiseRow
  (fun _ ↦ allowance) (fun _ ↦ 0) horizon

/-- Nine links, three activities and six vector values are all billed.
Only the three exactly noiseless D4 rows are omitted from the union. -/
theorem noise_price : B.μ.real (bad B hB hε ω) ≤
    36*Real.exp (-(allowance^2/(2*ε^2*(horizon:ℝ)))) := by
  have h := (experiment B hB ε ω hε).ownExcursion_probability (constantNoise ε ω)
    noiseRow (fun _ ↦ allowance) (fun _ ↦ by norm_num [allowance])
    (isStoppingTime_const B.filtration (0:ℝ≥0)) horizon (by norm_num [horizon])
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,episodeExperiment,calendar,
      EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : NoiseRows ↦
      (constantNoise ε ω).matrix (noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact row_nonzero hε d
  change B.μ.real (bad B hB hε ω) ≤ _ at h
  rw [hf] at h
  simp only [constantNoise,row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith

theorem noise_price_numeric (ω : ℝ) :
    B.μ.real (bad B hB (show 0<noise by norm_num [noise]) ω) ≤ 1/1000000000 := by
  have h := noise_price B hB (show 0<noise by norm_num [noise]) ω
  norm_num [noise,allowance,horizon] at h
  have hl := Real.pow_div_factorial_le_exp (x:=(50:ℝ)) (by norm_num) 16
  have he : (36000000000:ℝ) ≤ Real.exp 50 := by norm_num at hl; linarith
  have hi : Real.exp (-50) ≤ (1/36000000000:ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  exact h.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by norm_num))

theorem noise_window : ∀ᵐ z ∂B.μ,z∉bad B hB hε ω →
    ∀ t : HorizonTime (horizon:ℝ),
      ‖(((experiment B hB ε ω hε).supportHistory z).toFinite horizon).driver t‖≤allowance := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB ε ω hε).own.data.toPhysicalNoiseData]
    with z hz hn t
  have htNN : (t:ℝ).toNNReal=⟨(t:ℝ),t.property.1⟩ :=
    Subtype.ext (Real.coe_toNNReal _ t.property.1)
  apply (pi_norm_le_iff_of_nonneg (by norm_num [allowance])).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB ε ω hε).driver_of_no_excursion noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inl (i,j)))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB ε ω hε).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,noiseRow,
      PageFamily.billedRow] using h
  · have h := (experiment B hB ε ω hε).driver_of_no_excursion noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inl (.inr i))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB ε ω hε).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,noiseRow,
      PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB ε ω hε).driver_of_no_excursion noiseRow
      (fun _ ↦ allowance) hz hn (r:=(t:ℝ)) (by simp) (.inr (i,b))
    simpa only [PhysicalGlobalData.toFinite,ContinuousMap.coe_mk,Real.norm_eq_abs,htNN,
      ((experiment B hB ε ω hε).supportHistory z).driver_zero,Pi.zero_apply,sub_zero,noiseRow] using h
  · have h := ((experiment B hB ε ω hε).supportHistory z).driver_trace
      ⟨(t:ℝ),t.property.1⟩ i l
    change |(((experiment B hB ε ω hε).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))| ≤ allowance
    change (((experiment B hB ε ω hε).supportHistory z).driver
      ⟨(t:ℝ),t.property.1⟩) (.inr (.inr (.inr (i,l))))=0 at h
    rw [h]
    norm_num [allowance]

end
end MindFormal.A595Carried.Active
