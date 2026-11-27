import MindFormal.Example.A595Carried.CycleActualWorld
import MindFormal.Example.PageBankNoise
import MindFormal.Example.PageRoleNoise

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev NoiseRows := PageFamily.Billed 2 ⊕ (Fin 2 × Fin 2)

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

def constantNoise (ε : ℝ) : ConstantInstanceNoise (mind ε) :=
  ⟨PageFamily.matrix ε,amplitude_eq ε⟩

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (H : ℝ≥0) (b : ℝ)

def bad : Set Ω := (experiment B hB ε hε H).ownExcursion noiseRow
  (fun _ ↦ b) (fun _ ↦ 0) H

/-- All four W, two activity and four vector-value innovations are paid.
The two D4 rows are exactly noiseless. -/
theorem noise_price (hH : 0<H) (hb : 0<b) : B.μ.real (bad B hB hε H b)≤
    20*Real.exp (-(b^2/(2*ε^2*(H:ℝ)))) := by
  have h := (experiment B hB ε hε H).ownExcursion_probability (constantNoise ε)
    noiseRow (fun _ ↦ b) (fun _ ↦ hb)
    (isStoppingTime_const B.filtration (0:ℝ≥0)) H hH
    (Filter.Eventually.of_forall fun _ ↦ by simp [experiment,episodeExperiment,EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : NoiseRows ↦
      (constantNoise ε).matrix (noiseRow d)≠0)=Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact row_nonzero hε d
  change B.μ.real (bad B hB hε H b)≤ _ at h
  rw [hf] at h
  simp only [constantNoise,row_square,Finset.sum_const,Finset.card_univ,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at h
  nlinarith

theorem noise_window (hb : 0≤ b) : ∀ᵐ z ∂B.μ,z∉bad B hB hε H b →
    ∀ t∈Icc (0:ℝ) H,∀ c : Coord,
      |((experiment B hB ε hε H).supportHistory z).driver t.toNNReal c|≤ b := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB ε hε H).own.data.toPhysicalNoiseData]
    with z hz hn t ht
  rintro (⟨i,j⟩ | (i | (⟨i,b',τ⟩ | ⟨i,l⟩)))
  · have h := (experiment B hB ε hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r:=t) (by simpa using ht) (.inl (.inl (i,j)))
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment B hB ε hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow,PageFamily.billedRow] using h
  · have h := (experiment B hB ε hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r:=t) (by simpa using ht) (.inl (.inr i))
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment B hB ε hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow,PageFamily.billedRow] using h
  · cases τ
    have h := (experiment B hB ε hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r:=t) (by simpa using ht) (.inr (i,b'))
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment B hB ε hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow] using h
  · have h := ((experiment B hB ε hε H).supportHistory z).driver_trace t.toNNReal i l
    change ((experiment B hB ε hε H).supportHistory z).driver t.toNNReal
      (.inr (.inr (.inr (i,l))))=0 at h
    rw [h,abs_zero]
    exact hb

end
end MindFormal.A595Carried.Cycle
