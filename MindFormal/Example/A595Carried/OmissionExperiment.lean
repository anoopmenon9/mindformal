import MindFormal.Example.A595Carried.OmissionReference
import MindFormal.Example.PageBankNoise

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def noiseRow {N : ℕ} : Sources N → Coord N
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr iba) => .inr (.inr (.inl iba))

theorem row_square (N : ℕ) (P : Parameters) (ε : ℝ) (d : Sources N) :
    loadNormSq ((constantNoise N P ε).matrix (noiseRow d)) = ε^2 := by
  rcases d with ij | (i | iba) <;>
    simp [loadNormSq,constantNoise,CoholdingExample.constantNoise,
      CoholdingExample.rationalLoading,noiseRow,apply_ite]

theorem row_nonzero {N : ℕ} (P : Parameters) {ε : ℝ} (hε : 0 < ε) (d : Sources N) :
    (constantNoise N P ε).matrix (noiseRow d) ≠ 0 := by
  intro h
  have hs := row_square N P ε d
  rw [h] at hs
  norm_num [loadNormSq] at hs
  nlinarith

variable {N : ℕ} (P : Parameters) (D : Display N)
  {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Sources N))
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0 < ε) (H : ℝ≥0)

def experiment : StateExperiment Ω N 1 Unit Unit (Sources N) :=
  episodeExperiment (mind N P ε) (admission N P hε) B hB D.program
    (fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))) (start N)
    ⟨H,0,0,0⟩ (fun _ ↦ ε+1) (fun _ ↦ by positivity) (by
      intro z _ c
      change ∑ j, (ε*(CoholdingExample.rationalLoading c j : ℝ))^2 ≤ (ε+1)^2
      rcases c with ij | (i | (iba | il)) <;>
        simp [CoholdingExample.rationalLoading,apply_ite] <;> nlinarith)

theorem actual_initial (z : Ω) : ((experiment P D B hB hε H).supportHistory z).state 0 = 0 :=
  physicalGlobal_state_zero _

theorem actual_input (z : Ω)
    (hg : (experiment P D B hB hε H).own.data.toPhysicalNoiseData.Good z)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experiment P D B hB hε H).supportHistory z).input t = D.input t := by
  change (if (experiment P D B hB hε H).own.data.toPhysicalNoiseData.Good z then
    D.input (max t 0) else 0) = D.input t
  rw [ite_eq_left hg,max_eq_left ht]

def bad (b : ℝ) : Set Ω := (experiment P D B hB hε H).ownExcursion noiseRow
  (fun _ ↦ b) (fun _ ↦ 0) H

/-- Every original nontrace source is priced, including every vector III
coordinate. The deterministic D4 coordinates have exactly zero loading. -/
theorem noise_price (hH : 0 < H) {b : ℝ} (hb : 0 < b) :
    B.μ.real (bad P D B hB hε H b) ≤
      2*(N^2+2*N : ℝ)*Real.exp (-(b^2/(2*ε^2*(H : ℝ)))) := by
  have h := (experiment P D B hB hε H).ownExcursion_probability (constantNoise N P ε)
    noiseRow (fun _ ↦ b) (fun _ ↦ hb)
    (isStoppingTime_const B.filtration (0 : ℝ≥0)) H hH
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [experiment,episodeExperiment,EpisodeCalendar.boundary])
  have hf : Finset.univ.filter (fun d : Sources N ↦
      (constantNoise N P ε).matrix (noiseRow d) ≠ 0) = Finset.univ := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact row_nonzero P hε d
  change B.μ.real (bad P D B hB hε H b) ≤ _ at h
  rw [hf] at h
  simp only [row_square,Finset.sum_const,Finset.card_univ,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_mul] at h
  convert h using 1
  ring

theorem noise_window {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ z ∂B.μ,z ∉ bad P D B hB hε H b →
      ∀ t ∈ Icc (0 : ℝ) H,‖((experiment P D B hB hε H).supportHistory z).driver t.toNNReal‖ ≤ b := by
  filter_upwards [physicalBrownian_good_ae
    (experiment P D B hB hε H).own.data.toPhysicalNoiseData] with z hz hn t ht
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  rintro (ij | (i | (iba | il)))
  · have h := (experiment P D B hB hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r := t) (by simpa using ht) (.inl ij)
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment P D B hB hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow] using h
  · have h := (experiment P D B hB hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r := t) (by simpa using ht) (.inr (.inl i))
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment P D B hB hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow] using h
  · have h := (experiment P D B hB hε H).driver_of_no_excursion noiseRow
      (fun _ ↦ b) hz hn (r := t) (by simpa using ht) (.inr (.inr iba))
    simpa only [Real.norm_eq_abs,NNReal.coe_zero,Real.toNNReal_zero,
      ((experiment P D B hB hε H).supportHistory z).driver_zero,
      Pi.zero_apply,sub_zero,noiseRow] using h
  · have h := ((experiment P D B hB hε H).supportHistory z).driver_trace t.toNNReal il.1 il.2
    change ((experiment P D B hB hε H).supportHistory z).driver t.toNNReal
      (.inr (.inr (.inr il))) = 0 at h
    rw [h,norm_zero]
    exact hb

end
end MindFormal.A595Carried.Omission
