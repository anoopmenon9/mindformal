import MindFormal.Tools.A695LearningValue.ExponentialTail
import MindFormal.Tools.DeterministicBrownianShift.TubePrice
import MindFormal.Tools.BrownianMaximal

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open DeterministicBrownianShift.Joint
open scoped NNReal BigOperators

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A finite original Brownian family has a Gaussian upper tail for the
joint compact-path supremum. Independence between the coordinates is not
needed for this union bound. -/
theorem source_path_norm_tail (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : 0 < H) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a ≤ ‖sourcePaths hB H ω‖} ≤
      (2*(Fintype.card J : ℝ))*Real.exp (-a^2/(2*H)) := by
  have hs : {ω | a ≤ ‖sourcePaths hB H ω‖} ⊆
      ⋃ j, {ω | ∃ t ≤ H, a ≤ |continuousSource hB j t ω|} := by
    intro ω hω
    simp only [mem_iUnion,mem_ofPred_eq]
    by_contra hnone
    push Not at hnone
    have hlt : ‖sourcePaths hB H ω‖ < a := by
      apply (pi_norm_lt_iff ha).mpr
      intro j
      apply (ContinuousMap.norm_lt_iff _ ha).mpr
      intro t
      exact hnone j t t.property.2
    exact (not_lt_of_ge hω) hlt
  apply (measureReal_mono hs).trans
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ j : J, 2*Real.exp (-a^2/(2*H)) := by
      apply Finset.sum_le_sum
      intro j _
      exact brownian_continuous_absolute
        (hB.brownian j).toIsPreBrownianReal.isBrownianReal_mk H hH a ha
    _ = _ := by simp; ring

/-- The small exponential-square moment used to remove the finite-state
localization in the native mean example. It follows from the original
Brownian maximal estimate and layer cake, without a moment premise. -/
theorem source_path_exponential_square (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (hH : 0 < H) :
    Integrable (fun ω ↦ Real.exp (‖sourcePaths hB H ω‖^2/(4*H))) μ := by
  have hHr : (0 : ℝ) < H := hH
  have hm : Measurable (fun ω ↦ ‖sourcePaths hB H ω‖^2) :=
    (sourcePaths_measurable hB H).norm.pow_const 2
  have ht (t : ℝ) (ht : 0 < t) :
      μ.real {ω | t ≤ ‖sourcePaths hB H ω‖^2} ≤
        (2*(Fintype.card J : ℝ))*Real.exp (-(1/(2*H))*t) := by
    have hs : {ω | t ≤ ‖sourcePaths hB H ω‖^2} =
        {ω | Real.sqrt t ≤ ‖sourcePaths hB H ω‖} := by
      ext ω
      have hsq := Real.sq_sqrt ht.le
      have hn := norm_nonneg (sourcePaths hB H ω)
      have hr := Real.sqrt_nonneg t
      change (t ≤ ‖sourcePaths hB H ω‖^2 ↔ Real.sqrt t ≤ ‖sourcePaths hB H ω‖)
      constructor
      · intro h
        apply (sq_le_sq₀ hr hn).mp
        rwa [hsq]
      · intro h
        have hh := (sq_le_sq₀ hr hn).mpr h
        rwa [hsq] at hh
    rw [hs]
    have hb := source_path_norm_tail hB H hH (Real.sqrt_pos.mpr ht)
    rw [Real.sq_sqrt ht.le] at hb
    convert hb using 1
    congr 2
    field_simp
  have hi := integrable_exp_of_exponential_tail hm (fun _ ↦ sq_nonneg _)
    (C := 1/(4*H)) (k := 1/(2*H))
    (by positivity) (by apply one_div_lt_one_div_of_lt (by positivity); nlinarith) ht
  convert hi using 1
  funext ω
  congr 1
  ring

end
end MindFormal.A695LearningValue
