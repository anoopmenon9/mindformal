/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Flow
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The continuous version of the localized flow** (P3-12 §1.1, P3-61 C.2). Each solution is
read as a random continuous path on `[0, H]`; the distance of two such paths is the running maximum
of their gap, so the flow's moment bound is a Kolmogorov condition with exponent `2m' + 2` and rate
`m' + 1`. Taking `m'` past the parameter dimension, the flow has, for each word, a modification
continuous in the parameter on every sample. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {N n p q m k : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

/-- The continuous path on `[0, H]` of a process with continuous paths. -/
def pathOn (H : ℝ≥0) {E : Type*} [TopologicalSpace E] (Z : ℝ≥0 → Ω → E)
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (ω : Ω) : C(HorizonTime (H : ℝ), E) :=
  ⟨fun t ↦ Z (t : ℝ).toNNReal ω, (hc ω).comp (continuous_real_toNNReal.comp
    continuous_subtype_val)⟩

theorem edist_pathOn (H : ℝ≥0) {E : Type*} [NormedAddCommGroup E] {Z Z' : ℝ≥0 → Ω → E}
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (hc' : ∀ ω, Continuous fun t ↦ Z' t ω) (ω : Ω) :
    edist (pathOn H Z hc ω) (pathOn H Z' hc' ω) = ⨆ r ≤ H, ‖Z r ω - Z' r ω‖ₑ := by
  rw [ContinuousMap.edist_eq_iSup]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun r hr ↦ ?_)
  · rw [edist_eq_enorm_sub]
    refine le_iSup₂_of_le (f := fun r (_ : r ≤ H) ↦ ‖Z r ω - Z' r ω‖ₑ) (t : ℝ).toNNReal ?_ le_rfl
    exact Real.toNNReal_le_iff_le_coe.mpr t.2.2
  · refine le_iSup_of_le ⟨(r : ℝ), r.2, by exact_mod_cast hr⟩ ?_
    simp [pathOn, edist_eq_enorm_sub]

theorem measurable_pathOn (H : ℝ≥0) {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {Z : ℝ≥0 → Ω → E}
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (hm : ∀ t, Measurable (Z t)) :
    Measurable (pathOn H Z hc) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  exact hm _

section Version

variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0)
  {μ : Measure Ω} [IsProbabilityMeasure μ] {B : Fin m → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

theorem flowDataConst_ne_top (m' : ℕ) : flowDataConst (k := k) I hI inp H U R m' ≠ ∞ := by
  have hP : (0 : ℝ) ≤ ((2 * m' + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hκ : stabKappa 2 m' (Idx N n p q) ≠ ∞ := by
    unfold stabKappa
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg hP (ENNReal.natCast_ne_top _))
  have hN : stabNoise m' (Fin m) ≠ ∞ := by
    unfold stabNoise
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top])) (ENNReal.pow_ne_top (by simp)))
  unfold flowDataConst
  refine ENNReal.mul_ne_top hκ (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top]), ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hP (by simp)) (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top]))
        (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top, ENNReal.add_eq_top])))⟩,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hN
      (ENNReal.pow_ne_top (by simp [ENNReal.mul_eq_top, ENNReal.add_eq_top])))⟩)

/-- The moment exponent's half, past the parameter dimension. -/
def kcHalf (N n p q k : ℕ) : ℕ := Fintype.card (ParIdx N n p q k)

include hB hnull in
/-- **The continuous version of the flow**: for each word, a modification of the solution paths
continuous in the parameter on every sample. -/
theorem exists_flowVersion (w : Fin k → Fin N) :
    ∃ Y : Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q),
      (∀ θ, Measurable (Y θ)) ∧
      (∀ θ, Y θ =ᵐ[μ] pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
        (flowSol_spec I hI inp H ρ U R hB hnull w θ).1) ∧
      ∀ ω, Continuous fun θ ↦ Y θ ω := by
  set m' := kcHalf N n p q k
  set X : Par N n p q k → Ω → C(HorizonTime (H : ℝ), St N n p q) := fun θ ↦
    pathOn H (flowSol I hI inp H ρ U R hB hnull w θ)
      (flowSol_spec I hI inp H ρ U R hB hnull w θ).1
  have hX : ∀ θ, Measurable (X θ) := fun θ ↦ measurable_pathOn H _ fun t ↦
    (((flowSol_spec I hI inp H ρ U R hB hnull w θ).2.1 t).mono (ℱ.le t)).measurable
  set M : ℝ≥0 := (flowDataConst (k := k) I hI inp H U R m' * flowExp I hI H U R m').toNNReal
  have hM : (M : ℝ≥0∞) = flowDataConst (k := k) I hI inp H U R m' * flowExp I hI H U R m' :=
    ENNReal.coe_toNNReal (ENNReal.mul_ne_top (flowDataConst_ne_top I hI inp H U R m')
      ENNReal.ofReal_ne_top)
  have hK : ∀ θ θ', ∫⁻ ω, edist (X θ ω) (X θ' ω) ^ (((2 * m' + 2 : ℕ) : ℝ)) ∂μ ≤
      M * edist θ θ' ^ (((m' + 1 : ℕ) : ℝ)) := by
    intro θ θ'
    simp only [X, edist_pathOn]
    rw [hM, edist_dist, dist_eq_norm, ENNReal.rpow_natCast]
    exact flowSol_moment I hI inp H ρ U R hB hnull m' w θ θ'
  exact exists_continuous_modification_field hX (by positivity)
    (by simp only [m', kcHalf]; push_cast; linarith) hK

end Version

end
end MindFormal.A1067NativeFlowKernel
