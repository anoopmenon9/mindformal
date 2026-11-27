import MindFormal.Tools.A695LearningValue.OUCentered

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open DeterministicBrownianShift.Joint
open scoped NNReal

/-- Strict shift comparison of a positive-level running maximum. The
entering activity stays in the equation and reflection remains minimal. -/
theorem ou_maximum_strict_linear (H : ℝ≥0) {a γ α : ℝ}
    (ha : 0 ≤ a) (hγ : 0 < γ) (hα : 0 < α) (haα : a < α)
    (v : C(HorizonTime (H : ℝ), ℝ)) (hv : v ⟨0, le_rfl, H.coe_nonneg⟩ = 0)
    (w : C(Icc (0 : ℝ≥0) H, ℝ)) {θ φ : ℝ} (hθφ : θ < φ)
    (hmax : pathMaximum (centeredOU H a γ v (w + linearPath H θ)) = α) :
    α < pathMaximum (centeredOU H a γ v (w+linearPath H φ)) := by
  let f := ouInput H a γ v (centerPath H (w+linearPath H θ))
  let g := ouInput H a γ v (centerPath H (w+linearPath H φ))
  let d : C(HorizonTime (H : ℝ), ℝ) := ⟨fun t ↦ Real.exp (-1*t),by fun_prop⟩
  let h : HorizonTime (H : ℝ) → ℝ := fun t ↦ γ*(φ-θ)*(Real.exp (t : ℝ)-1)
  have hc : 0 < γ*(φ-θ) := mul_pos hγ (sub_pos.mpr hθφ)
  have heq (t : HorizonTime (H : ℝ)) : g t=f t+h t := by
    dsimp only [f,g]
    rw [center_linear,center_linear,ouInput_linear_shift,ouInput_linear_shift]
    dsimp only [h]
    ring
  have hinc : StrictMono h := by
    intro s t hst
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr hst) 1) hc
  have hp (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ)) : 0 < h t :=
    mul_pos hc (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))
  have hstart : (d*floorReflection f) ⟨0,le_rfl,H.coe_nonneg⟩ < α := by
    change centeredOU H a γ v (w+linearPath H θ) ⟨0,le_rfl,H.coe_nonneg⟩ < α
    rw [centeredOU_initial H ha γ v hv]
    exact haα
  exact pathMaximum_strict_shift H.coe_nonneg f g d (fun _ ↦ Real.exp_pos _)
    h hinc hp heq hα hstart hmax

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Original finite-source positive-noise OU passage has no atom at a
positive level above its entering activity, for every deterministic
continuous accumulated forcing starting at zero. Both the measurable
maximum and the equivalent shift law are proved from the original ground. -/
theorem ou_maximum_no_atom (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J)
    {a γ α : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (hα : 0 < α) (haα : a < α)
    (v : C(HorizonTime (H : ℝ), ℝ)) (hv : v ⟨0, le_rfl, H.coe_nonneg⟩ = 0) :
    μ {ω | pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j))=α}=0 := by
  let X : ℝ → Ω → ℝ := fun θ ω ↦
    pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j+linearPath H θ))
  have h0 : linearPath H 0=0 := by ext t; simp [linearPath]
  have hm (θ : ℝ) : Measurable (X θ) :=
    (pathMaximum_continuous (H : ℝ)).measurable.comp
      ((centeredOU_measurable H a γ v).comp
        (((measurable_pi_apply j).comp (sourcePaths_measurable hB H)).add measurable_const))
  have hs : ∀ ω θ φ,θ < φ → X θ ω=α → α < X φ ω := by
    intro ω θ φ hlt hx
    exact ou_maximum_strict_linear H ha hγ hα haα v hv (sourcePaths hB H ω j) hlt hx
  let S : Set (J → C(Icc (0 : ℝ≥0) H, ℝ)) :=
    {p | pathMaximum (centeredOU H a γ v (p j))=α}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((pathMaximum_continuous (H : ℝ)).measurable.comp
      ((centeredOU_measurable H a γ v).comp (measurable_pi_apply j))) measurable_const
  have hn (θ : ℝ) : μ {ω | X θ ω=α}=0 ↔ μ {ω | X 0 ω=α}=0 := by
    have hh := linear_shift_null_iff hB H θ S hS
    change μ {ω | pathMaximum
      (centeredOU H a γ v (sourcePaths hB H ω j+linearPath H θ))=α}=0 ↔
      μ {ω | pathMaximum (centeredOU H a γ v (sourcePaths hB H ω j))=α}=0 at hh
    simpa only [X,h0,add_zero] using hh
  simpa only [X,h0,add_zero] using atom_zero_of_equivalent_shifts μ X α hm hs hn

end
end MindFormal.A695LearningValue
