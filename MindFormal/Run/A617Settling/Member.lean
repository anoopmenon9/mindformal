import MindFormal.Run.AdmittedGroup
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Measurability of the original member path and encountered input.
The member's world is the actual group's progressive input, independent
of the counterfactual own-history argument. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

theorem group_input_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : ℝ≥0 × Ω ↦ (E.data.globalData p.2).input p.1 a) :=
  progressive_vector_joint E.ground.filtration _
    ((physicalGroup_adapted_stopping E.data).2.2.2.2.2 a)

theorem member_path_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : ℝ≥0 × Ω ↦
      ((E.member a).data.toPhysicalBrownianData.globalData p.2).path p.1) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun t ω ↦ ((E.member a).data.toPhysicalBrownianData.globalData ω).path t)
  · intro ω
    exact ((E.member a).data.toPhysicalBrownianData.globalData ω).path.continuous
  · intro t
    exact (physicalBrownian_adapted_stopping
      (E.member a).data.toPhysicalBrownianData).1 t |>.mono (E.ground.filtration.le t) le_rfl

theorem member_input_formula (E : AdmittedGroup Ω A N n T Λ J) (a : A) (ω : Ω) (t : ℝ) :
    ((E.member a).data.toPhysicalBrownianData.globalData ω).input t =
      if (E.member a).data.toPhysicalBrownianData.Good ω then
        (E.data.globalData ω).input t.toNNReal a else 0 := by
  change (if (E.member a).data.toPhysicalBrownianData.Good ω then
    (E.data.globalData ω).input (max t 0).toNNReal a else 0) = _
  congr 1
  congr 1
  ext
  simp only [Real.coe_toNNReal', max_assoc, max_self]

theorem member_input_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : ℝ≥0 × Ω ↦
      ((E.member a).data.toPhysicalBrownianData.globalData p.2).input p.1) := by
  classical
  have hg : MeasurableSet {ω | (E.member a).data.toPhysicalBrownianData.Good ω} :=
    (E.ground.filtration.le 0) _
      (physicalBrownian_good_measurable (E.member a).data.toPhysicalBrownianData)
  have h : Measurable (fun p : ℝ≥0 × Ω ↦
      if (E.member a).data.toPhysicalBrownianData.Good p.2 then
        (E.data.globalData p.2).input p.1 a else (0 : Fin (N a) → ℝ)) :=
    Measurable.ite (hg.preimage measurable_snd)
      (group_input_joint E a) measurable_const
  convert h using 1
  funext p
  rw [member_input_formula, Real.toNNReal_coe]

theorem member_input_identification (E : AdmittedGroup Ω A N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a (t : ℝ≥0),
      ((E.member a).data.toPhysicalBrownianData.globalData ω).input t =
        (E.data.globalData ω).input t a := by
  filter_upwards [ae_all_iff.mpr (fun a ↦
    physicalBrownian_good_ae (E.member a).data.toPhysicalBrownianData)] with ω hω a t
  rw [member_input_formula, ite_eq_left (hω a), Real.toNNReal_coe]

theorem member_realPath_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : ℝ × Ω ↦
      ((E.member a).data.toPhysicalBrownianData.globalData p.2).realPath p.1) := by
  have he : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : ℝ≥0 × Ω ↦
    ((E.member a).data.toPhysicalBrownianData.globalData p.2).path p.1) ∘
      (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)))
  exact (member_path_joint E a).comp he

theorem member_realInput_joint (E : AdmittedGroup Ω A N n T Λ J) (a : A) :
    Measurable (fun p : ℝ × Ω ↦
      ((E.member a).data.toPhysicalBrownianData.globalData p.2).input p.1) := by
  have he : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have h := (member_input_joint E a).comp he
  convert h using 1
  funext p
  simp only [Function.comp_apply, member_input_formula, Real.toNNReal_coe]

end
end MindFormal.A617Settling
