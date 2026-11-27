import MindFormal.Example.PageFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Source
noncomputable section
open Set

def withAttention {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (a : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with reads := {I.reads with attention := ⟨fun z ↦ PageFamily.score a z.val,
    (PageFamily.score_regular a).continuous.comp continuous_subtype_val⟩}}

theorem withAttention_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {a : ℝ} (ha : 0<a) : InstanceAdmission (withAttention I a) := by
  exact {A with
    attention_bounded_lipschitz := PageFamily.score_bounded_regular a
    attention_lipschitz := (PageFamily.score_regular a).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    attention_growth := PageFamily.score_growth ha
    attention_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    attention_value_monotone := PageFamily.score_value_monotone ha}

def withOutput {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (a : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with reads := {I.reads with output := ⟨fun z ↦ PageFamily.score a z.val,
    (PageFamily.score_regular a).continuous.comp continuous_subtype_val⟩}}

theorem withOutput_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {a : ℝ} (ha : 0<a) : InstanceAdmission (withOutput I a) := by
  exact {A with
    output_bounded_lipschitz := PageFamily.score_bounded_regular a
    output_lipschitz := (PageFamily.score_regular a).comp
      (LipschitzWith.subtype_val _).locallyLipschitz
    output_growth := PageFamily.score_growth ha
    output_activity_monotone := fun _ _ _ h ↦ add_le_add h le_rfl
    output_value_monotone := PageFamily.score_value_monotone ha}

end
end MindFormal.A595Carried.Source
