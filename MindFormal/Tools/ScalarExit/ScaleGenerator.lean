import MindFormal.Tools.ScalarExit.Localization
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Filter Topology

/-- The scale function itself has zero OU generator. -/
theorem probability_generator (ν υ d a b z : ℝ) (hυ : υ ≠ 0) :
    deriv (probability (ν/(4*υ^2)) d a b) z*(ν*(d-z))+
      (1/2:ℝ)*deriv (deriv (probability (ν/(4*υ^2)) d a b)) z*(2*υ)^2 = 0 := by
  have hd : deriv (probability (ν/(4*υ^2)) d a b) =
      fun z ↦ density (ν/(4*υ^2)) d z/scale (ν/(4*υ^2)) d a b :=
    funext fun z ↦ (probability_derivative _ _ _ _ z).deriv
  rw [hd,(probability_second_derivative _ _ _ _ z).deriv]
  nlinarith [scale_ode ν υ d a b z hυ]

open scoped ContDiff in
/-- A globally bounded smooth test function agreeing with the scale function
on the stopped interval, with the same zero generator there. -/
theorem bounded_scale_test (ν υ d L : ℝ) (hυ : υ ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z, |z| ≤ L → f z = probability (ν/(4*υ^2)) d (-L) L z) ∧
      (∀ z, |z| ≤ L → deriv f z*(ν*(d-z))+(1/2:ℝ)*deriv (deriv f) z*(2*υ)^2 = 0) ∧
      ∃ C₀ C₁ C₂, (∀ z, |f z| ≤ C₀) ∧ (∀ z, |deriv f z| ≤ C₁) ∧
        ∀ z, |deriv (deriv f) z| ≤ C₂ := by
  obtain ⟨f,hf,_,he,C₀,C₁,C₂,h₀,h₁,h₂⟩ := smooth_extension
    (probability (ν/(4*υ^2)) d (-L) L) (probability_smooth _ _ _ _) L
  refine ⟨f,hf,fun z hz ↦ (he z hz).eq_of_nhds,?_,C₀,C₁,C₂,h₀,h₁,h₂⟩
  intro z hz
  rw [(he z hz).deriv_eq,(he z hz).deriv.deriv_eq]
  exact probability_generator ν υ d (-L) L z hυ
end
end MindFormal.ScalarExit
