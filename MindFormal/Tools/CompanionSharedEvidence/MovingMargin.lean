import MindFormal.Tools.CompanionSharedEvidence.PromiseCodes

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section

def movingMargin {X V : Type*} (O : X → V → ℝ) (bar : ℝ) (x : X) (v : V) : ℝ :=
  O x v-bar

theorem moving_margin_change {X V : Type*} (O : X → V → ℝ)
    (bar₀ bar₁ : ℝ) (x₀ x₁ : X) (v₀ v₁ : V) :
    movingMargin O bar₁ x₁ v₁-movingMargin O bar₀ x₀ v₀ =
      O x₁ v₁-O x₀ v₀-(bar₁-bar₀) := by unfold movingMargin; ring

theorem margin_positive {actual reference error : ℝ}
    (bound : |actual-reference| ≤ error) (margin : error < reference) :
    0 < actual := by linarith [(abs_le.mp bound).1]

/-- Sufficiency is equivalent to an actual factorization of every tested
conditional family. No injectivity of a public payment average is presumed. -/
theorem code_sufficient_iff_factor {H C D : Type*}
    (code : H → C) (response : H → D → ℝ) :
    CodeSufficient code response ↔ ∃ factor : C → D → ℝ,
      ∀ h, response h = factor (code h) := by
  classical
  constructor
  · intro sufficient
    let factor : C → D → ℝ := fun c ↦ if h : ∃ x, code x = c then
      response h.choose else fun _ ↦ 0
    refine ⟨factor,?_⟩
    intro h
    have hex : ∃ x, code x = code h := ⟨h,rfl⟩
    dsimp only [factor]
    rw [dite_eq_left hex]
    exact sufficient h hex.choose hex.choose_spec.symm
  · rintro ⟨factor,hfactor⟩ h h' equal
    rw [hfactor h,hfactor h',equal]

end
end MindFormal.CompanionSharedEvidence
