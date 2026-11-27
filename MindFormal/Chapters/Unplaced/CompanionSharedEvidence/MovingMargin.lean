import MindFormal.Chapters.Unplaced.CompanionSharedEvidence.NativeExecution
import MindFormal.Tools.CompanionSharedEvidence.MovingMargin
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open Set MeasureTheory Transactions A641Awareness
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- The exact margin uses both continuing arguments and both protocol bars.
The MC1.16 event bounds the full joint read by L_O E_H. A positive sign
requires that slack; actual winners retain every path/release/competitor
test in W and the same original-source bill. Statistical sufficiency is
exactly factorization of the specified conditional response families, with
no fixed value or quiet-attention assumption. Supplied proof steps: none. -/
@[clause "21.12" 6]
theorem result_21_12_6 (D : NativeComparisonData E H) (W : NativeComparisonWindows D) :
    (∀ (X V : Type*) (O : X → V → ℝ) (bar₀ bar₁ : ℝ) (x₀ x₁ : X) (v₀ v₁ : V),
      movingMargin O bar₁ x₁ v₁-movingMargin O bar₀ x₀ v₀ =
        O x₁ v₁-O x₀ v₀-(bar₁-bar₀)) ∧
    (∃ S, NativeComparisonCertificate D W S ∧
      ∀ ω ∈ S, ∀ t : HorizonTime H,
      ∀ (read : MindState (Fin N) n T Λ → ℝ) (ℓ : ℝ≥0), LipschitzWith ℓ read →
      ∀ bar : ℝ,
        |(read ((E.supportHistory ω).state t)-bar)-
          (read (referenceRestriction H (D.y ω) t)-bar)| ≤ ℓ*D.error ∧
        (ℓ*D.error < read (referenceRestriction H (D.y ω) t)-bar →
          0 < read ((E.supportHistory ω).state t)-bar)) ∧
    (∀ (Hist Code Test : Type*) (code : Hist → Code) (response : Hist → Test → ℝ),
      CodeSufficient code response ↔ ∃ factor : Code → Test → ℝ,
        ∀ h, response h = factor (code h)) := by
  refine ⟨fun _ _ ↦ moving_margin_change,?_,fun _ _ _ ↦ code_sufficient_iff_factor⟩
  obtain ⟨S,cert⟩ := native_comparison_certificate D W
  refine ⟨S,cert,?_⟩
  intro ω hω t read ℓ hl bar
  have bound := cert.2.2.2.2.2.1 ω hω t read ℓ hl
  have eq : (read ((E.supportHistory ω).state t)-bar)-
      (read (referenceRestriction H (D.y ω) t)-bar) =
      read ((E.supportHistory ω).state t)-read (referenceRestriction H (D.y ω) t) := by ring
  have marginBound : |(read ((E.supportHistory ω).state t)-bar)-
      (read (referenceRestriction H (D.y ω) t)-bar)| ≤ ℓ*D.error := by rwa [eq]
  exact ⟨marginBound,fun slack ↦ margin_positive marginBound slack⟩

end
end MindFormal.CompanionSharedEvidence
