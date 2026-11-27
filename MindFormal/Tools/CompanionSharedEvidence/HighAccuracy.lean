import MindFormal.Tools.CompanionSharedEvidence.BinaryChannel

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set

theorem high_accuracy_trivial_common (tolerance : ℝ) (positive : 0 < tolerance) :
    ∃ C : BinaryReception,
      0 < C.disagreement ∧ 1-tolerance < C.law.real {x | x.2.1 = x.2.2} ∧
      1-tolerance < C.threshold ∧
      (∀ a b : Bool, CompanionSocial.supportPair C.law (fun x ↦ x.2.1)
        (fun x ↦ x.2.2) a b) ∧
      (∀ (L : Type*) (f g : Bool → L) (U : BinaryReception.World → L),
        (fun x ↦ f x.2.1) =ᵐ[C.law] U → (fun x ↦ g x.2.2) =ᵐ[C.law] U →
        ∃ v, (∀ a, f a = v) ∧ (∀ b, g b = v) ∧ U =ᵐ[C.law] fun _ ↦ v) ∧
      (posterior C.law (BinaryReception.partition false) BinaryReception.sourceOne
        (true,true,true) ≠ 0) := by
  let e := min (tolerance/2) (1/4)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have hehalf : e < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have hetol : e < tolerance := (min_le_left _ _).trans_lt (by linarith)
  let C : BinaryReception := ⟨e,0,he.le,le_rfl,hehalf,by norm_num⟩
  have hd : C.disagreement = e := by simp [C,BinaryReception.disagreement]
  have ht : C.threshold = 1-e := by
    dsimp [BinaryReception.threshold]
    rw [hd]
    change min (min (1-e) (1-0)) (1-e) = 1-e
    rw [sub_zero]
    rw [min_eq_left (show 1-e ≤ 1 by linarith),min_self]
  refine ⟨C,by simpa only [hd] using he,?_,?_,C.positive_report_pairs (by rwa [hd]),?_,?_⟩
  · rw [C.report_table.2.2.2.2.1,hd]; linarith
  · rw [ht]; linarith
  · intro L f g U hl hr
    exact CompanionSocial.full_support_common_constant C.law (fun x ↦ x.2.1)
      (fun x ↦ x.2.2) (C.positive_report_pairs (by rwa [hd])) f g U hl hr
  · rw [C.posterior_source]
    change 1-e ≠ 0
    linarith

end
end MindFormal.CompanionSharedEvidence
