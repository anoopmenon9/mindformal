import MindFormal.Chapters.Ch04.A695LogicPaper.TC7SmallObstruction

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set MindFormal.OmissionTests

/-- Even this single-point derivative test is necessary for TC1 on an
enclosure containing the interior examination reference. The activity
sections retain the whole outgoing column's effect on the pool. -/
def SinglePointGrowth (d : MindDriftData (Fin 6) 1 Unit Unit) : Prop :=
  ∃ μ1 μ2 γ1 γ2 : ℝ,0<μ1 ∧ 0<μ2 ∧ 0<γ1 ∧ 0<γ2 ∧
    -μ1 ≤ deriv (fun x ↦ assembledDrift d 0 (heldMode (some 0))
      (examinationActivitySection smallInterior 0 x) (.inr (.inl 0))) (tc7Levels 0) ∧
    γ1 ≤ deriv (fun w ↦ assembledDrift d 0 (heldMode (some 0))
      (examinationRelationSection smallInterior 0 2 w) (.inr (.inl 0)))
        (mindRelation smallInterior 0 2) ∧
    γ2 ≤ deriv (fun x ↦ assembledDrift d 0 (heldMode (some 0))
      (examinationActivitySection smallInterior 0 x) (.inl (0,2))) (tc7Levels 0) ∧
    -μ2 ≤ deriv (fun w ↦ assembledDrift d 0 (heldMode (some 0))
      (examinationRelationSection smallInterior 0 2 w) (.inl (0,2)))
        (mindRelation smallInterior 0 2) ∧ μ1*μ2<γ1*γ2

/-- The obstruction is fixed before choosing either relaxation rate or
positive noise. It rules out every valid derivative-bound selection. -/
theorem small_transform_no_growth :
    ∃ ε0>0,∀ ε,∀ he : ε∈Ioc (0 : ℝ) ε0,∀ ν lam : ℚ,
      ∀ hν : 0<ν,∀ hlam : 0<lam,∀ noise : ℝ,
      ¬SinglePointGrowth (smallInstance hν hlam ε he.1 noise).drift := by
  obtain ⟨ε0,h0,ho⟩ := small_no_supercritical_test
  refine ⟨ε0,h0,?_⟩
  intro ε he ν lam hν hlam noise h
  obtain ⟨μ1,μ2,γ1,γ2,_,_,hγ1,hγ2,hx,hw,hcx,hcw,hstrict⟩ := h
  exact ho ε he ν lam hν hlam noise μ1 μ2 γ1 γ2 hγ1 hγ2 hx hw hcx hcw hstrict

end
end MindFormal.A695LogicPaper.TC7
