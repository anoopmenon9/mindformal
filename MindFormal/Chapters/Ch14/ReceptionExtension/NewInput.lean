import MindFormal.Chapters.Ch14.ReceptionExtension.Family

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- RV1.5–9: at every requested positive failure allowance there are
strictly positive finite parameters for the specified received stream and
the base/scale-two-strength-twenty pair. Complete-state errors, both actual
score qualifications, strict contrasts, both native clocks, the joint
probability and the action-law distance are conclusions. The common state
coordinates and scores are identified with the actual transported run. -/
theorem admitted_new_input (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ h r e ε : ℝ, ∃ hε : 0 < ε, ∃ hh : 0 < h,
      0 < r ∧ r < 1/24 ∧ 0 < e ∧
      h < r/(4*commonB) ∧ h < margin/(24*commonL*commonB) ∧
      e*Real.exp (2*commonL*h) < r/4 ∧
      e*Real.exp (2*commonL*h) < margin*h/24 ∧
      min 1 (20*ε^2*h/e^2) < δ ∧
      (∀ m, InstanceAdmission (newMember m ε h hε hh G hG).mind) ∧
      (1-min 1 (20*ε^2*h/e^2) ≤ G.μ.real (noiseEvent G ε e ⟨2*h,by positivity⟩)) ∧
      (∀ᵐ ω ∂G.μ, ω∈noiseEvent G ε e ⟨2*h,by positivity⟩ → ∀ m : Bool,
        let D := (newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω
        let R := reference (strength m) ε h (strength_nonnegative m) hε hh
        (∀ t : HorizonTime (2*h), ‖D.state t-R.path t‖≤e*Real.exp (2*commonL*h)) ∧
        (∀ i, 1/2 < score (D.state (2*h)) i) ∧
        (if m then margin*h/4 < contrast (D.state (2*h))
          else contrast (D.state (2*h)) < -margin*h/4) ∧
        (∀ c, (newMember m ε h hε hh G hG).supportRecord
          ⟨2*h,by positivity⟩ c 1 ω=(2*h,Sum.inl (winner m)))) ∧
      (∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h →
        (((newMember m ε h hε hh G hG).supportHistory ω).path t).val=
        if m then UnitTransport.state 2
          (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
            ω).path t).val
        else (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val) ∧
      (∀ᵐ ω ∂G.μ, ∀ m, ∀ t : ℝ≥0, (t:ℝ) ≤ 2*h → ∀ c i,
        (newMember m ε h hε hh G hG).mind.reads.scores c
          (((newMember m ε h hε hh G hG).supportHistory ω).path t) i=
        score (((newExperiment (strength m) ε h (strength_nonnegative m) hε hh G hG).supportHistory
          ω).path t).val i) ∧
      (1-min 1 (20*ε^2*h/e^2) ≤ G.μ.real {ω | ∀ m c,
        (newMember m ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ c 1 ω=
          (2*h,Sum.inl (winner m))}) ∧
      1-2*min 1 (20*ε^2*h/e^2) ≤ Page.totalVariation
        (G.μ.map ((newMember false ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1))
        (G.μ.map ((newMember true ε h hε hh G hG).supportRecord ⟨2*h,by positivity⟩ false 1)) := by
  obtain ⟨h,r,e,ε,hh,hr,hr24,he,hε,hsmall,hgap,hclose,hnoise,hbill⟩ := positive_parameters δ hδ
  exact ⟨h,r,e,ε,hε,hh,hr,hr24,he,hsmall,hgap,hclose,hnoise,hbill,
    fun m ↦ (newMember m ε h hε hh G hG).admission,
    noiseEvent_probability G hG ε e h he hh,
    member_pathwise G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise,
    newMember_state ε h hε hh G hG,newMember_scores ε h hε hh G hG,
    member_probability G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise,
    member_law_separation G hG ε h r e hε hh hr hr24 he hsmall hgap hclose hnoise⟩

end
end MindFormal.ReceptionExtension
