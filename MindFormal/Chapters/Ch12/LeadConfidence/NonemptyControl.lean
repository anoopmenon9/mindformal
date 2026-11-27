import MindFormal.Chapters.Ch12.LeadConfidence.Control
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Judgment
open scoped NNReal BigOperators

/-- At every reporting horizon beyond the printed decision cap, the source
moving family has positive parameters satisfying the full closure and error
bill. The original declared report bridge then yields both actual margins. -/
theorem nonempty_moving_control {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω LC) (hG : CompletedEquationGround G) (R : ℝ≥0) (hR : 300 ≤ R) :
    ∃ r : ℚ, ∃ hr : 0<r, (r:ℝ)<1/4 ∧ 208*300*(r:ℝ)^2<1/20000 ∧
    let E := controlExperiment G hG R hr
    ∀ (rep : Bool → Set Ω) (_hrepm : ∀ b, MeasurableSet (rep b))
    (_rep_mass : ∀ b, 1-(1/10000-208*300*(r:ℝ)^2) ≤ G.μ.real (rep b))
    (slot : Bool → Ω → ℕ) (ell : Bool → Fin 6 → ℝ) (band : Bool → Set (Fin 6))
    (delay : Bool → ℝ) (_slot_measurable : ∀ b, Measurable (slot b))
    (_range : ∀ b k, k ∈ band b → ell b k ∈ Icc (1/2:ℝ) 1)
    (_report : ∀ b ω, ω ∈ rep b → ∀ t w,
      (((((E) b).supportHistory ω).native 300 false).search 0).event=some (t,w) →
      w ∈ ({0,1}:Set (Fin 6)) →
      ∃ tr k, ((E) b).supportRecord R false (slot b ω) ω=(tr,Sum.inl k) ∧ k ∈ band b ∧
        t ≤ tr ∧ tr ≤ t+delay b ∧
        |ell b k-ScalarExit.sourceScale (|mindActivity ((((E) b).supportHistory ω).state t) 0-
          mindActivity ((((E) b).supportHistory ω).state t) 1|)| ≤ 1/1000),
    let D := fun b ↦ feeCompleted ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (slot b) (band b) (delay b) ∩ (feeRating ((E) b) R (slot b) (ell b)) ⁻¹' Ioo (7/10) (8/10)
    let C := fun b ↦ {ω | (feeAnswerRecord ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 0}
    let gap := fun b ↦ (∫ ω in D b,feeRating ((E) b) R (slot b) (ell b) ω ∂G.μ)/G.μ.real (D b)-
      G.μ.real (D b ∩ C b)/G.μ.real (D b)
    (∀ b, 0<G.μ.real (D b)) ∧
      gap false ∈ Icc (22738/10^5:ℝ) (24652/10^5) ∧
      gap true ∈ Icc (17570/10^5:ℝ) (19471/10^5) ∧
      (3268/10^5:ℝ)<gap false-gap true := by
  obtain ⟨r,hr,hr4,hW,hV,hex,hT,hN⟩ := positive_control_parameters 300
  refine ⟨r,hr,hr4,by simpa using hN,?_⟩
  dsimp only
  intro rep hrepm rep_mass slot ell band delay slot_measurable range report
  exact moving_control_intervals G hG R hr hR hr4 (by simpa using hW) (by simpa using hV)
    hex hT rep hrepm rep_mass slot ell band delay slot_measurable range report

end
end MindFormal.LeadConfidence
