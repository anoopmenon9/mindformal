import MindFormal.Chapters.Ch12.LeadConfidence.FamilyIntervals
import MindFormal.Example.LeadConfidence.ControlFamily
import MindFormal.Tools.ScalarExit.SourceScale
import MindFormal.Tools.ScalarExit.NumericEffects
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Judgment
open scoped NNReal BigOperators
section
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
  (hG : CompletedEquationGround G) (R : ℝ≥0) {r : ℚ} (hr : 0<r)
local notation "E" => controlExperiment G hG R hr

/-- The evaluated source control on the two original moving experiments.
The numerical reporting skill is the retained bridge with a separately
priced failure event; the native answer and all other errors are derived. -/
theorem moving_control_intervals (hR : (300:ℝ≥0) ≤ R) (hr4 : (r:ℝ)<1/4)
    (closeW : (r:ℝ)^2+300*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (closeV : 300*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (exclude : 219*(r:ℝ)<2/5) (allowance : 217*(r:ℝ) ≤ 1/1000)
    (rep : Bool → Set Ω) (hrepm : ∀ b, MeasurableSet (rep b))
    (rep_mass : ∀ b, 1-(1/10000-208*300*(r:ℝ)^2) ≤ G.μ.real (rep b))
    (slot : Bool → Ω → ℕ) (ell : Bool → Fin 6 → ℝ) (band : Bool → Set (Fin 6))
    (delay : Bool → ℝ) (slot_measurable : ∀ b, Measurable (slot b))
    (range : ∀ b k, k ∈ band b → ell b k ∈ Icc (1/2:ℝ) 1)
    (report : ∀ b ω, ω ∈ rep b → ∀ t w,
      (((((E) b).supportHistory ω).native 300 false).search 0).event=some (t,w) →
      w ∈ ({0,1}:Set (Fin 6)) →
      ∃ tr k, ((E) b).supportRecord R false (slot b ω) ω=(tr,Sum.inl k) ∧ k ∈ band b ∧
        t ≤ tr ∧ tr ≤ t+delay b ∧
        |ell b k-ScalarExit.sourceScale (|mindActivity ((((E) b).supportHistory ω).state t) 0-
          mindActivity ((((E) b).supportHistory ω).state t) 1|)| ≤ 1/1000) :
    let D := fun b ↦ feeCompleted ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
      (slot b) (band b) (delay b) ∩ (feeRating ((E) b) R (slot b) (ell b)) ⁻¹' Ioo (7/10) (8/10)
    let C := fun b ↦ {ω | (feeAnswerRecord ((E) b) R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 0}
    let gap := fun b ↦ (∫ ω in D b,feeRating ((E) b) R (slot b) (ell b) ω ∂G.μ)/G.μ.real (D b)-
      G.μ.real (D b ∩ C b)/G.μ.real (D b)
    (∀ b, 0<G.μ.real (D b)) ∧
      gap false ∈ Icc (22738/10^5:ℝ) (24652/10^5) ∧
      gap true ∈ Icc (17570/10^5:ℝ) (19471/10^5) ∧
      (3268/10^5:ℝ)<gap false-gap true := by
  let h : Bool → ℝ≥0 := fun b ↦ if b then 202/151 else 202/111
  have heps := ScalarExit.control_failure (ε₀ := 1/10000) le_rfl
  have priced (b : Bool) : 1/10000+ScalarExit.blockBill 1 (controlAdvantage b) (1/5) (1/5+2*(1/1000)) 300 (h b)<1 := by
    cases b
    · dsimp [controlAdvantage,h]
      norm_num only at *
      have hh := ScalarExit.hard_control_tail
      norm_num only at hh
      linarith
    · dsimp [controlAdvantage,h]
      norm_num only at *
      have hh := ScalarExit.easy_control_tail
      norm_num only at hh
      linarith
  have results (b : Bool) := family_intervals G hG 300 R (h b)
    (υ := 1/5) (by norm_num) hr (controlAdvantage b) (controlAdvantage_bound b)
    hR (by cases b <;> norm_num [h]) hr4 closeW closeV exclude allowance
    (by norm_num) (by norm_num) (rep b) (hrepm b) (rep_mass b)
    (slot b) (ell b) (band b) (Ioo (7/10) (8/10)) ScalarExit.sourceScale (5/4)
    ScalarExit.sourceScale_properties.2.2.2.2.lipschitzOnWith
    (ScalarExit.sourceScale_properties.2.2.2.1 (1/5)) (range b)
    (drep := 1/1000) (by norm_num) ScalarExit.sourceScale_bin (report b)
    (slot_measurable b) measurableSet_Ioo (by convert priced b using 1 ; norm_num)
  have hard := results false
  have easy := results true
  simp only [h,controlAdvantage,Bool.false_eq_true,ite_false,ite_true] at hard easy
  norm_num only [NNReal.coe_ofNat,NNReal.coe_div,ScalarExit.sourceScale_properties.2.1] at hard easy
  dsimp only
  refine ⟨fun b ↦ by simpa only [controlExperiment] using (results b).2.1,?_⟩
  apply ScalarExit.control_intervals heps.1 heps.2
  · convert hard.2.2.1 using 1 <;> norm_num [controlExperiment,controlAdvantage]
  · convert easy.2.2.1 using 1 <;> norm_num [controlExperiment,controlAdvantage]
  · convert hard.2.2.2.1 using 1 <;> norm_num [controlExperiment,controlAdvantage]
  · convert easy.2.2.2.1 using 1 <;> norm_num [controlExperiment,controlAdvantage]
  · convert hard.2.2.2.2.1 using 1 ; norm_num [controlExperiment,controlAdvantage]
  · convert easy.2.2.2.2.1 using 1 ; norm_num [controlExperiment,controlAdvantage]

end
end
end MindFormal.LeadConfidence
