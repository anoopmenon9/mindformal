import MindFormal.Chapters.Ch12.LeadConfidence.FamilyCertificate
import MindFormal.Example.LeadConfidence.Nonanswer
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open scoped NNReal BigOperators

/-- The complete coefficient event also excludes the returned rating output
before the answer. No actual target or winner is supplied to this statement. -/
theorem family_decision_event {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hHR : H ≤ R)
    {υ r : ℚ} (hυ : 0<υ) (hr : 0<r) (hr4 : (r:ℝ)<1/4)
    (d : ℝ) (hd : |d|<3/5)
    (closeW : (r:ℝ)^2+(H:ℝ)*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (closeV : (H:ℝ)*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (exclude : 219*(r:ℝ)<2/5) :
    let E := experiment G hG R hυ (sq_pos_of_pos hr) d hd
    ∃ good : Set Ω, MeasurableSet good ∧ 1-208*(H:ℝ)*(r:ℝ)^2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ stopTime ((E.supportHistory ω).hitTime false 0) H,
        |(E.supportHistory ω).target 0 t-(3/5+d)/2| ≤ 217*(r:ℝ) ∧
        |(E.supportHistory ω).target 1 t-(3/5-d)/2| ≤ 217*(r:ℝ) ∧
        |(E.supportHistory ω).driver t (.inr (.inl 0))-
          (υ:ℝ)*BrownianFiltration.continuousSources G.brownian ω (.inr (.inl 0)) t| ≤ 0 ∧
        |(E.supportHistory ω).driver t (.inr (.inl 1))+
          (υ:ℝ)*BrownianFiltration.continuousSources G.brownian ω (.inr (.inl 0)) t| ≤ 0 ∧
        ∀ i, i ∉ ({0,1}:Set (Fin 6)) →
          (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i<0 := by
  let E := experiment G hG R hυ (sq_pos_of_pos hr) d hd
  have hrr : 0<(r:ℝ) := by exact_mod_cast hr
  have htarg := (family_polynomial_bounds hrr.le (by linarith : (r:ℝ) ≤ 1)).2.2
  obtain ⟨good,hm,mass,bounds⟩ := family_certificate G hG H R hHR hυ hr hr4 d hd closeW closeV
  refine ⟨good,hm,mass,fun ω hω t ht ↦ ?_⟩
  have hb := bounds ω hω t ht
  have btargets := baseline_targets hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← btargets.2.1]
    exact (hb.2.1 0).trans htarg
  · rw [← btargets.2.2.1]
    exact (hb.2.1 1).trans htarg
  · simpa [innovationCoord,contrast_sum,auxiliarySize] using hb.2.2 (.inr 0)
  · simpa [innovationCoord,contrast_sum,auxiliarySize,sub_neg_eq_add] using hb.2.2 (.inr 1)
  · intro i hi
    have hn (i : Fin 6) (hi : i ∉ ({0,1}:Set (Fin 6))) :
        mindActivity ((E.supportHistory ω).state t) i ≤ 217*(r:ℝ)+2*(r:ℝ) := by
      have hi0 : i≠0 := fun he ↦ hi (by simp [he])
      have hi1 : i≠1 := fun he ↦ hi (by simp [he])
      have hc := nonanswer_activity_cap (E.supportHistory ω)
        (stopTime ((E.supportHistory ω).hitTime false 0) H) i (M := 217*(r:ℝ)) (b := (r:ℝ))
        (fun s hs ↦ by
          have hh := ((bounds ω hω s hs).2.1 i).trans htarg
          rw [btargets.2.2.2 i hi0 hi1,sub_zero] at hh
          exact le_trans (le_abs_self _) hh)
        (fun s hs ↦ by simpa [innovationCoord,contrast_sum,auxiliarySize,hi0,hi1] using
          (bounds ω hω s hs).2.2 (.inr i)) t ht
      have hstart := experiment_start G hG R hυ (sq_pos_of_pos hr) d hd ω
      rw [hstart] at hc
      simpa [mindActivity,table,TaskPreparations.data,hi0,hi1,max_eq_right (by positivity : 0 ≤ 217*(r:ℝ))] using hc
    change (familyMind hυ (sq_pos_of_pos hr)).reads.guards false _ i<0
    apply family_exclude hυ (sq_pos_of_pos hr) _ (η := 31*(r:ℝ)) (r := (r:ℝ))
      (by linarith)
    · intro j hj
      convert hn j hj using 1 <;> first | rfl | ring
    · exact hi

end
end MindFormal.LeadConfidence
