import MindFormal.Chapters.Ch12.LeadConfidence.Certificate
import MindFormal.Chapters.Ch12.LeadConfidence.FamilyBill
import MindFormal.Example.LeadConfidence.FamilyMargins
import MindFormal.Example.LeadConfidence.FamilyNative
import MindFormal.Example.TaskPreparations.SourceFields
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators

set_option maxHeartbeats 1000000 in
-- The full coordinate coefficient and bracket calculations require additional elaboration steps.
/-- Polynomial majorants for every relation and both value kinds. -/
def familyWriterBill (r : ℝ) : WriterIndex 6 2 Unit → ℝ :=
  Sum.elim (fun _ ↦ 76*r^3) (fun _ ↦ 200*r^3)

set_option maxHeartbeats 1000000 in
-- The full coordinate coefficient and bracket calculations require additional elaboration steps.
/-- The full coefficient certificate is nonempty on the original moving
family. Its auxiliary parameters are positive; its focus and returned inputs
are native; no eventual path enclosure is supplied. -/
theorem family_certificate {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
    (hG : CompletedEquationGround G) (H R : ℝ≥0) (hHR : H ≤ R)
    {υ r : ℚ} (hυ : 0<υ) (hr : 0<r) (hr4 : (r:ℝ)<1/4)
    (d : ℝ) (hd : |d|<3/5)
    (closeW : (r:ℝ)^2+(H:ℝ)*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (closeV : (H:ℝ)*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ)) :
    let E := experiment G hG R hυ (sq_pos_of_pos hr) d hd
    ∃ good : Set Ω, MeasurableSet good ∧
      1-208*(H:ℝ)*(r:ℝ)^2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ stopTime ((E.supportHistory ω).hitTime false 0) H,
        InCorridorBox 0 2 2 (2*(r:ℝ)) (2*(r:ℝ)) ((E.supportHistory ω).state t) ∧
        (∀ i, |(E.supportHistory ω).target i t-normalizedTarget 1 (1/20) (baseline d) i| ≤
          7*(7*(r:ℝ)^2+24*(r:ℝ))) ∧
        ∀ c, |(E.supportHistory ω).driver t (innovationCoord c)-
          ∑ j,contrastLoading 0 1 (.inr (.inl 0)) (υ:ℝ) c j*
            BrownianFiltration.continuousSources G.brownian ω j t| ≤ auxiliarySize r c := by
  let E := experiment G hG R hυ (sq_pos_of_pos hr) d hd
  have := G.probability
  have hdata (ω : Ω) : (E.supportHistory ω).data=(familyMind hυ (sq_pos_of_pos hr)).drift := rfl
  have hground : E.ground=G := rfl
  have hσ (ω : Ω) : (E.supportHistory ω).data.activity.σ=1 := by norm_num [hdata,familyMind,nonlinearMind,RationalMind.toInstance,table,EquationInstance.drift]
  have hgap (ω : Ω) : (E.supportHistory ω).data.activity.g=1/20 := by norm_num [hdata,familyMind,nonlinearMind,RationalMind.toInstance,table,EquationInstance.drift]
  have hrr : 0<(r:ℝ) := by exact_mod_cast hr
  let τ := fun ω ↦ min ((E.supportHistory ω).hitTime false 0)
    (writerExit E.supportHistory writerCoord (writerCap (2*(r:ℝ)) (2*(r:ℝ))) ω)
  have ha := (family_brackets G hG H R hHR hυ (sq_pos_of_pos hr) d hd τ).and
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  obtain ⟨cap,hcapm,_,hcapP,hcap⟩ := finite_certificate_event G.μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun _ : Empty ↦ (∅:Set Ω)) (fun _ ↦ (0:ℝ))
    (by intro i; exact i.elim) ha
  norm_num only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,min_eq_right (by norm_num : (0:ℝ) ≤ 1),sub_zero] at hcap
  have hF (c : WriterIndex 6 2 Unit) : 0 ≤ familyWriterBill r c := by
    cases c <;> simp only [familyWriterBill,Sum.elim_inl,Sum.elim_inr] <;> positivity
  have hb (c : InnovationIndex 6 2 Unit) : 0 ≤ auxiliarySize r c := by
    rcases c with c | i <;> simp only [auxiliarySize,Sum.elim_inl,Sum.elim_inr]
    · exact hrr.le
    · split_ifs <;> positivity
  have hV (c : InnovationIndex 6 2 Unit) : 0 ≤ (auxiliarySize (r^2:ℚ) c)^2*(H:ℝ) := by positivity
  have hp (c : InnovationIndex 6 2 Unit)
      (hv : (auxiliarySize (r^2:ℚ) c)^2*(H:ℝ) ≠ 0) : 0<auxiliarySize r c := by
    rcases c with c | i <;> simp only [auxiliarySize,Sum.elim_inl,Sum.elim_inr] at *
    · exact hrr
    · split_ifs at * <;> simp_all
  have start (ω : Ω) : (E.supportHistory ω).state 0=fun c ↦ ((table υ (r^2)).start c : ℝ) :=
    experiment_start G hG R hυ (sq_pos_of_pos hr) d hd ω
  have inputprop (ω : Ω) (hω : ω ∈ cap) (t : ℝ≥0) (P : (Fin 6 → ℝ) → Prop)
      (hP : ∀ hist, P (input d (r^2:ℚ) t hist)) : P ((E.supportHistory ω).input t) := by
    apply TaskPreparations.actual_input_property E (hcapP ω hω).1.2 t.coe_nonneg P
    intro hist _
    exact hP (actionPast t hist)
  have co (ω : Ω) (hω : ω ∈ cap) (t : ℝ≥0) (_ht : t ≤ H)
      (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 (2*(r:ℝ)) (2*(r:ℝ)) s)
      (c : WriterIndex 6 2 Unit) :
      |assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (writerCoord c)| ≤ familyWriterBill r c := by
    apply inputprop ω hω t (fun u ↦ |assembledDrift (E.supportHistory ω).data u ((E.supportHistory ω).pulse t) s (writerCoord c)| ≤ familyWriterBill r c)
    intro hist
    have hh := family_polynomial_bounds hrr.le (by linarith : (r:ℝ) ≤ 1)
    rcases c with ⟨i,j⟩ | ⟨i,b,l⟩
    · have h := family_relation_bound hυ (sq_pos_of_pos hr) hd (by positivity)
        s box t hist ((E.supportHistory ω).pulse t) ((E.supportHistory ω).pulse_mem t) i j
      push_cast at h
      rw [hdata]
      simpa only [writerCoord,familyWriterBill,Sum.elim_inl,Rat.cast_pow] using h.trans hh.1
    · cases l
      have h := family_value_bound (d := d) hυ (sq_pos_of_pos hr)
        s box t hist ((E.supportHistory ω).pulse t) i b
      push_cast at h
      rw [hdata]
      simpa only [writerCoord,familyWriterBill,Sum.elim_inr,Rat.cast_pow] using h.trans hh.2.1
  have supports (ω : Ω) (hω : ω ∈ cap) (t : ℝ≥0) (_ht : t ≤ H)
      (s : MindState (Fin 6) 2 Unit Unit) (box : InCorridorBox 0 2 2 (2*(r:ℝ)) (2*(r:ℝ)) s) (i : Fin 6) :
      |assembledInputs (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s i-baseline d i| ≤ 7*(r:ℝ)^2+24*(r:ℝ) := by
    apply inputprop ω hω t (fun u ↦ |assembledInputs (E.supportHistory ω).data u ((E.supportHistory ω).pulse t) s i-baseline d i| ≤ 7*(r:ℝ)^2+24*(r:ℝ))
    intro hist
    have h := family_support_error hυ (sq_pos_of_pos hr) hd (by positivity)
      s box t hist ((E.supportHistory ω).pulse t) ((E.supportHistory ω).pulse_mem t) i
    rw [hdata]
    convert h using 1 ; push_cast ; ring
  obtain ⟨good,hgm,hgc,mass,bounds⟩ := own_coefficient_certificate E (H := H) (show H ≤ E.horizon from hHR) 0 1 (.inr (.inl 0)) (υ:ℝ)
    (a := 2/5) (X := 2) (Xr := 2) (W := 2*(r:ℝ)) (v := 2*(r:ℝ)) (by norm_num) le_rfl
    (familyWriterBill r) (auxiliarySize r) (fun c ↦ (auxiliarySize (r^2:ℚ) c)^2*(H:ℝ)) hF hb hV hp
    cap hcapm (ε := 0) (by rw [hground]; simpa using hcap)
    (fun ω _ t _ i hi ↦ family_answer_guard hυ (sq_pos_of_pos hr) _ i hi)
    (by
      intro ω _ i hi
      rw [start]
      rcases (show i=0 ∨ i=1 by simpa using hi) with rfl | rfl <;> norm_num [mindActivity,table,TaskPreparations.data])
    (by intro ω _ i l; rw [start]; norm_num [mindTrace,table,TaskPreparations.data])
    (by
      intro ω _ i hi
      have hi0 : i≠0 := by simpa using fun he ↦ hi (Or.inl he)
      have hi1 : i≠1 := by simpa using fun he ↦ hi (Or.inr he)
      rw [start]
      have hg : E.mind.activity.g=1/20 := by norm_num [E,experiment,nonlinearMind,RationalMind.toInstance,table]
      rw [hg]
      norm_num [mindActivity,table,TaskPreparations.data,hi0,hi1,auxiliarySize]
      linarith)
    co
    (by
      intro ω _ c
      rw [start]
      rcases c with ⟨i,j⟩ | ⟨i,b,l⟩
      · simpa [writerCoord,writerCap,familyWriterBill,auxiliarySize,table,TaskPreparations.data,
          abs_of_pos (sq_pos_of_pos hrr),mul_comm] using closeW
      · simpa [writerCoord,writerCap,familyWriterBill,auxiliarySize,table,TaskPreparations.data,mul_comm] using closeV)
    (baseline d) (fun _ ↦ 7*(r:ℝ)^2+24*(r:ℝ)) (fun i ↦ (baseline_bounds hd i).1) supports
    (fun ω hω c ↦ (hcapP ω hω).1.1 c)
  refine ⟨good,hgm,?_,fun ω hω t ht ↦ ⟨(bounds ω hω t ht).1,?_,(bounds ω hω t ht).2.2⟩⟩
  · have hprice := family_price hrr H
    push_cast at mass
    exact (show 1-208*(H:ℝ)*(r:ℝ)^2 ≤ 1-min 1 (0+∑ c,bracketPrice (auxiliarySize r c)
      ((auxiliarySize ((r:ℝ)^2) c)^2*H)) by linarith [min_le_right 1 (0+∑ c,
        bracketPrice (auxiliarySize r c) ((auxiliarySize ((r:ℝ)^2) c)^2*H))]).trans mass
  · intro i
    change |(E.supportHistory ω).target i t-normalizedTarget 1 (1/20) (baseline d) i| ≤ _
    rw [PhysicalGlobalData.target,hσ,hgap]
    apply baseline_target_error hd (show 0 ≤ 7*(r:ℝ)^2+24*(r:ℝ) by positivity) _
      (fun j ↦ (E.supportHistory ω).data.transform.nonneg _) _ i
    exact supports ω (hgc hω) t
      (ht.trans (WithTop.coe_le_coe.mp (by rw [coe_stopTime]; exact min_le_left _ _))) _ (bounds ω hω t ht).1

end
end MindFormal.LeadConfidence
