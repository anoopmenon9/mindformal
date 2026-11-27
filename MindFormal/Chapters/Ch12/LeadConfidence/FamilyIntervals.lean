import MindFormal.Chapters.Ch12.LeadConfidence.FamilyDecision
import MindFormal.Chapters.Ch12.LeadConfidence.FiniteIntervals
import MindFormal.Chapters.Ch12.LeadConfidence.RecordMeasurability
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory Judgment ItoFiltration
open scoped NNReal BigOperators
section
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω LC)
  (hG : CompletedEquationGround G) (H R h : ℝ≥0) {υ r : ℚ}
  (hυ : 0<υ) (hr : 0<r) (d : ℝ) (hd : |d|<3/5)
local notation "E" => experiment G hG R hυ (sq_pos_of_pos hr) d hd

/-- Full OC1.16 for the admitted moving family. The report bridge has its
own charged failure event, and the target error may be enlarged to the
printed control's allowance. All writer and noise parameters stay positive. -/
theorem family_intervals (hHR : H ≤ R) (hh : 0<h) (hr4 : (r:ℝ)<1/4)
    (closeW : (r:ℝ)^2+(H:ℝ)*(76*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (closeV : (H:ℝ)*(200*(r:ℝ)^3)+(r:ℝ)<2*(r:ℝ))
    (exclude : 219*(r:ℝ)<2/5) {e ε₀ : ℝ} (allowance : 217*(r:ℝ) ≤ e)
    (interior : 2*e<1/5) (margin : 1/5+4*e<3/5)
    (rep : Set Ω) (hrepm : MeasurableSet rep)
    (rep_mass : 1-(ε₀-208*(H:ℝ)*(r:ℝ)^2) ≤ G.μ.real rep)
    (slot : Ω → ℕ) (ell : Fin 6 → ℝ) (band : Set (Fin 6)) (I : Set ℝ)
    (F : ℝ → ℝ) (LF : ℝ≥0) (lip : LipschitzOnWith LF F (Ici 0))
    (scale : F (1/5) ∈ Icc (1/2:ℝ) 1)
    (range : ∀ k ∈ band, ell k ∈ Icc (1/2:ℝ) 1)
    {drep delay : ℝ} (hdrep : 0 ≤ drep)
    (bin : Icc (F (1/5)-(2*LF*e+drep)) (F (1/5)+(2*LF*e+drep)) ⊆ I)
    (report : ∀ ω ∈ rep, ∀ t w,
      ((((E).supportHistory ω).native H false).search 0).event=some (t,w) →
      w ∈ ({0,1}:Set (Fin 6)) →
      ∃ tr k, (E).supportRecord R false (slot ω) ω=(tr,Sum.inl k) ∧ k ∈ band ∧
        t ≤ tr ∧ tr ≤ t+delay ∧
        |ell k-F (|mindActivity (((E).supportHistory ω).state t) 0-
          mindActivity (((E).supportHistory ω).state t) 1|)| ≤ drep)
    (slot_measurable : Measurable slot) (bin_measurable : MeasurableSet I)
    (priced : ε₀+ScalarExit.blockBill 1 d υ (1/5+2*e) H h<1) :
    let ε := ε₀+ScalarExit.blockBill 1 d υ (1/5+2*e) H h
    let πm := ScalarExit.probability (1/(4*(υ:ℝ)^2)) d (-1/5+2*e) (1/5+2*e) 0
    let πp := ScalarExit.probability (1/(4*(υ:ℝ)^2)) d (-1/5-2*e) (1/5-2*e) 0
    let D := feeCompleted E R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I
    let C := {ω | (feeAnswerRecord E R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ω).2=Sum.inl 0}
    let Q := feeRating E R slot ell
    let DQ := (2*LF*e+drep+ε/2)/(1-ε)
    1-ε ≤ G.μ.real D ∧ 0<G.μ.real D ∧
      max 0 (πm-ε) ≤ G.μ.real (D ∩ C)/G.μ.real D ∧
      G.μ.real (D ∩ C)/G.μ.real D ≤ min 1 ((πp+ε)/(1-ε)) ∧
      |(∫ ω in D,Q ω ∂G.μ)/G.μ.real D-F (1/5)| ≤ DQ ∧
      F (1/5)-min 1 ((πp+ε)/(1-ε))-DQ ≤
        (∫ ω in D,Q ω ∂G.μ)/G.μ.real D-G.μ.real (D ∩ C)/G.μ.real D ∧
      (∫ ω in D,Q ω ∂G.μ)/G.μ.real D-G.μ.real (D ∩ C)/G.μ.real D ≤
        F (1/5)-max 0 (πm-ε)+DQ := by
  have := G.probability
  have he : 0 ≤ e := (by positivity : 0 ≤ 217*(r:ℝ)).trans allowance
  have hυr : (υ:ℝ)≠0 := by exact_mod_cast hυ.ne'
  have hν : (E).mind.activity.ν=1 := by
    norm_num [experiment,nonlinearMind,RationalMind.toInstance,table,TaskPreparations.data]
  have completed := (completed_measurable E R (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    measurable_const measurable_const measurable_const slot slot_measurable band delay).inter
      ((rating_measurable E R slot slot_measurable ell) bin_measurable)
  obtain ⟨good,hgm,mass,coeff⟩ := family_decision_event G hG H R hHR hυ hr hr4 d hd closeW closeV exclude
  have joint : 1-ε₀ ≤ G.μ.real (good ∩ rep) := by
    have hu := measureReal_union_add_inter (μ := G.μ) (s := good) hrepm (measure_ne_top _ _) (measure_ne_top _ _)
    have hb : G.μ.real (good ∪ rep) ≤ 1 := measureReal_le_one
    linarith
  have result := moving_report_intervals E H R h hHR hh 0 1 (.inr (.inl 0))
    (υ := (υ:ℝ)) (a := 2/5) (S := 3/5) (d := d) (L := 1/5) (d₀ := 0) (dT := e)
    (b := 0) hυr (by norm_num) le_rfl he le_rfl hdrep
    (by simpa using interior) (by simpa using margin) (good ∩ rep) (hgm.inter hrepm) joint
    (fun ω _ t _ i hi ↦ family_answer_guard hυ (sq_pos_of_pos hr) _ i hi)
    (by
      intro ω _ i hi
      rw [experiment_start]
      rcases (show i=0 ∨ i=1 by simpa using hi) with rfl | rfl <;>
        norm_num [mindActivity,table,TaskPreparations.data])
    (fun ω hω t ht ↦ by
      have hc := coeff ω hω.1 t ht
      exact ⟨hc.1.trans allowance,hc.2.1.trans allowance,hc.2.2⟩)
    slot ell band I F LF lip scale range (by simpa using bin)
    (fun ω hω ↦ report ω hω.2) completed
    (rating_integrable E R slot slot_measurable ell).integrableOn
    (by simpa only [hν,zero_add,mul_zero,add_zero,neg_div] using priced)
  have hground : (E).ground=G := rfl
  rw [hground] at result
  simpa only [hν,zero_add,mul_zero,add_zero,neg_div] using result

end
end
end MindFormal.LeadConfidence
