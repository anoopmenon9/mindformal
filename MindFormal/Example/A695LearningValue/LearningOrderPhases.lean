import MindFormal.Example.A695LearningValue.LearningSpacing
import MindFormal.Tools.A695LearningValue.LearningOrder

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission LearningKernels

def oneInput (k : Fin 2) : Fin 2 → ℝ := fun i ↦ if i=k then 1 else 0

def lessonDisplay (k l : Fin 2) (a b : ℝ) : Display 2 where
  input := fun t i ↦ if t ∈ Ioc 0 a then oneInput k i else
    if t ∈ Ioc a (a + b) then oneInput l i else 0
  measurable := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.piecewise measurableSet_Ioc
      (measurable_const.piecewise measurableSet_Ioc measurable_const)
  bounds := by
    intro t i
    split_ifs <;> simp [oneInput] <;> split_ifs <;> norm_num

theorem lesson_first (k l : Fin 2) (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 a) :
    (lessonDisplay k l a b).input t=oneInput k := by
  ext i
  change (if t ∈ Ioc 0 a then oneInput k i else
    if t ∈ Ioc a (a + b) then oneInput l i else 0)=oneInput k i
  rw [ite_eq_left ⟨ht.1,ht.2.le⟩]

theorem lesson_second (k l : Fin 2) (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo a (a + b)) :
    (lessonDisplay k l a b).input t=oneInput l := by
  ext i
  have hn : t ∉ Ioc 0 a := fun h ↦ (not_le.mpr ht.1) h.2
  change (if t ∈ Ioc 0 a then oneInput k i else
    if t ∈ Ioc a (a + b) then oneInput l i else 0)=oneInput l i
  rw [ite_eq_right hn,ite_eq_left ⟨ht.1,ht.2.le⟩]

theorem lesson_blank (k l : Fin 2) {a b t : ℝ} (hb : 0 ≤ b) (ht : a + b < t) :
    (lessonDisplay k l a b).input t=0 := by
  ext i
  have hn1 : t ∉ Ioc 0 a := by intro h; linarith [h.2]
  have hn2 : t ∉ Ioc a (a + b) := by intro h; linarith [h.2]
  change (if t ∈ Ioc 0 a then oneInput k i else
    if t ∈ Ioc a (a + b) then oneInput l i else 0)=0
  rw [ite_eq_right hn1,ite_eq_right hn2]

theorem normalized_single (k i : Fin 2) : normalizedTarget 1 0 (oneInput k) i=
    oneInput k i/2 := by
  fin_cases k <;> fin_cases i <;> norm_num [normalizedTarget,pool,oneInput,Fin.sum_univ_two]

/-- Concatenate the two primitive lessons, carrying the native activity
filters and traces into the second lesson and the complete binding tail. -/
theorem two_lesson_coefficient (P : Parameters) (k l : Fin 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : Fin 2) :
    fullCoefficient P (lessonDisplay k l a b) i j (a + b)=
      let ai := oneInput k i/2
      let aj := oneInput k j/2
      let bi := oneInput l i/2
      let bj := oneInput l j/2
      let xi := flowX ai 0 a
      let xj := flowX aj 0 a
      let rj := flowR aj 0 0 a
      phaseDose P.β (oneInput k i) ai aj 0 0 0 a+
        phaseDose P.β (oneInput l i) bi bj xi xj rj b+
        P.β*flowX bi xi b*flowR bj xj rj b/2+
        P.β*flowX bi xi b*flowX bj xj b/4 := by
  let D := lessonDisplay k l a b
  have hfirst : ∀ t ∈ Ioo (0 : ℝ) (0+a),D.input t=oneInput k := by
    intro t ht
    exact lesson_first k l a b (by simpa only [zero_add] using ht)
  have hsecond : ∀ t ∈ Ioo a (a + b),D.input t=oneInput l :=
    fun _ ht ↦ lesson_second k l a b ht
  have hx1 (q : Fin 2) : baseX D q a=flowX (oneInput k q/2) 0 a := by
    simpa only [zero_add,normalized_single,baseX_zero] using baseX_phase D (oneInput k) ha hfirst q
  have hr1 (q : Fin 2) : baseR D q a=flowR (oneInput k q/2) 0 0 a := by
    simpa only [zero_add,normalized_single,baseX_zero,baseR_zero] using
      baseR_phase D (oneInput k) le_rfl ha hfirst q
  have hc1 := coefficient_phase P D (oneInput k) le_rfl ha hfirst i j
  simp only [zero_add,normalized_single,baseX_zero,baseR_zero,coefficient_zero,sub_zero] at hc1
  have hc2 := coefficient_phase P D (oneInput l) ha hb hsecond i j
  simp only [normalized_single,hx1,hr1] at hc2
  have hx2 (q : Fin 2) := baseX_phase D (oneInput l) hb hsecond q
  have hr2 (q : Fin 2) := baseR_phase D (oneInput l) ha hb hsecond q
  simp only [normalized_single,hx1] at hx2
  simp only [normalized_single,hx1,hr1] at hr2
  change fullCoefficient P D i j (a + b)=_
  unfold fullCoefficient
  rw [hx2 i,hx2 j,hr2 j]
  dsimp only
  linarith

theorem phase_zero_receiver (β aj xj rj t : ℝ) : phaseDose β 0 0 aj 0 xj rj t=0 := by
  simp [phaseDose]

theorem phase_zero_sender (β u ai xi t : ℝ) : phaseDose β u ai 0 xi 0 0 t=0 := by
  simp [phaseDose]

theorem flowX_zero (t : ℝ) : flowX 0 0 t=0 := by simp [flowX]
theorem flowR_zero (t : ℝ) : flowR 0 0 0 t=0 := by simp [flowR]

theorem cue_first_coefficient (P : Parameters) (hβ : P.β = 1 / 2) {l1 l2 : ℝ}
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) :
    fullCoefficient P (lessonDisplay 0 1 l1 l2) 1 0 (l1+l2)=cueFirst l1 l2 := by
  rw [two_lesson_coefficient P 0 1 h1 h2,hβ]
  norm_num only [oneInput,Fin.isValue,ite_true,ite_false,Fin.zero_ne_one,
    show (1 : Fin 2) ≠ 0 by decide,
    div_self (by norm_num : (2 : ℝ) ≠ 0),zero_div,phase_zero_receiver,flowX_zero,zero_add]
  unfold cueFirst bindingTail singleX singleR
  ring

theorem target_first_coefficient (P : Parameters) (hβ : P.β = 1 / 2) {l1 l2 : ℝ}
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) :
    fullCoefficient P (lessonDisplay 1 0 l2 l1) 1 0 (l2+l1)=targetFirst l1 l2 := by
  rw [two_lesson_coefficient P 1 0 h2 h1,hβ]
  norm_num only [oneInput,Fin.isValue,ite_true,ite_false,Fin.zero_ne_one,
    show (1 : Fin 2) ≠ 0 by decide,
    div_self (by norm_num : (2 : ℝ) ≠ 0),zero_div,phase_zero_sender,flowX_zero,flowR_zero,zero_add]
  unfold targetFirst bindingTail singleX singleR
  ring

end
end MindFormal.A695LearningValue.LearningLeading
