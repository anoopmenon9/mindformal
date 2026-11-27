import MindFormal.Tools.A695LogicPaper.WordDisplays
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def readWindow : ℝ := 1/10^30

def letterSpacing : ℝ := Real.log 2/10

def arrival (H : ℝ) (w : Word) (k : Fin w.1.val) : ℝ :=
  H-readWindow-((w.1.val-1-k.val : ℕ):ℝ)*letterSpacing

def fadingCopy (H : ℝ) (w : Word) (k : Fin w.1.val) (t : ℝ) (i : Port) : ℝ :=
  if w.2 k=i ∧ arrival H w k ≤ t then
    Real.exp (10*(readWindow-(t-arrival H w k))) else 0

def fadingDisplay (H : ℝ) (w : Word) (t : ℝ) (i : Port) : ℝ :=
  ∑ k,fadingCopy H w k t i

theorem readWindow_pos : 0 < readWindow := by norm_num [readWindow]

theorem spacing_pos : 0 < letterSpacing :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

set_option maxHeartbeats 800000 in
-- This identity concerns the physical copy weights, with no answer mask.
theorem fading_weights : ∀ (w : Word) (i : Port),
    fadedDose w.list i=
      ∑ k:Fin w.1.val,if w.2 k=i then (1/2:ℚ)^(w.1.val-1-k.val) else 0 := by
  decide +kernel

theorem copy_measurable (H : ℝ) (w : Word) (k : Fin w.1.val) (i : Port) :
    Measurable (fun t ↦ fadingCopy H w k t i) := by
  unfold fadingCopy
  apply Measurable.ite _ (by fun_prop) measurable_const
  by_cases hi : w.2 k=i
  · simpa only [hi,true_and] using
      (measurableSet_le measurable_const measurable_id :
        MeasurableSet {t : ℝ | arrival H w k ≤ t})
  · simp [hi]

theorem display_measurable (H : ℝ) (w : Word) (i : Port) :
    Measurable (fun t ↦ fadingDisplay H w t i) :=
  Finset.measurable_sum _ fun k _ ↦ copy_measurable H w k i

theorem exp_window : Real.exp (10*readWindow)-1 ≤ 1/10^28 := by
  have hh := Real.exp_bound_div_one_sub_of_interval
    (by norm_num [readWindow] : 0 ≤ 10*readWindow)
    (by norm_num [readWindow] : 10*readWindow < 1)
  norm_num [readWindow] at hh ⊢
  linarith

theorem display_bounds (H : ℝ) (w : Word) (t : ℝ) (i : Port) :
    0 ≤ fadingDisplay H w t i ∧ fadingDisplay H w t i ≤ 4 := by
  have hcopy (k : Fin w.1.val) : 0 ≤ fadingCopy H w k t i ∧
      fadingCopy H w k t i ≤ Real.exp (10*readWindow) := by
    unfold fadingCopy
    split_ifs with h
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (by linarith [h.2])⟩
    · exact ⟨le_rfl,(Real.exp_pos _).le⟩
  constructor
  · exact Finset.sum_nonneg fun k _ ↦ (hcopy k).1
  · have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hcopy k).2
    have hlen : (w.1.val:ℝ) ≤ 3 := by exact_mod_cast (by have h:=w.1.isLt; omega)
    have he := exp_window
    have hepos := Real.exp_pos (10*readWindow)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    change (∑ k,fadingCopy H w k t i) ≤ 4
    nlinarith

theorem arrival_before (H : ℝ) (w : Word) (k : Fin w.1.val) :
    arrival H w k ≤ H-readWindow := by
  unfold arrival
  have hh := mul_nonneg (Nat.cast_nonneg (w.1.val-1-k.val) : (0:ℝ) ≤ _)
    spacing_pos.le
  linarith

theorem copy_settling (H : ℝ) (w : Word) (k : Fin w.1.val) {t : ℝ}
    (ht : H-readWindow ≤ t) (i : Port) :
    fadingCopy H w k t i=Real.exp (10*(H-t))*
      (if w.2 k=i then (1/2:ℝ)^(w.1.val-1-k.val) else 0) := by
  have ha := (arrival_before H w k).trans ht
  unfold fadingCopy
  by_cases hi : w.2 k=i
  · rw [ite_eq_left ⟨hi,ha⟩,ite_eq_left hi]
    have hex : 10*(readWindow-(t-arrival H w k))=
        10*(H-t)-((w.1.val-1-k.val : ℕ):ℝ)*Real.log 2 := by
      unfold arrival letterSpacing
      ring
    rw [hex,Real.exp_sub,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    simp only [div_eq_mul_inv,one_mul,inv_pow]
  · rw [ite_eq_right (by simp only [hi,false_and,not_false_eq_true]),ite_eq_right hi,mul_zero]

theorem display_settling (H : ℝ) (w : Word) {t : ℝ} (ht : H-readWindow ≤ t)
    (i : Port) : fadingDisplay H w t i=
      Real.exp (10*(H-t))*(fadedDose w.list i : ℝ) := by
  have hw : (fadedDose w.list i : ℝ)=
      ∑ k:Fin w.1.val,if w.2 k=i then (1/2:ℝ)^(w.1.val-1-k.val) else 0 := by
    have hx := congrArg (fun q : ℚ ↦ (q:ℝ)) (fading_weights w i)
    push_cast at hx
    have hs (k : Fin w.1.val) :
        ((if w.2 k=i then (1/2:ℚ)^(w.1.val-1-k.val) else 0 : ℚ):ℝ)=
          if w.2 k=i then (1/2:ℝ)^(w.1.val-1-k.val) else 0 := by
      split_ifs <;> push_cast <;> norm_num
    simpa only [hs] using hx
  unfold fadingDisplay
  simp only [copy_settling H w _ ht,← Finset.mul_sum,hw]

theorem terminal_display (H : ℝ) (w : Word) (i : Port) :
    fadingDisplay H w H i=(fadedDose w.list i : ℝ) := by
  rw [display_settling H w (by linarith [readWindow_pos]) i]
  simp only [sub_self,mul_zero,Real.exp_zero,one_mul]

theorem settling_error (H : ℝ) (w : Word) {t : ℝ}
    (ht : t ∈ Icc (H-readWindow) H) (i : Port) :
    |fadingDisplay H w t i-(fadedDose w.list i : ℝ)| ≤ 3/10^28 := by
  rw [display_settling H w ht.1 i]
  have hd : (0:ℝ) ≤ (fadedDose w.list i : ℝ) := by
    have hh := (word_margins 2 w).1 i
    norm_num [wordDose] at hh
    exact_mod_cast hh
  have hds : (fadedDose w.list i : ℝ) ≤ 3 := by
    have hh := (word_margins 2 w).2.1
    have hn := (word_margins 2 w).1
    norm_num [wordDose] at hh hn
    have hle : fadedDose w.list i ≤ ∑ j,fadedDose w.list j :=
      Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)
    exact_mod_cast hle.trans hh
  have harg : 0 ≤ 10*(H-t) := by linarith [ht.2]
  have he0 : 1 ≤ Real.exp (10*(H-t)) := (Real.one_le_exp_iff).mpr harg
  have he : Real.exp (10*(H-t))-1 ≤ 1/10^28 :=
    (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [ht.1])) 1).trans exp_window
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr he0),abs_of_nonneg hd]
  nlinarith

end
end MindFormal.A695LogicPaper.Natural
