import MindFormal.Tools.A630EncounterLaws.ScalarCalendar
import MindFormal.Tools.A617Choice.TrainingAveragedValue

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C]

omit [Nonempty C] in
theorem average_add (u v : C → ℝ) : average (u+v)=average u+average v := by
  simp only [average,Pi.add_apply,Finset.sum_add_distrib,add_div]

omit [Nonempty C] in
theorem average_mul (c : ℝ) (u : C → ℝ) : average (fun a ↦ c*u a)=c*average u := by
  simp only [average,← Finset.mul_sum]
  ring

theorem average_const (c : ℝ) : average (fun _ : C ↦ c)=c := by
  have hd : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average,hd]

def acquisitionTarget (q ν rate τ A : ℝ) (U : C → ℝ) : C → ℝ := fun a ↦
  τ/A*(average U+(A617Choice.Training.filterF q ν rate/
    A617Choice.Training.filterG q ν rate)*(U a-average U))

def acquisitionGain (q ν rate τ A : ℝ) : ℝ :=
  τ/A*(A617Choice.Training.filterF q ν rate/A617Choice.Training.filterG q ν rate)

omit [Fintype C] [Nonempty C] in
theorem acquisitionGain_positive {q ν rate τ A : ℝ} (hq : 0 ≤ q) (hν : 0<ν)
    (hr : 0<rate) (hτ : 0<τ) (hA : 0<A) : 0<acquisitionGain q ν rate τ A := by
  have hF : 0<A617Choice.Training.filterF q ν rate := by
    unfold A617Choice.Training.filterF
    exact div_pos (mul_pos hr hν) (mul_pos (by linarith) (by linarith))
  have hG : 0<A617Choice.Training.filterG q ν rate := by
    unfold A617Choice.Training.filterG
    exact div_pos (mul_pos hF (by linarith)) (by linarith)
  exact mul_pos (div_pos hτ hA) (div_pos hF hG)

omit [Nonempty C] in
theorem acquisitionTarget_contrast (q ν rate τ A : ℝ) (U : C → ℝ) (a b : C) :
    acquisitionTarget q ν rate τ A U a-acquisitionTarget q ν rate τ A U b=
      acquisitionGain q ν rate τ A*(U a-U b) := by
  unfold acquisitionTarget acquisitionGain
  ring

theorem acquisitionTarget_average (q ν rate τ A : ℝ) (U : C → ℝ) :
    average (acquisitionTarget q ν rate τ A U)=τ/A*average U := by
  have hc := centerVector_centered U
  change (∑ a,centerVector U a)=0 at hc
  unfold acquisitionTarget
  rw [average_mul]
  change τ/A*average ((fun _ ↦ average U)+
    (fun a ↦ (A617Choice.Training.filterF q ν rate/
      A617Choice.Training.filterG q ν rate)*centerVector U a))=_
  rw [average_add,average_const,average_mul]
  simp [average,hc]

/-- The exact reset reference equilibrium includes GN1's filter ratio.
Its moments are those computed from both resolvents and both III trace
terms in TrainingAveragedValue; the choice coefficient is not fitted. -/
theorem acquisitionTarget_balance {q ν rate τ A : ℝ} (hq : 0 ≤ q) (hν : 0<ν)
    (hr : 0<rate) (hτ : 0<τ) (_hA : 0<A) (U : C → ℝ) (a : C) :
    A/(Fintype.card C:ℝ)*(average U+A617Choice.Training.filterF q ν rate*(U a-average U))-
      (A^2/(Fintype.card C:ℝ)*
        (average (acquisitionTarget q ν rate τ A U)+
          A617Choice.Training.filterG q ν rate*
            (acquisitionTarget q ν rate τ A U a-
              average (acquisitionTarget q ν rate τ A U))))/τ=0 := by
  have hF : 0<A617Choice.Training.filterF q ν rate := by
    unfold A617Choice.Training.filterF
    exact div_pos (mul_pos hr hν) (mul_pos (by linarith) (by linarith))
  have hG : A617Choice.Training.filterG q ν rate ≠ 0 := by
    apply ne_of_gt
    unfold A617Choice.Training.filterG
    exact div_pos (mul_pos hF (by linarith)) (by linarith)
  rw [acquisitionTarget_average]
  unfold acquisitionTarget
  field_simp [_hA.ne',hτ.ne',hG]
  ring

omit [Fintype C] [Nonempty C] in
theorem retention_exp {η moment τ T : ℝ} (hη : 0<η) (hm : 0 < moment)
    (hτ : 0<τ) (hT : 0<T) : 0<Real.exp (-η*moment*T/τ) ∧ Real.exp (-η*moment*T/τ)<1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hη) hm) hT) hτ)⟩

end
end MindFormal.A630EncounterLaws
