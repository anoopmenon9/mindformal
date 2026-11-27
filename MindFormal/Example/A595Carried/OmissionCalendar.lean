import MindFormal.Example.A595Carried.OmissionCuts
import MindFormal.Example.A595Carried.OmissionPracticeWrite
import MindFormal.Example.A595Carried.OmissionCap
import MindFormal.Tools.A595Carried.FiniteGaps
import MindFormal.Tools.A595Carried.OmissionScale

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.decEq Classical.propDecidable

structure Calendar where
  N : ℕ
  R : ℝ
  γ : ℝ
  N_pos : 0 < N
  R_pos : 0 < R
  γ_pos : 0 < γ
  γ_lt_one : γ < 1

def Calendar.enter (C : Calendar) : ℝ := 1+4*C.R
def Calendar.duration (C : Calendar) : ℝ := C.N*(10+C.γ)
def Calendar.ceiling (C : Calendar) : ℝ := 1+4*C.R+11*C.N

def Calendar.display (C : Calendar) : Display 2 where
  input := fun t i ↦ if t ∈ Icc (0 : ℝ) 1 then 1 else
    if t ∈ Icc C.enter (C.enter+C.duration) then
      if i=0 then 1-FiniteGaps.frontMask C.N C.γ (t-C.enter) else 0 else 0
  measurable := by
    apply Measurable.of_eval
    intro i
    apply Measurable.ite measurableSet_Icc measurable_const
    apply Measurable.ite measurableSet_Icc _ measurable_const
    by_cases hi : i=0
    · simp only [hi,ite_true]
      exact measurable_const.sub ((FiniteGaps.frontMask_measurable C.N C.γ).comp
        (measurable_id.sub_const C.enter))
    · simp only [hi,ite_false]
      exact measurable_const
  bounds := by
    intro t i
    split_ifs <;> try norm_num
    have h := FiniteGaps.frontMask_bounds C.N C.γ (t-C.enter)
    constructor <;> linarith

theorem Calendar.enter_gt_one (C : Calendar) : 1<C.enter := by
  dsimp only [Calendar.enter]
  linarith [C.R_pos]

theorem Calendar.duration_pos (C : Calendar) : 0<C.duration := by
  have hN : (0 : ℝ)<C.N := by exact_mod_cast C.N_pos
  dsimp only [Calendar.duration]
  nlinarith [C.γ_pos]

theorem Calendar.duration_le (C : Calendar) : C.duration ≤ 11*C.N := by
  dsimp only [Calendar.duration]
  have hh := mul_le_mul_of_nonneg_left (le_of_lt C.γ_lt_one) (Nat.cast_nonneg C.N : (0 : ℝ)≤C.N)
  nlinarith

theorem Calendar.training (C : Calendar) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    C.display.input t i=1 := by
  simp only [Calendar.display,ht,ite_true]

theorem Calendar.blank (C : Calendar) {t : ℝ} (ht : t ∈ Ioc 1 C.enter) :
    C.display.input t=0 := by
  funext i
  have ht1 : t∉Icc (0 : ℝ) 1 := by intro h; linarith [h.2,ht.1]
  dsimp only [Calendar.display]
  simp only [ht1,ite_false,Pi.zero_apply]
  split_ifs with hp hi
  · have he : t=C.enter := by linarith [ht.2,hp.1]
    subst t
    simp only [sub_self,FiniteGaps.frontMask,ite_true]
  · rfl
  · rfl

theorem Calendar.practice (C : Calendar) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) C.duration) :
    C.display.input (C.enter+t) 0=1-FiniteGaps.frontMask C.N C.γ t ∧
      C.display.input (C.enter+t) 1=0 := by
  have ht1 : C.enter+t∉Icc (0 : ℝ) 1 := by
    intro h
    linarith [h.2,C.enter_gt_one,ht.1]
  have ht2 : C.enter+t∈Icc C.enter (C.enter+C.duration) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simp only [Calendar.display,ht1,ite_false,ht2,ite_true,ite_true,
    show ¬(1 : Fin 2)=0 by decide,ite_false,add_sub_cancel_left,and_self]

theorem error_polynomials (P : Parameters) (K d G T : ℝ) :
    writeError P K d G T=OmissionScale.writePoly P.m K d G T ∧
      receiverError P K d G T=OmissionScale.readPoly P.m K d G T := by
  dsimp [writeError,receiverError,receiverTargetError,predictionError,rowError,
    traceError,cueError,targetError,OmissionScale.writePoly,OmissionScale.readPoly]
  constructor <;> ring

end
end MindFormal.A595Carried.Omission
