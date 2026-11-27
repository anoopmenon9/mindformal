import MindFormal.Tools.A617Judgment.SupportPolynomials
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Episodes
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

theorem signal_castAdd (A : ℝ) (world : ℝ → Fin d) (i : Fin d) :
    portSignal A (fun t ↦ (world t).castAdd 3) (i.castAdd 3)=portSignal A world i := by
  funext t
  by_cases h : world t=i <;> simp [portSignal,h]

theorem signal_extra (A : ℝ) (world : ℝ → Fin d) (i : TrainingPort d)
    (hi : ¬ i.val < d) : portSignal A (fun t ↦ (world t).castAdd 3) i=0 := by
  funext t
  have hne : (world t).castAdd 3 ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd] at hv
    exact hi (hv ▸ (world t).isLt)
  simp only [portSignal,ite_eq_right hne,Pi.zero_apply]

theorem baselineX_expand (ν A : ℝ) (world : ℝ → Fin d) (i : TrainingPort d) (t : ℝ) :
    baselineX ν A (fun a ↦ (world a).castAdd 3) i t=
      expand (fun j ↦ baselineX ν A world j t) i := by
  unfold expand
  split_ifs with hi
  · have he : i=(⟨i.val,hi⟩ : Fin d).castAdd 3 := Fin.ext rfl
    conv_lhs => rw [he]
    simp only [baselineX,signal_castAdd]
  · simp only [baselineX,signal_extra A world i hi,expConv,Pi.zero_apply,mul_zero,
      intervalIntegral.integral_zero,add_zero]

theorem baselineR_expand (ν rate A : ℝ) (world : ℝ → Fin d)
    (i : TrainingPort d) (t : ℝ) :
    baselineR ν rate A (fun a ↦ (world a).castAdd 3) i t=
      expand (fun j ↦ baselineR ν rate A world j t) i := by
  unfold expand
  split_ifs with hi
  · have he : i=(⟨i.val,hi⟩ : Fin d).castAdd 3 := Fin.ext rfl
    conv_lhs => rw [he]
    simp only [baselineR,baselineX,signal_castAdd]
  · have hzero : baselineX ν A (fun a ↦ (world a).castAdd 3) i=0 := by
      funext a
      rw [baselineX_expand]
      simp only [expand,dite_eq_right hi,Pi.zero_apply]
    simp only [baselineR,hzero,expConv,Pi.zero_apply,mul_zero,
      intervalIntegral.integral_zero,add_zero]

end
end MindFormal.A617Judgment.SupportLearning
