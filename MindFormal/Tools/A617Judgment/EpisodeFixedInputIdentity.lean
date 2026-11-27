import MindFormal.Tools.A617Judgment.EpisodeFixedInputBank
set_option linter.style.header false

namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem fixedInputMatrix_eq (G : Generator I) (d : I → ℝ) (rate A : ℝ)
    {t : ℝ} (ht : 0 < t) (i : I) :
    fixedInputMatrix G d rate A t i = rowMatrix G d t⁻¹ rate A (1-t^2) i := by
  rw [fixedInputMatrix,cornerMatrix_eq G d rate 0 (1-A) ht]
  simp [cornerAmplitude]

theorem fixedInputForce_eq (G : Generator I) (d : I → ℝ) (rate A U : ℝ)
    {t : ℝ} (ht : 0 < t) (i : I) :
    fixedInputForce G d rate A U t i = rowForce G d t⁻¹ rate A U (1-t^2) i := by
  ext j
  simp only [fixedInputForce,rowForce,sub_sub_cancel,
    cornerTrace_eq G d rate 0 (1-A) ht,cornerCross_eq G d rate 0 (1-A) ht,
    cornerAmplitude,zero_mul,add_zero,inv_one,sub_sub_cancel]

end
end MindFormal.A617Judgment.Episodes
