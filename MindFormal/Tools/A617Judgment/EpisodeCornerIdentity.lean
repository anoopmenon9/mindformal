import MindFormal.Tools.A617Judgment.EpisodeCornerPath
set_option linter.style.header false

/-! Every positive point of the corner path is an ordinary finite N2
calculation with both writers. No parameter is set to its limit. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cornerAmplitude_eq {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (g : ℝ) :
    cornerAmplitude σ g t = t⁻¹/(σ+t⁻¹)-g := by
  have ht' := ne_of_gt ht
  have hd : σ+t⁻¹ ≠ 0 := ne_of_gt (add_pos hσ (inv_pos.mpr ht))
  have hd' : 1+σ*t ≠ 0 := ne_of_gt (by positivity : 0 < 1+σ*t)
  unfold cornerAmplitude
  field_simp
  ring

theorem cornerResolvent_eq (G : Generator I) {t : ℝ} (ht : 0 < t) :
    cornerResolvent G t = G.resolvent t⁻¹ := by
  rw [G.resolvent_scaled (inv_pos.mpr ht),inv_inv]
  rfl

theorem cornerCross_eq (G : Generator I) (d : I → ℝ) (rate σ g : ℝ)
    {t : ℝ} (ht : 0 < t) :
    cornerCross G d rate σ g t = crossMoment G d t⁻¹ rate (cornerAmplitude σ g t) := by
  ext i j
  simp only [cornerCross,crossMoment,cornerResolvent_eq G ht]

theorem cornerActivity_eq (G : Generator I) (d : I → ℝ) (σ g : ℝ)
    {t : ℝ} (ht : 0 < t) :
    cornerActivity G d σ g t = activityMoment G d t⁻¹ (cornerAmplitude σ g t) := by
  ext i j
  simp only [cornerActivity,activityMoment,cornerResolvent_eq G ht]

theorem cornerTrace_eq (G : Generator I) (d : I → ℝ) (rate σ g : ℝ)
    {t : ℝ} (ht : 0 < t) :
    cornerTrace G d rate σ g t = traceMoment G d t⁻¹ rate (cornerAmplitude σ g t) := by
  ext i j
  unfold cornerTrace traceMoment
  rw [cornerCross_eq G d rate σ g ht,cornerActivity_eq G d σ g ht]
  field_simp

theorem cornerMatrix_eq (G : Generator I) (d : I → ℝ) (rate σ g : ℝ)
    {t : ℝ} (ht : 0 < t) (i : I) :
    cornerMatrix G d rate σ g t i =
      rowMatrix G d t⁻¹ rate (cornerAmplitude σ g t) (1-t^2) i := by
  simp only [cornerMatrix,rowMatrix,sub_sub_cancel,cornerTrace_eq G d rate σ g ht]

theorem cornerForce_eq (G : Generator I) (d : I → ℝ) (rate σ g : ℝ)
    {t : ℝ} (ht : 0 < t) (i : I) :
    cornerForce G d rate σ g t i =
      rowForce G d t⁻¹ rate (cornerAmplitude σ g t) t⁻¹ (1-t^2) i := by
  ext j
  simp only [cornerForce,rowForce,sub_sub_cancel,cornerTrace_eq G d rate σ g ht,
    cornerCross_eq G d rate σ g ht]
  have ht' := ne_of_gt ht
  field_simp

end
end MindFormal.A617Judgment.Episodes
