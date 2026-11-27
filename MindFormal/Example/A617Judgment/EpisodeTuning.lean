import MindFormal.Example.A617Judgment.EpisodeLearnedMatrix
import MindFormal.Tools.A617Judgment.EpisodeCornerIdentity
import MindFormal.Tools.A617Judgment.EpisodeBindingBounds
import MindFormal.Tools.A617Judgment.EpisodeDose
set_option linter.style.header false

/-! Parameter choices preserve the installed full native family: both
writers, positive value parameters and every positive innovation remain. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Matrix Episodes

def retune (P : Parameters) (m sx sW : ℝ) (hm : 0 < m) (hx : 0 < sx) (hW : 0 < sW) :
    Parameters := {P with m := m, sx := sx, sW := sW, m_pos := hm, sx_pos := hx, sW_pos := hW}

def slowParameters (P : Parameters) (dose R bx bw : ℝ)
    (hdose : 0 < dose) (hR : 0 < R) (hbx : 0 < bx) (hbw : 0 < bw) : Parameters :=
  retune P (dose/R^4) (bx/R^3) (bw/R^3) (by positivity) (by positivity) (by positivity)

def finiteCorner (P : Parameters) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : Parameters :=
  {P with
    activity := {P.activity with ν := t⁻¹, ν_pos := inv_pos.mpr ht}
    β := 1-t^2
    β_pos := by nlinarith [mul_pos (sub_pos.mpr ht1) (by linarith : 0 < 1+t)]
    β_lt_one := by nlinarith [sq_pos_of_pos ht]}

theorem finiteCorner_amplitude (P : Parameters) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    amplitude (finiteCorner P t ht ht1) t⁻¹ = cornerAmplitude P.activity.σ P.activity.g t := by
  exact (cornerAmplitude_eq P.activity.σ_pos ht P.activity.g).symm

theorem finiteCorner_ceiling {N : ℕ} (P : Parameters) (Q : Generator (Fin N))
    (d : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    learnedCeiling (finiteCorner P t ht ht1) Q d t⁻¹ =
      cornerCeiling Q d P.rate P.activity.σ P.activity.g t := by
  unfold learnedCeiling cornerCeiling
  rw [finiteCorner_amplitude]
  simp only [finiteCorner,← cornerForce_eq Q d P.rate P.activity.σ P.activity.g ht]

end
end MindFormal.A617Judgment.EpisodeFamily
