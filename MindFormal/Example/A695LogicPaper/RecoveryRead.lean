import MindFormal.Example.A695LogicPaper.StarMargins
import MindFormal.Tools.A695LogicPaper.RecoveryDisplay

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators

namespace Bank
variable {allow : ℝ} (A : Bank Star.generator Star.occupancy 1 allow)

theorem recovery_read_margins (r : Fin 2) (z : Port → ℝ)
    (hz : VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G
      (CueRead.display A.C.P.activity.σ (recoveryTarget r)) z=z)
    (hzb : ∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) :
    if r=1 then A.starAlpha 0+2*clearance ≤ z 2
      else z 2+2*clearance ≤ A.starAlpha 0 := by
  have hd := (recovery_target_bounds r).1
  have hzero : recoveryTarget r 2=0 := rfl
  have he := A.star_frozen_error (recoveryTarget r) hd z hz hzb 2 hzero
  rw [A.star_leading (recoveryTarget r) hd 2 hzero] at he
  have hs : starScore (recoveryTarget r)=1/(2+recoveryLevel r)^2 := by
    norm_num [starScore,recoveryTarget,Fin.sum_univ_succ]
    ring
  simp only [show 2 ≤ (2:Port).val by decide,↓reduceIte,hs] at he
  have hA : (3/8:ℝ) ≤ A.scale := A.amplitude_low
  fin_cases r
  · norm_num [recoveryLevel] at he
    rcases max_cases (A.scale*Star.signal/sigma*(1/9)-cutoff) (0:ℝ)
      with ⟨hmax,_⟩ | ⟨hmax,_⟩
    · rw [hmax] at he
      norm_num [starAlpha,wordCut,Star.signal,sigma,cutoff,clearance] at *
      nlinarith [(abs_le.mp he).2]
    · rw [hmax] at he
      norm_num [starAlpha,wordCut,Star.signal,sigma,cutoff,clearance] at *
      nlinarith [(abs_le.mp he).2]
  · change |z 2-max (A.scale*Star.signal/sigma*(1/(2+recoveryLevel 1)^2)-cutoff) 0|
        ≤ 4/10^24 at he
    have hl0 := (recovery_level_bounds 1).1
    have hl1 : recoveryLevel 1 < 1/8 := exp_neg_five
    have hden : 0 < (2+recoveryLevel 1)^2 := sq_pos_of_pos (by linarith)
    have hsq := mul_self_le_mul_self hl0.le hl1.le
    have hscore : (1/5:ℝ) ≤ 1/(2+recoveryLevel 1)^2 := by
      apply (le_div_iff₀ hden).mpr
      nlinarith
    have hc : 0 < A.scale*Star.signal/sigma :=
      div_pos (mul_pos A.scale_pos (by norm_num [Star.signal])) (by norm_num [sigma])
    have hp := mul_le_mul_of_nonneg_left hscore hc.le
    have hmax : A.scale*Star.signal/sigma*(1/(2+recoveryLevel 1)^2)-cutoff ≤
        z 2+4/10^24 := by
      linarith [le_max_left
        (A.scale*Star.signal/sigma*(1/(2+recoveryLevel 1)^2)-cutoff) (0:ℝ),
        (abs_le.mp he).1]
    norm_num [starAlpha,wordCut,Star.signal,sigma,cutoff,clearance] at *
    nlinarith only [hp,hmax,hA]

end Bank
end
end MindFormal.A695LogicPaper.Natural
