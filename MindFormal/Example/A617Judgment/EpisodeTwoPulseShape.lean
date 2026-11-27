import MindFormal.Example.A617Judgment.EpisodeTwoPulseFirst
import MindFormal.Tools.A617Judgment.EpisodePulseCoefficients
set_option linter.style.header false

/-! The two nonzero first-iterate coordinates and the complete pool.
Nonnegative comparison entries justify summing every raw input. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

def oldCue (ν H A t : ℝ) : ℝ :=
  if t ≤ H then A*firstTail ν t else A*firstTail ν H*Real.exp (-ν*(t-H))
def newCue (ν H A t : ℝ) : ℝ :=
  if t ≤ H then 0 else A*firstTail ν (t-H)

theorem cue_nonnegative {ν H A t : ℝ} (hν : 0 ≤ ν) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (ht : 0 ≤ t) :
    0 ≤ oldCue ν H A t ∧ 0 ≤ newCue ν H A t ∧ oldCue ν H A t+newCue ν H A t ≤ A := by
  by_cases hc : t ≤ H
  · simp only [oldCue,newCue,ite_eq_left hc,add_zero,le_refl]
    exact ⟨mul_nonneg hA (firstTail_nonneg hν ht),trivial,
      (mul_le_mul_of_nonneg_left (firstTail_le_one ν t) hA).trans_eq (by ring)⟩
  · have htH : 0 ≤ t-H := by linarith
    have he0 := (Real.exp_pos (-ν*(t-H))).le
    have he1 : Real.exp (-ν*(t-H)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have htail0 := firstTail_nonneg hν hH
    simp only [oldCue,newCue,ite_eq_right hc]
    refine ⟨mul_nonneg (mul_nonneg hA htail0) he0,
      mul_nonneg hA (firstTail_nonneg hν htH),?_⟩
    unfold firstTail
    nlinarith [mul_nonneg hA (mul_nonneg (Real.exp_pos (-ν*H)).le he0)]

theorem firstPulse_shape {ν σ g M H t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hga : g ≤ 1 / 2) (hH : 0 ≤ H) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (i : Fin N) :
    firstPulse ν σ g G a b H t i=
      (if i=a then oldCue ν H (1/2-g) t else 0)+
        (if i=b then newCue ν H (1/2-g) t else 0) := by
  by_cases hc : t ≤ H
  · rw [firstPulse_before hν hσ hg hga ht hc G a b]
    simp only [oldCue,newCue,ite_eq_left hc,firstQuery,ite_self,add_zero]
  · have htH : 0 ≤ t-H := by linarith
    have he := firstPulse_after hν hσ hg hga hH htH hM G hrow hL a b i
    rw [show H+(t-H)=t by ring] at he
    rw [he]
    simp only [oldCue,newCue,ite_eq_right hc]
    by_cases hi : i=a
    · simp only [hi,ite_true]
      ring
    · simp [hi]

theorem raw_two_cues {σ α β : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j) (a b e i : Fin N) :
    raw σ G e (fun j ↦ (if j=a then α else 0)+(if j=b then β else 0)) i=
      (if i=e then σ else 0)+G i a*α+G i b*β := by
  unfold raw
  simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [add_assoc]
  apply max_eq_left
  exact add_nonneg (by split_ifs <;> positivity)
    (add_nonneg (mul_nonneg (hG i a) hα) (mul_nonneg (hG i b) hβ))

theorem pool_two_cues {σ α β : ℝ} (hσ : 0 ≤ σ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j) (a b e : Fin N) :
    pool σ (raw σ G e (fun j ↦ (if j=a then α else 0)+(if j=b then β else 0)))=
      2*σ+(∑ j, G j a)*α+(∑ j, G j b)*β := by
  unfold pool
  simp_rw [raw_two_cues hσ hα hβ G hG a b e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end
end MindFormal.A617Judgment.EpisodeFamily
