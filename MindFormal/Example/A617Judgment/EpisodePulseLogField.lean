import MindFormal.Example.A617Judgment.EpisodeTwoPulseShape
import MindFormal.Tools.A617Judgment.EpisodeExponentialLog
set_option linter.style.header false

/-! The complete nonnegative bank determines every coefficient in the
clipped logarithmic read. No hypothesis-only pool is substituted. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

theorem pulseField_first_fraction {ν σ g M H t : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1)
    (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    pulseField σ g G a b H t (firstPulse ν σ g G a b H t) i=
      max ((G i a*oldCue ν H (1/2-g) t+G i b*newCue ν H (1/2-g) t)/
        (2*σ+(∑ j, G j a)*oldCue ν H (1/2-g) t+
          (∑ j, G j b)*newCue ν H (1/2-g) t)-g) 0 := by
  obtain ⟨hα,hβ,_⟩ := cue_nonnegative hν.le hH (show 0 ≤ 1/2-g by linarith) ht
  have hs : firstPulse ν σ g G a b H t=fun j ↦
      (if j=a then oldCue ν H (1/2-g) t else 0)+
        (if j=b then newCue ν H (1/2-g) t else 0) := by
    funext j
    exact firstPulse_shape hν hσ hg hga hH ht hM G hrow hL a b j
  let e := if t ≤ H then a else b
  have he : i ≠ e := by dsimp [e]; split_ifs <;> assumption
  have hp : pulseField σ g G a b H t (firstPulse ν σ g G a b H t)=
      field σ g G e (firstPulse ν σ g G a b H t) := by
    dsimp only [pulseField,e]
    split_ifs <;> rfl
  rw [hp]
  change max (raw σ G e (firstPulse ν σ g G a b H t) i /
    pool σ (raw σ G e (firstPulse ν σ g G a b H t))-g) 0=_
  rw [hs,raw_two_cues hσ.le hα hβ G hG a b e i,
    pool_two_cues hσ.le hα hβ G hG a b e,ite_eq_right he,zero_add]

theorem oldCue_after {ν H A t : ℝ} (ht : 0 ≤ t) :
    oldCue ν H A (H+t)=A*firstTail ν H*Real.exp (-ν*t) := by
  by_cases ht0 : t=0
  · simp [ht0,oldCue]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hc : ¬H+t ≤ H := by linarith
    simp only [oldCue,ite_eq_right hc,add_sub_cancel_left]

theorem newCue_after {ν H A t : ℝ} (ht : 0 ≤ t) :
    newCue ν H A (H+t)=A*firstTail ν t := by
  by_cases ht0 : t=0
  · simp [ht0,newCue,firstTail]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hc : ¬H+t ≤ H := by linarith
    simp only [newCue,ite_eq_right hc,add_sub_cancel_left]

theorem affine_denominator_pos {D B z : ℝ} (hD : 0 < D)
    (hDB : 0 < D + B) (hz : 1 ≤ z) : 0 < D*z+B := by
  nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hz)]

def firstPulseLog (ν σ g H : ℝ) (G : Fin N → Fin N → ℝ) (a i : Fin N)
    (hν : 0 ≤ ν) (hH : 0 ≤ H) : ℝ :=
  pulseLogIntegral ((1/2-g)*G i a) (-((1/2-g)*G i a))
    (2*σ+(1/2-g)*(∑ j, G j a)) (-((1/2-g)*(∑ j, G j a))) g ν H hν hH

def switchPulseLog (ν σ g H : ℝ) (G : Fin N → Fin N → ℝ) (a b i : Fin N)
    (hν : 0 ≤ ν) (hH : 0 ≤ H) : ℝ :=
  pulseLogIntegral ((1/2-g)*G i b)
    ((1/2-g)*((1-Real.exp (-ν*H))*G i a-G i b))
    (2*σ+(1/2-g)*(∑ j, G j b))
    ((1/2-g)*((1-Real.exp (-ν*H))*(∑ j, G j a)-(∑ j, G j b))) g ν H hν hH

def twoPulseLog (ν σ g H : ℝ) (G : Fin N → Fin N → ℝ) (a b i : Fin N)
    (hν : 0 ≤ ν) (hH : 0 ≤ H) : ℝ :=
  Real.exp (-ν*H)*firstPulseLog ν σ g H G a i hν hH+
    switchPulseLog ν σ g H G a b i hν hH

theorem firstPulse_log {ν σ g M H : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1)
    (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    secondPulse (ν := ν) (g := g) hσ hM G hrow hL a b H H i=
      firstPulseLog ν σ g H G a i hν.le hH := by
  have hA : 0 ≤ 1/2-g := by linarith
  have hCa : 0 ≤ ∑ j, G j a := Finset.sum_nonneg fun j _ ↦ hG j a
  have hD : 0 < 2*σ+(1/2-g)*(∑ j, G j a) :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hA hCa)
  change expConv ν 0 _ H=_
  calc
    _ = expConv ν 0 (fun t ↦ max
        (((1/2-g)*G i a+(-((1/2-g)*G i a))*Real.exp (-ν*t))/
          ((2*σ+(1/2-g)*(∑ j, G j a))+(-((1/2-g)*(∑ j, G j a)))*Real.exp (-ν*t))-g) 0) H := by
      apply expConv_congr_on ν 0 hH
      intro t ht
      rw [pulseField_first_fraction hν hσ hg hga hH ht.1 hM G hG hrow hL a b i hia hib]
      simp only [oldCue,newCue,ite_eq_left ht.2,mul_zero,add_zero,firstTail]
      congr 2
      congr 1 <;> ring
    _ = _ := convolution_clipped_log hν hH hD (by
      intro z hz
      exact affine_denominator_pos hD (by linarith) hz.1)

theorem switchPulse_log {ν σ g M H : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1)
    (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    expConv ν 0 (fun t ↦ pulseField σ g G a b H (H+t)
      (firstPulse ν σ g G a b H (H+t)) i) H=
      switchPulseLog ν σ g H G a b i hν.le hH := by
  have hA : 0 ≤ 1/2-g := by linarith
  have hCa : 0 ≤ ∑ j, G j a := Finset.sum_nonneg fun j _ ↦ hG j a
  have hCb : 0 ≤ ∑ j, G j b := Finset.sum_nonneg fun j _ ↦ hG j b
  have hD : 0 < 2*σ+(1/2-g)*(∑ j, G j b) :=
    add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hA hCb)
  have hr : 0 ≤ 1-Real.exp (-ν*H) := firstTail_nonneg hν.le hH
  calc
    _ = expConv ν 0 (fun t ↦ max
        (((1/2-g)*G i b+(1/2-g)*((1-Real.exp (-ν*H))*G i a-G i b)*Real.exp (-ν*t))/
          (2*σ+(1/2-g)*(∑ j, G j b)+
            (1/2-g)*((1-Real.exp (-ν*H))*(∑ j, G j a)-(∑ j, G j b))*Real.exp (-ν*t))-g) 0) H := by
      apply expConv_congr_on ν 0 hH
      intro t ht
      rw [pulseField_first_fraction hν hσ hg hga hH (add_nonneg hH ht.1) hM
        G hG hrow hL a b i hia hib,oldCue_after ht.1,newCue_after ht.1]
      simp only [firstTail]
      congr 2
      congr 1 <;> ring
    _ = _ := convolution_clipped_log hν hH hD (by
      intro z hz
      apply affine_denominator_pos hD _ hz.1
      have hm := mul_nonneg (mul_nonneg hA hr) hCa
      nlinarith)

theorem twoPulse_log {ν σ g M H : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1)
    (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    secondPulse (ν := ν) (g := g) hσ hM G hrow hL a b H (2*H) i=
      twoPulseLog ν σ g H G a b i hν.le hH := by
  have hf := pulseField_integrable (g := g) hσ hM G hrow hL a b H
    (firstPulsePath (ν := ν) (g := g) hσ hM G hrow hL a b H) i 0 (H+H)
  change IntervalIntegrable (fun t ↦ pulseField σ g G a b H t
    (firstPulse ν σ g G a b H t) i) volume 0 (H+H) at hf
  change expConv ν 0 _ (2*H)=_
  rw [show 2*H=H+H by ring,expConv_restart ν 0 hH hH hf]
  rw [expConv_initial_split, switchPulse_log hν hσ hg hga hH hM G hG hrow hL a b i hia hib]
  have hh := firstPulse_log hν hσ hg hga hH hM G hG hrow hL a b i hia hib
  change expConv ν 0 _ H=_ at hh
  rw [hh]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily
