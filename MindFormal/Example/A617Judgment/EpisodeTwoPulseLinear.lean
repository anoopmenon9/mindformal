import MindFormal.Example.A617Judgment.EpisodeTwoPulseShape
import MindFormal.Tools.A617Judgment.EpisodeProbabilityUnits
set_option linter.style.header false

/-! Threshold and whole-pool corrections to the two-exponential leading
read. The numerator and both column sums are bounded before convolution. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query MindFormal.LikelihoodCalculus
open scoped BigOperators
variable {N : ℕ}

def pulsePoolCost (σ g wmax Ca Cb : ℝ) : ℝ :=
  g+(1/2-g)^2*wmax*max Ca Cb/(4*σ^2)

theorem pulseField_linear_error {ν σ g M H t wmax : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hwm : ∀ i j, G i j ≤ wmax) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    |pulseField σ g G a b H t (firstPulse ν σ g G a b H t) i-
      linearPulseForcing ν H ((1/2-g)*G i a/(2*σ)) ((1/2-g)*G i b/(2*σ)) t| ≤
      pulsePoolCost σ g wmax (∑ j, G j a) (∑ j, G j b) := by
  let A := 1/2-g
  let α := oldCue ν H A t
  let β := newCue ν H A t
  let Ca := ∑ j, G j a
  let Cb := ∑ j, G j b
  let Cmax := max Ca Cb
  let e := if t ≤ H then a else b
  have hA : 0 ≤ A := by dsimp [A]; linarith
  obtain ⟨hα,hβ,hab⟩ := cue_nonnegative hν.le hH hA ht
  have hshape : firstPulse ν σ g G a b H t=
      fun j ↦ (if j=a then α else 0)+(if j=b then β else 0) := by
    funext j
    exact firstPulse_shape hν hσ hg hga hH ht hM G hrow hL a b j
  have hCa : 0 ≤ Ca := Finset.sum_nonneg fun j _ ↦ hG j a
  have hCb : 0 ≤ Cb := Finset.sum_nonneg fun j _ ↦ hG j b
  have hCmax : 0 ≤ Cmax := hCa.trans (le_max_left _ _)
  have hwm0 : 0 ≤ wmax := (hG a a).trans (hwm a a)
  let num := G i a*α+G i b*β
  let load := Ca*α+Cb*β
  have hnum0 : 0 ≤ num := add_nonneg (mul_nonneg (hG i a) hα) (mul_nonneg (hG i b) hβ)
  have hload0 : 0 ≤ load := add_nonneg (mul_nonneg hCa hα) (mul_nonneg hCb hβ)
  have hnum : num ≤ A*wmax := by
    calc
      _ ≤ wmax*α+wmax*β := add_le_add
        (mul_le_mul_of_nonneg_right (hwm i a) hα)
        (mul_le_mul_of_nonneg_right (hwm i b) hβ)
      _ = wmax*(α+β) := by ring
      _ ≤ wmax*A := mul_le_mul_of_nonneg_left hab hwm0
      _ = _ := by ring
  have hload : load ≤ A*Cmax := by
    calc
      _ ≤ Cmax*α+Cmax*β := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left Ca Cb) hα)
        (mul_le_mul_of_nonneg_right (le_max_right Ca Cb) hβ)
      _ = Cmax*(α+β) := by ring
      _ ≤ Cmax*A := mul_le_mul_of_nonneg_left hab hCmax
      _ = _ := by ring
  have hfield : pulseField σ g G a b H t (firstPulse ν σ g G a b H t) i=
      max (num/(2*σ+load)-g) 0 := by
    have he : i ≠ e := by dsimp [e]; split_ifs <;> assumption
    have hpf : pulseField σ g G a b H t (firstPulse ν σ g G a b H t)=
        field σ g G e (firstPulse ν σ g G a b H t) := by
      dsimp only [pulseField,e]
      split_ifs <;> rfl
    rw [hpf]
    change max (raw σ G e (firstPulse ν σ g G a b H t) i /
      pool σ (raw σ G e (firstPulse ν σ g G a b H t))-g) 0=_
    rw [hshape,raw_two_cues hσ.le hα hβ G hG a b e i,
      pool_two_cues hσ.le hα hβ G hG a b e,ite_eq_right he,zero_add]
    simp only [num, load, Ca, Cb, α, β, add_assoc]
  have hlinear : num/(2*σ)=
      linearPulseForcing ν H (A*G i a/(2*σ)) (A*G i b/(2*σ)) t := by
    dsimp only [num,α,β,oldCue,newCue,linearPulseForcing]
    split_ifs <;> ring
  rw [hfield,← hlinear]
  have hclip := clipped_share_error (show 0 ≤ num/(2*σ+load) by positivity) hg
  have hd := denominator_error (show (0:ℝ) ≤ 1 by norm_num) hσ hnum0 hnum hload0
  simp only [one_mul] at hd
  have hd' : |num/(2*σ+load)-num/(2*σ)| ≤ A^2*wmax*Cmax/(4*σ^2) := by
    apply hd.trans
    have hm := mul_le_mul_of_nonneg_left hload (mul_nonneg hA hwm0)
    apply (div_le_div_of_nonneg_right hm (show 0 ≤ 4*σ^2 by positivity)).trans_eq
    ring
  exact (abs_sub_le _ (num/(2*σ+load)) _).trans (add_le_add hclip hd')

theorem secondPulse_linear_error {ν σ g M H wmax : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 ≤ g) (hga : g ≤ 1 / 2)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hwm : ∀ i j, G i j ≤ wmax) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b i : Fin N) (hia : i ≠ a) (hib : i ≠ b) :
    |secondPulse (ν := ν) (g := g) hσ hM G hrow hL a b H (2*H) i-
      ((1/2-g)*G i a/(2*σ)*oldPulse (ν*H)+
        (1/2-g)*G i b/(2*σ)*newPulse (ν*H))| ≤
      pulsePoolCost σ g wmax (∑ j, G j a) (∑ j, G j b) := by
  have hwm0 : 0 ≤ wmax := (hG a a).trans (hwm a a)
  have hCa : 0 ≤ ∑ j, G j a := Finset.sum_nonneg fun j _ ↦ hG j a
  have hδ : 0 ≤ pulsePoolCost σ g wmax (∑ j, G j a) (∑ j, G j b) := by
    unfold pulsePoolCost
    exact add_nonneg hg (div_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) hwm0) (hCa.trans (le_max_left _ _)))
      (by positivity))
  have he := PageReductions.convolution_uniform_le hν (by linarith : 0 ≤ 2*H) hδ
    (pulseField_integrable hσ hM G hrow hL a b H
      (firstPulsePath (ν := ν) (g := g) hσ hM G hrow hL a b H) i 0 (2*H))
    (linearPulseForcing_integrable ν H ((1/2-g)*G i a/(2*σ))
      ((1/2-g)*G i b/(2*σ)) 0 (2*H))
    (Filter.Eventually.of_forall fun r hr ↦
      pulseField_linear_error hν hσ hg hga hH hr.1 hM G hG hwm hrow hL a b i hia hib)
  rw [linearPulse_coefficients hH] at he
  exact he

end
end MindFormal.A617Judgment.EpisodeFamily
