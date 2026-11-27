import MindFormal.Example.A617Judgment.EpisodeTwoPulsePicard
set_option linter.style.header false

/-! Exact first iterate before and after replacement. Activity inherited
from the first display decays through the second; it is never erased. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
variable {N : ℕ}

theorem firstPulse_before {ν σ g H t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hga : g ≤ 1 / 2) (ht : 0 ≤ t) (htH : t ≤ H)
    (G : Fin N → Fin N → ℝ) (a b : Fin N) :
    firstPulse ν σ g G a b H t=firstQuery ν (1/2-g) a t := by
  rw [firstQuery_eq ν hν hσ hg (by linarith) G a t]
  funext i
  apply expConv_congr_on ν 0 ht
  intro s hs
  simp only [pulseField,ite_eq_left (hs.2.trans htH)]

theorem firstPulse_after {ν σ g M H t : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 ≤ g) (hga : g ≤ 1 / 2) (hH : 0 ≤ H) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (G : Fin N → Fin N → ℝ) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) (a b : Fin N) (i : Fin N) :
    firstPulse ν σ g G a b H (H+t) i=
      Real.exp (-ν*t)*(if i=a then (1/2-g)*firstTail ν H else 0)+
        (if i=b then (1/2-g)*firstTail ν t else 0) := by
  have hf := pulseField_integrable (g := g) hσ hM G hrow hL a b H 0 i 0 (H+t)
  change IntervalIntegrable (fun r ↦ pulseField σ g G a b H r 0 i) volume 0 (H+t) at hf
  change expConv ν 0 (fun r ↦ pulseField σ g G a b H r 0 i) (H+t)=_
  rw [expConv_restart ν 0 hH ht hf]
  have hfirst := congrFun (firstPulse_before hν hσ hg hga hH le_rfl G a b) i
  change expConv ν 0 (fun r ↦ pulseField σ g G a b H r 0 i) H=
    firstQuery ν (1/2-g) a H i at hfirst
  rw [hfirst]
  have hafter : expConv ν (firstQuery ν (1/2-g) a H i)
      (fun s ↦ pulseField σ g G a b H (H+s) 0 i) t =
      expConv ν (firstQuery ν (1/2-g) a H i) (fun _ ↦ field σ g G b 0 i) t := by
    apply expConv_congr_on_Ioc ν _ ht
    intro s hs
    simp only [pulseField,ite_eq_right (by linarith [hs.1] : ¬H+s ≤ H)]
  rw [hafter,expConv_const hν]
  rw [field_zero hσ hg]
  have ha : 0 ≤ 1/2-g := by linarith
  simp only [firstQuery,max_eq_left ha]
  by_cases hi : i=b <;> simp [hi]

end
end MindFormal.A617Judgment.EpisodeFamily
