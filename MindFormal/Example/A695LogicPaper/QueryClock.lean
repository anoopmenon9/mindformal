import MindFormal.Example.A695LogicPaper.QueryExpansion
import MindFormal.Tools.A695LogicPaper.ConvolutionClock

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.ShortQuery
noncomputable section
open Set MeasureTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open PageReductions.Query
open scoped NNReal
variable {N : ℕ}

def clockPath (ν : ℝ) (x : C(ℝ,Fin N → ℝ)) : C(ℝ,Fin N → ℝ) :=
  x.comp ⟨(fun t ↦ ν*t),by fun_prop⟩

theorem clock_volterra {ν σ g : ℝ} (hν : 0 < ν) (H : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (e : Fin N) (x : C(ℝ,Fin N → ℝ))
    (hx : ∀ t ∈ Icc (0:ℝ) (ν*H),∀ i,
      x t i=expConv 1 0 (fun s ↦ field σ g G e (x s) i) t) :
    ∀ t ∈ Icc (0:ℝ) H,∀ i,
      clockPath ν x t i=expConv ν 0 (fun s ↦ field σ g G e (clockPath ν x s) i) t := by
  intro t ht i
  change x (ν*t) i=expConv ν 0 (fun s ↦ field σ g G e (x (ν*s)) i) t
  rw [hx (ν*t) ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩ i]
  exact (convolution_clock ν t (fun s ↦ field σ g G e (x s) i)).symm

/-- The expansion is in physical time: its short parameter is nu times
the elapsed query time, with the same positive finite activity rate. -/
theorem physical_frozen_expansion {ν σ g M : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hg : 0 < g) (hga : g < 1/2) (hM : 0 ≤ M)
    (H : ℝ≥0) (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) (hL : rate N σ M < 1)
    (hpos : ∀ i j,0 ≤ G i j) (hself : (1/2:ℝ)*|G e e| < σ) :
    ∃ x : C(ℝ,Fin N → ℝ),
      (∀ t ∈ Icc (0:ℝ) H,∀ i,
        x t i=expConv ν 0 (fun s ↦ field σ g G e (x s) i) t) ∧
      (∀ t ∈ Icc (0:ℝ) H,∀ i,0 ≤ x t i ∧ x t i ≤ 1-g) ∧ x 0=0 ∧
      ∀ t ∈ Icc (0:ℝ) H,∀ i,i ≠ e →
        |x t i-G i e/(8*σ)*(ν*t)^2| ≤
          (1/2-g)*(rate N σ M)^2/(1-rate N σ M)*thirdTail 1 (ν*t)+
          (1+rate N σ M)*g+
          queryC (1/2) G e i*queryB (1/2) G e/(2*σ)^2*(ν*t)*secondTail 1 (ν*t)+
          G i e/(4*σ)*|secondTail 1 (ν*t)-(ν*t)^2/2| := by
  let H' : ℝ≥0 := ⟨ν*H,by positivity⟩
  obtain ⟨x,hx,hb,h0,he⟩ := frozen_expansion hσ hg hga hM H' G e hrow hL hpos hself
  refine ⟨clockPath ν x,clock_volterra hν H G e x hx,?_,?_,?_⟩
  · intro t ht i
    exact hb (ν*t) ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩ i
  · change x (ν*0)=0
    simpa only [mul_zero] using h0
  · intro t ht i hie
    exact he (ν*t) ⟨mul_nonneg hν.le ht.1,mul_le_mul_of_nonneg_left ht.2 hν.le⟩ i hie

end
end MindFormal.A695LogicPaper.ShortQuery
