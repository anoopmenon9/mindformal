import MindTag
import MindFormal.Tools.A641Awareness.CheapTalk
import Mathlib.Probability.ConditionalProbability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set

def talkPrior : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
def talkCell (N : ℕ) (bias : ℝ) (j : Fin N) : Set ℝ :=
  Icc (talkCut N bias j) (talkCut N bias (j+1))

theorem talk_cell_subset {N : ℕ} (hN : 0 < N) {bias : ℝ}
    (hw : ∀ j : Fin N,0 < talkWidth N bias j) (j : Fin N) :
    talkCell N bias j ⊆ Icc 0 1 := by
  have hlo : 0 ≤ talkCut N bias j := by
    by_cases hj : j.val=0
    · simp [hj,(talk_endpoints hN bias).1]
    · have hh := talk_cut_strict hw 0 j (by omega) j.isLt.le
      rw [(talk_endpoints hN bias).1] at hh
      exact hh.le
  have hhi : talkCut N bias (j+1) ≤ 1 := by
    by_cases hj : j.val+1=N
    · rw [hj,(talk_endpoints hN bias).2]
    · have hh := talk_cut_strict hw (j+1) N (by omega) le_rfl
      rw [(talk_endpoints hN bias).2] at hh
      exact hh.le
  exact Icc_subset_Icc hlo hhi

theorem talk_cell_prior {N : ℕ} (hN : 0 < N) {bias : ℝ}
    (hw : ∀ j : Fin N,0 < talkWidth N bias j) (j : Fin N) :
    talkPrior.real (talkCell N bias j)=talkWidth N bias j ∧
      cond talkPrior (talkCell N bias j)=cond volume (talkCell N bias j) := by
  have hs := talk_cell_subset hN hw j
  have hcell : MeasurableSet (talkCell N bias j) := measurableSet_Icc
  have hr : talkPrior.restrict (talkCell N bias j)=volume.restrict (talkCell N bias j) := by
    rw [talkPrior,Measure.restrict_restrict hcell,inter_eq_left.mpr hs]
  have hm : talkPrior (talkCell N bias j)=volume (talkCell N bias j) := by
    rw [talkPrior,Measure.restrict_apply hcell,inter_eq_left.mpr hs]
  refine ⟨?_,?_⟩
  · rw [measureReal_def,hm]
    have hn : 0 ≤ talkCut N bias (j+1)-talkCut N bias j := by
      rw [talk_width];exact (hw j).le
    rw [talkCell,Real.volume_Icc,ENNReal.toReal_ofReal hn]
    exact talk_width N bias j
  · simp only [ProbabilityTheory.cond,hm,hr]

/-- MC1.14's uniform quadratic benchmark. P: N messages and fixed
positive bias; H: the printed positive-width condition. C: the explicit
cutpoints partition [0,1], each cell has its printed prior probability
and uniform posterior, each posterior-mean action minimizes receiver
loss among all real actions, and its message minimizes sender loss among
all cells. Unused messages may repeat cell zero's action and posterior.
This is the calibrated strategic reference: native acquisition, timing,
and exact operational implementation remain the separate part-5 holds. -/
@[clause "21.11" 29]
theorem result_21_11_29_L645 {N : ℕ} (hN : 0 < N) {bias : ℝ} (hb : 0 < bias)
    (hwidth : 2*bias*N*((N:ℝ)-1)<1) :
    talkCut N bias 0=0 ∧ talkCut N bias N=1 ∧
    (∀ j : Fin N,talkCut N bias (j+1)-talkCut N bias j=
      (1:ℝ)/N+2*bias*(2*j+1-N)) ∧
    ((∀ j : Fin N,0 < talkWidth N bias j) ↔ 2*bias*N*((N:ℝ)-1)<1) ∧
    (∀ θ : ℝ,0 ≤ θ → θ ≤ 1 → ∃ j : Fin N,θ ∈ talkCell N bias j) ∧
    (∀ j : Fin N,talkPrior.real (talkCell N bias j)=talkWidth N bias j ∧
      cond talkPrior (talkCell N bias j)=cond volume (talkCell N bias j)) ∧
    (∀ (j : Fin N) (a : ℝ),
      (talkWidth N bias j)⁻¹*(∫ θ in talkCut N bias j..talkCut N bias (j+1),
        (θ-talkAction N bias j)^2) ≤
      (talkWidth N bias j)⁻¹*(∫ θ in talkCut N bias j..talkCut N bias (j+1),(θ-a)^2)) ∧
    (∀ (j k : Fin N) θ,θ ∈ talkCell N bias j →
      (θ+bias-talkAction N bias j)^2 ≤ (θ+bias-talkAction N bias k)^2) := by
  have hw := (talk_width_positive hN hb).mpr hwidth
  refine ⟨(talk_endpoints hN bias).1,(talk_endpoints hN bias).2,?_,
    talk_width_positive hN hb,?_,?_,?_,?_⟩
  · intro j;exact talk_width N bias j
  · intro θ hθ₀ hθ₁
    exact talk_cell_exists hN hθ₀ hθ₁
  · exact talk_cell_prior hN hw
  · intro j a
    have hlu : talkCut N bias j < talkCut N bias (j+1) := by
      have hh := hw j
      rw [← talk_width] at hh
      linarith
    unfold talkAction
    simpa only [talk_width] using uniform_cell_receiver_best (a:=a) hlu
  · intro j k θ hθ
    exact talk_sender_best hw j k hθ.1 hθ.2

end
end MindFormal.A641Awareness
