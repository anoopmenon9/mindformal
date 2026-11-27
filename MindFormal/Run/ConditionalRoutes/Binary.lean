import MindFormal.Run.ConditionalRoutes.Native
import MindFormal.Run.ConditionalRoutes.Population

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Quantitative binary errors from native window guards. The hypotheses
are explicit; no concrete acquired pair is supplied by these helpers. -/
namespace MindFormal.ConditionalRoutes
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def answerProbability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (L U : ℝ) (w : Fin N) : ℝ := E.ground.μ.real (answerEvent E H L U w)

/-- A high-mass guard certificate gives a separately priced native
binary error. The false branch excludes all endorsements in the window;
the true branch derives a recorded endorsement with every rival excluded.
Earlier events and their refractory clocks remain in the native schedule. -/
theorem native_binary_error (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (L U : ℝ) (w : Fin N) (b : Bool) (good : Set Ω) (hm : MeasurableSet good)
    (Q : ℝ) (hmass : 1-Q ≤ E.ground.μ.real good) (hL : 0 ≤ L) (hU : U ≤ H)
    (hspan : ∀ ω ∈ good, L+(E.supportHistory ω).pause false ≤ U)
    (hg : ∀ ω ∈ good, if b then
      (∀ t ∈ Icc L U, 0 ≤ (E.supportHistory ω).reads.guards false
        ((E.supportHistory ω).realPath t) w) ∧
      (∀ t ∈ Icc L U, ∀ i, i ≠ w → (E.supportHistory ω).reads.guards false
        ((E.supportHistory ω).realPath t) i < 0)
      else ∀ t ∈ Icc L U, (E.supportHistory ω).reads.guards false
        ((E.supportHistory ω).realPath t) w < 0) :
    |answerProbability E H L U w-(if b then 1 else 0)| ≤ Q := by
  let := E.ground.probability
  let A := answerEvent E H L U w
  have hp0 : 0 ≤ E.ground.μ.real A := measureReal_nonneg
  have hp1 : E.ground.μ.real A ≤ 1 := by
    calc
      _ ≤ E.ground.μ.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  have hgood : E.ground.μ.real good+E.ground.μ.real goodᶜ = 1 :=
    probReal_add_probReal_compl hm
  cases b
  · have hs : A ⊆ goodᶜ := by
      intro ω hω hωg
      obtain ⟨k,t,ht,he⟩ := (answerEvent_iff_native E H L U w ω).mp hω
      exact native_answer_excluded ((E.supportHistory ω).native H false) w
        (hg ω hωg) k t ht he
    have hp := measureReal_mono (μ := E.ground.μ) hs
    change |E.ground.μ.real A-0| ≤ Q
    rw [sub_zero,abs_of_nonneg hp0]
    linarith
  · have hs : good ⊆ A := by
      intro ω hω
      have hg' := hg ω hω
      apply (answerEvent_iff_native E H L U w ω).mpr
      exact native_answer_in_window ((E.supportHistory ω).native H false)
        hL (hspan ω hω) hU w hg'.1 hg'.2
    have hp := measureReal_mono (μ := E.ground.μ) hs
    change |E.ground.μ.real A-1| ≤ Q
    rw [abs_of_nonpos (sub_nonpos.mpr hp1)]
    linarith

end
end MindFormal.ConditionalRoutes
