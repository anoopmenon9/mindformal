import MindFormal.Chapters.Ch12.StationaryWriterRows.Moments
import MindFormal.Tools.StationaryWriterRows.Reference
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Necessary coefficient identities at a compatible constant, noise-free
reference, evaluated using the actual stream/pulse/state. Persistence also
requires the native focus, release clocks, memory and returned input to
remain compatible; coefficient balance alone asserts none of those. -/
def ReferenceConclusions (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) : Prop :=
  let G := E.supportHistory ω
  (∀ i, G.x t i = G.target i t) ∧
  (∀ i l, G.r t i l = G.x t i) ∧
  (∀ i, 0 < G.x t i → ∀ j,
    G.W t i j = G.p t j * ((1 - G.data.β) * G.e t i + G.data.β * G.x t i) /
      (G.data.β * G.x t i + (1 - G.data.β) * (∑ k, G.p t k * G.x t k))) ∧
  (∀ i, G.x t i = 0 → ∀ j, G.p t j * (G.e t i - ∑ k, G.x t k * G.W t i k) = 0) ∧
  (∀ i b a, G.p t i * G.data.η b * G.data.response
    (fun b' ↦ G.data.reward (G.input t) b' -
      ∑ j, G.p t j / G.data.τ a * G.v t j b' a) b = 0)

theorem native_reference (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (hbal : assembledDrift E.mind.drift ((E.supportHistory ω).input t)
      ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) = 0) :
    ReferenceConclusions E ω t := by
  let G := E.supportHistory ω
  have hh := (Judgment.pointwise_balance_own E ω t).mp hbal
  have hbr (i j : Fin N) :
      bracket G.data.β (G.e t i) (G.x t i) (G.p t) (G.x t) (G.W t i) j = 0 := by
    have hsum : (∑ k, G.x t k * G.W t i k) = ∑ k, G.W t i k * G.x t k := by
      apply Finset.sum_congr rfl; intro k _; exact mul_comm _ _
    unfold bracket
    rw [hsum]
    exact hh.2.2.1 i j
  refine ⟨hh.1, hh.2.1, ?_, ?_, ?_⟩
  · intro i hi
    exact (positive_reference (G.p t) (G.x t) (G.W t i)
      E.admission.binding_positive E.admission.binding_lt_one hi
      (fun j ↦ E.admission.presence_nonnegative _ ((G.realPath t).property.2 j))
      (G.realPath t).property.1 (hbr i)).2
  · intro i hi
    change G.x t i = 0 at hi
    apply (zero_reference (G.p t) (G.x t) (G.W t i) E.admission.binding_lt_one).mp
    have hh' := hbr i
    rw [hi] at hh'
    exact hh'
  · intro i b a
    have hv : G.p t i * G.data.response
        (fun b' ↦ G.data.reward (G.input t) b' -
          ∑ j, G.p t j / G.data.τ a * G.v t j b' a) b = 0 := hh.2.2.2 i b a
    change G.p t i * G.data.η b * G.data.response _ b = 0
    calc
      _ = G.data.η b * (G.p t i * G.data.response
          (fun b' ↦ G.data.reward (G.input t) b' -
            ∑ j, G.p t j / G.data.τ a * G.v t j b' a) b) := by ring
      _ = 0 := mul_eq_zero_of_right _ hv

/-- Activity reflection is discharged natively at the printed regime holds;
it is never dropped when taking the stationary expectation. -/
theorem activity_reflection (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0)
    (ht : 0 < t) (i : Fin N)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).x 0 i) E.ground.μ)
    (hD : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) (.inr (.inl i)))
      (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hpush : Integrable (fun ω ↦ (E.supportHistory ω).realPush t i) E.ground.μ)
    (hstat : IdentDistrib (fun ω ↦ (E.supportHistory ω).x t i)
      (fun ω ↦ (E.supportHistory ω).x 0 i) E.ground.μ E.ground.μ)
    (hstatD : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inl i)))
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inr (.inl i)))
      E.ground.μ E.ground.μ) :
    (∫ ω, (E.supportHistory ω).data.activity.ν *
      ((E.supportHistory ω).target i 0 - (E.supportHistory ω).x 0 i) ∂E.ground.μ) +
      (∫ ω, (E.supportHistory ω).realPush t i ∂E.ground.μ) / t = 0 := by
  exact Judgment.stationary_drift_balance_own E t ht (.inr (.inl i)) h0 hD hpush
    (Judgment.own_activity_mean E t i) hstat hstatD

/-- Multiplying a stationary increment by a changing cue retains its flux.
Thus the unconditional activity balance cannot just be conditioned on the
cue. This identity is pathwise, so it also covers endogenous cue switches. -/
theorem cue_flux (cue₀ cue₁ x₀ x₁ : ℝ) :
    cue₁ * x₁ - cue₀ * x₀ = cue₀ * (x₁ - x₀) + (cue₁ - cue₀) * x₁ := by ring

end
end MindFormal.StationaryWriterRows
