import MindFormal.Run.A683ExperienceMean.Stationary

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A683ExperienceMean
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld A617Choice
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Full product balance from the one actual innovation integral; no
whole-process martingale or mean writer equation is an input. -/
theorem stationary_product (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hzero : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0)
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁) :
    (∫ ω, retention E a i v 0 ω * mindValue (E.observed.path a 0 ω) i k v ∂μ) =
      d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
      d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
      (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ) := by
  have hb := value_balance E boundary a t i k v H hzero
  have hi := K.presence_integrable.indicator K.measurable_event
  have hp (ω : Ω) :
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
        (E.observed.member a).drift.η k * (E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
            (E.observed.path a 0 ω) v) k =
      (E.observed.member a).drift.η k *
        ((d₀ * presence E a i 0 ω + d₁ * event.indicator (presence E a i 0) ω) +
          presence E a i 0 ω * otherContent E a i k v 0 ω -
          retention E a i v 0 ω * mindValue (E.observed.path a 0 ω) i k v) := by
    rw [K.response]
    change presence E a i 0 ω * _ * _ = _
    rw [mul_right_comm, residual_split, K.delivery]
    by_cases hω : ω ∈ event <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
      hω, not_false_eq_true, mul_one, mul_zero] <;> ring
  simp_rw [hp] at hb
  rw [integral_const_mul, integral_sub
    (f := fun ω ↦ d₀ * presence E a i 0 ω + d₁ * event.indicator (presence E a i 0) ω +
      presence E a i 0 ω * otherContent E a i k v 0 ω)
    (g := fun ω ↦ retention E a i v 0 ω * mindValue (E.observed.path a 0 ω) i k v)
    (((K.presence_integrable.const_mul d₀).add (hi.const_mul d₁)).add K.other_integrable)
    K.retention_value_integrable,
    integral_add (f := fun ω ↦ d₀ * presence E a i 0 ω +
      d₁ * event.indicator (presence E a i 0) ω)
      (g := fun ω ↦ presence E a i 0 ω * otherContent E a i k v 0 ω)
      ((K.presence_integrable.const_mul d₀).add (hi.const_mul d₁))
      K.other_integrable,
    integral_add (f := fun ω ↦ d₀ * presence E a i 0 ω)
      (g := fun ω ↦ d₁ * event.indicator (presence E a i 0) ω)
      (K.presence_integrable.const_mul d₀) (hi.const_mul d₁),
    integral_const_mul, integral_const_mul, integral_indicator K.measurable_event] at hb
  have hη := (E.admitted a).learning_positive k
  change 0 < (E.observed.member a).drift.η k at hη
  have hz := (mul_eq_zero.mp hb).resolve_left hη.ne'
  linarith

theorem stationary_covariance (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hzero : (∫ ω, NativeExpectationRepair.innovation E a t
      (.inr (.inr (.inl (i, k, v)))) ω ∂μ) = 0)
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁)
    (hH : 0 < ∫ ω, retention E a i v 0 ω ∂μ) :
    (∫ ω, mindValue (E.observed.path a 0 ω) i k v ∂μ) =
      (d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
       d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
       (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ) -
       EncounterIncidence.jointCovariance μ (retention E a i v 0)
         (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v)) /
        (∫ ω, retention E a i v 0 ω ∂μ) := by
  have hp := stationary_product E boundary a t i k v H hzero event d₀ d₁ K
  apply (eq_div_iff hH.ne').mpr
  unfold EncounterIncidence.jointCovariance
  linarith


end
end MindFormal.A683ExperienceMean
