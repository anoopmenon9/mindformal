import MindFormal.Run.A617Choice.Stationary
import MindFormal.Tools.EncounterIncidence.Expectation
import MindFormal.Tools.A617Choice.StationaryCalculus

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def presence (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)

def presenceRate (a : A) (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  assembledPresenceRate (E.observed.member a).drift (E.observed.path a t ω) i

def retention (a : A) (i : Fin (N a)) (v : V a) (t : ℝ≥0) (ω : Ω) : ℝ :=
  presence E a i t ω * (presence E a i t ω / (E.observed.member a).drift.τ v -
    presenceRate E a i t ω)

def otherContent (a : A) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    (presenceRate E a j t ω - presence E a j t ω / (E.observed.member a).drift.τ v) *
      mindValue (E.observed.path a t ω) j k v

/-- The differentiability hold concerns this actual presence curve on
nonnegative times. The real extension only expresses its right derivative
at zero in the usual dominated differentiation theorem. -/
structure NativeSquare (a : A) (i : Fin (N a)) extends
    SquareDifferentiation (μ := μ) (presence E a i 0) (presenceRate E a i 0) where
  native_curve : ∀ t, 0 ≤ t → ∀ ω, curve t ω = presence E a i t.toNNReal ω

theorem native_retention (a : A) (i : Fin (N a)) (v : V a)
    (S : NativeSquare E a i) :
    (∫ ω, retention E a i v 0 ω ∂μ) =
      (∫ ω, (presence E a i 0 ω) ^ 2 ∂μ) / (E.observed.member a).drift.τ v :=
  stationary_retention _ S.toSquareDifferentiation

/-- Separating one actual III coefficient preserves every other content. -/
theorem residual_split (a : A) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (t : ℝ≥0) (ω : Ω) :
    presence E a i t ω * assembledResidual (E.observed.member a).drift
        (E.observed.input t ω a) (E.observed.path a t ω) v k =
      presence E a i t ω * (E.observed.member a).drift.reward
        (E.observed.input t ω a) k +
      presence E a i t ω * otherContent E a i k v t ω -
      retention E a i v t ω * mindValue (E.observed.path a t ω) i k v := by
  have hs := Finset.sum_erase_add (s := Finset.univ)
    (f := fun j ↦ (presenceRate E a j t ω -
      presence E a j t ω / (E.observed.member a).drift.τ v) *
        mindValue (E.observed.path a t ω) j k v) (Finset.mem_univ i)
  change presence E a i t ω * ((E.observed.member a).drift.reward
    (E.observed.input t ω a) k + ∑ j, (presenceRate E a j t ω -
      presence E a j t ω / (E.observed.member a).drift.τ v) *
        mindValue (E.observed.path a t ω) j k v) = _
  rw [ ← hs]
  unfold otherContent retention
  ring

/-- Only the printed identity-response/delivery and joint moment holds.
The stationary writer equation is proved below, not a field of this record. -/
structure EncounterHolds (a : A) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (event : Set Ω) (d₀ d₁ : ℝ) : Prop where
  measurable_event : MeasurableSet event
  response : ∀ z, (E.observed.member a).drift.response z k = z k
  delivery : ∀ ω, (E.observed.member a).drift.reward (E.observed.input 0 ω a) k =
    d₀ + d₁ * event.indicator (fun _ ↦ (1 : ℝ)) ω
  presence_integrable : Integrable (presence E a i 0) μ
  value_integrable : Integrable (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v) μ
  retention_integrable : Integrable (retention E a i v 0) μ
  retention_value_integrable : Integrable (fun ω ↦ retention E a i v 0 ω *
    mindValue (E.observed.path a 0 ω) i k v) μ
  other_integrable : Integrable (fun ω ↦ presence E a i 0 ω *
    otherContent E a i k v 0 ω) μ

theorem stationary_product (boundary : A648CenteredOccupation.NativeBoundaries E)
    (a : A) (t : ℝ≥0) (i : Fin (N a)) (k : Fin (n a)) (v : V a)
    (H : A617Judgment.StationaryMoments E a t (.inr (.inr (.inl (i, k, v)))))
    (hm : OriginalMartingale E a (.inr (.inr (.inl (i, k, v)))))
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁) :
    (∫ ω, retention E a i v 0 ω * mindValue (E.observed.path a 0 ω) i k v ∂μ) =
      d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
      d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
      (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ) := by
  have hb := value_balance E boundary a t i k v H hm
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
    (hm : OriginalMartingale E a (.inr (.inr (.inl (i, k, v)))))
    (event : Set Ω) (d₀ d₁ : ℝ) (K : EncounterHolds E a i k v event d₀ d₁)
    (hH : 0 < ∫ ω, retention E a i v 0 ω ∂μ) :
    (∫ ω, mindValue (E.observed.path a 0 ω) i k v ∂μ) =
      (d₀ * (∫ ω, presence E a i 0 ω ∂μ) +
       d₁ * (∫ ω in event, presence E a i 0 ω ∂μ) +
       (∫ ω, presence E a i 0 ω * otherContent E a i k v 0 ω ∂μ) -
       EncounterIncidence.jointCovariance μ (retention E a i v 0)
         (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v)) /
        (∫ ω, retention E a i v 0 ω ∂μ) := by
  have hp := stationary_product E boundary a t i k v H hm event d₀ d₁ K
  apply (eq_div_iff hH.ne').mpr
  unfold EncounterIncidence.jointCovariance
  linarith

end
end MindFormal.A617Choice
