import MindFormal.Equations.CompanionTransactions.ValueContrast
import MindFormal.Run.CountableScopeRepair.CompleteValues
import MindFormal.Run.CompanionFoundations.Writers

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

def valueBand {N n : ℕ} {V Λ : Type*} [Fintype V]
    (ell : Fin N → ℝ) (b : Fin n) (h : V) : CoordinateIndex (Fin N) n V Λ → ℝ :=
  fun c ↦ match c with
    | .inr (.inr (.inl (i,j,a))) => if j = b ∧ a = h then ell i else 0
    | _ => 0

theorem valueBand_sum {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]
    (ell : Fin N → ℝ) (b : Fin n) (h : V)
    (f : CoordinateIndex (Fin N) n V Λ → ℝ) :
    (∑ c, valueBand ell b h c * f c) =
      ∑ i, ell i * f (.inr (.inr (.inl (i,b,h)))) := by
  classical
  simp [valueBand, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Countable J] in
/-- The native systematic shared-horizon value contrast, with all
coefficients evaluated on the actual continued state and sensed return. -/
theorem native_value_projection (a : A) (ell : Fin (N a) → ℝ)
    (b : Fin (n a)) (h : V a) (t : ℝ≥0) (ω : Ω) :
    (∑ c, valueBand ell b h c * writer E a t ω c) =
      (∑ i, ell i * (E.observed.member a).presence
        (mindTrace (E.observed.path a t ω) i)) * (E.observed.member a).η b *
          (E.observed.member a).response
            (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
              (E.observed.path a t ω) h) b := by
  rw [valueBand_sum]
  exact value_projection _ _ _ _ ell b h

omit [Countable J] in
/-- Presence annihilation cancels the accumulated complete III drift.
The actual activity floor has no III component. No stochastic innovation
or derivative-of-presence term is dropped. -/
theorem native_value_finite_zero (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : Fin (N a) → ℝ) (b : Fin (n a)) (h : V a) (H : ℝ≥0)
    (balance : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * (E.observed.member a).presence
        (mindTrace (E.observed.path a t ω) i)) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a (valueBand ell b h) H t ω = 0 := by
  classical
  filter_upwards [writer_integrable E H, CompanionFoundations.unreflected_push E floor,
    balance] with ω hi hp hb t ht
  unfold finitePart
  rw [valueBand_sum]
  have hin (i : Fin (N a)) : IntegrableOn
      (fun s ↦ ell i * writer E a s ω (.inr (.inr (.inl (i,b,h)))))
      (Ioc 0 t) timeMeasure :=
    ((hi a _).mono_set (Ioc_subset_Ioc le_rfl ht)).const_mul _
  calc
    _ = ∑ i, ∫ s in Ioc 0 t,
        ell i * writer E a s ω (.inr (.inr (.inl (i,b,h)))) ∂timeMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hp a t _ (by intro k hk; cases hk), add_zero]
      rw [timePrimitive, min_eq_left ht, integral_const_mul]
    _ = ∫ s in Ioc 0 t, (∑ i,
        ell i * writer E a s ω (.inr (.inr (.inl (i,b,h))))) ∂timeMeasure :=
      (integral_finsetSum _ (fun i _ ↦ hin i)).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← valueBand_sum ell b h, native_value_projection, hb s (hs.2.trans ht)]
      simp only [zero_mul, Pi.zero_apply]

omit [Countable J] in
/-- On a zero-surprise history, III has zero systematic contrast for
every direction. Presence annihilation is not needed for this cancellation.
The zero-surprise condition is checked on the full continued residual. -/
theorem native_value_zero_surprise (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : Fin (N a) → ℝ) (b : Fin (n a)) (h : V a) (H : ℝ≥0)
    (surprise : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
        (E.observed.path a t ω) h = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, finitePart E a (valueBand ell b h) H t ω = 0 := by
  classical
  filter_upwards [writer_integrable E H, CompanionFoundations.unreflected_push E floor,
    surprise] with ω hi hp hz t ht
  unfold finitePart
  rw [valueBand_sum]
  have hin (i : Fin (N a)) : IntegrableOn
      (fun s ↦ ell i * writer E a s ω (.inr (.inr (.inl (i,b,h)))))
      (Ioc 0 t) timeMeasure :=
    ((hi a _).mono_set (Ioc_subset_Ioc le_rfl ht)).const_mul _
  calc
    _ = ∑ i, ∫ s in Ioc 0 t,
        ell i * writer E a s ω (.inr (.inr (.inl (i,b,h)))) ∂timeMeasure := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hp a t _ (by intro k hk; cases hk), add_zero]
      rw [timePrimitive, min_eq_left ht, integral_const_mul]
    _ = ∫ s in Ioc 0 t, (∑ i,
        ell i * writer E a s ω (.inr (.inr (.inl (i,b,h))))) ∂timeMeasure :=
      (integral_finsetSum _ (fun i _ ↦ hin i)).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [← valueBand_sum ell b h, native_value_projection, hz s (hs.2.trans ht)]
      simp only [(E.admitted a).response_zero, Pi.zero_apply, mul_zero]

/-- Original-noise annihilation plus the derived zero systematic part
gives pathwise constancy simultaneously at every time in the horizon. -/
theorem native_value_constant (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (ell : Fin (N a) → ℝ) (b : Fin (n a)) (h : V a) (H : ℝ≥0)
    (balance : ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * (E.observed.member a).presence
        (mindTrace (E.observed.path a t ω) i)) = 0)
    (rows : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ j,
      (∑ i, ell i * (E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
          (.inr (.inr (.inl (i, b, h)))) j) = 0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      (∑ i, ell i * mindValue (E.observed.path a t ω) i b h) =
        ∑ i, ell i * mindValue (E.observed.path a 0 ω) i b h := by
  have hf := native_value_finite_zero E floor a ell b h H balance
  have hz := (stopped_constancy_iff E a (valueBand ell b h) H
    (fun _ ↦ (⊤ : WithTop ℝ≥0)) (by intro t; simp)).mpr
      ⟨by simpa only [ItoFiltration.stopTime_of_le le_top] using hf, ?_⟩
  · filter_upwards [hz] with ω hw t ht
    simpa only [ItoFiltration.stopTime_of_le le_top,
      CountableScopeRepair.CompleteProjection.read, valueBand_sum, mindValue] using hw t ht
  · filter_upwards [rows] with ω hw
    filter_upwards [hw] with t ht _ j
    simpa only [loading, valueBand_sum] using ht j

end
end MindFormal.CompanionTransactions
