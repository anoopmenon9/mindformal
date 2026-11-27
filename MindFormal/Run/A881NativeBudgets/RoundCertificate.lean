import MindFormal.Tools.A881NativeBudgets.RoundLaw
import MindFormal.Run.A881NativeBudgets.UsableCount
import MindFormal.Run.A881NativeBudgets.SelectedReturns
import MindFormal.Run.A881NativeBudgets.NoiseBudget
import MindFormal.Equations.A881NativeBudgets.RefreshInput

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A881NativeBudgets
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionBounds CompanionAttention
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Complete round calculation and its original-run consumers. The
comparison can be maintained indefinitely; actual activity conclusions have
only the specified finite horizon and original innovation allowances.
The capped calculation is attainable only when native IV realizes a
feasible maximal selection; its actual releases are derived from the
printed awareness, qualification and all-content score inequalities. -/
structure NativeRoundCertificate : Prop where
  full_pool : ∀ (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (N a)) (b : ℝ), 0 < b →
    (GivenCompleteHistory.target E.observed a t ω i = b ↔
      b < 1 - (E.observed.member a).activity.g ∧
      GivenCompleteHistory.support E.observed a t ω i =
        (b + (E.observed.member a).activity.g) *
          ((E.observed.member a).activity.σ + ∑ j ∈ Finset.univ.erase i,
            GivenCompleteHistory.support E.observed a t ω j) /
              (1 - b - (E.observed.member a).activity.g))
  noise : ∀ [Countable J] (a : A) (H : ℝ≥0)
    (b G : CountableContinuationRepair.Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ),
    (∀ c, 0 < b c) → ∀ (enclosure : Set Ω), MeasurableSet enclosure → ∀ ε : ℝ,
    1 - ε ≤ μ.real enclosure →
    (∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H, ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (G c ^ 2)) →
    ∀ (Q : Ω → Prop), (∀ᵐ ω ∂μ, Q ω) →
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, CountableScopeRepair.rowPrice (b c) (G c ^ 2 * (H : ℝ))) ≤
        μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ c (t : ℝ≥0), t ≤ H →
        |CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω| < b c
  calculation : ∀ (a : A) (b required xₑ : ℝ) (count : ℕ),
    0 < b → 0 < required → required ≤ xₑ → 0 < count →
    RoundCalculation (E.observed.member a).activity.ν
      ((E.observed.member a).pause true) b required xₑ count
  visits : ∀ (m : ℕ)
    (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (_hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (_hup : (E.normal.range a).upper (.inr (.inl i)) = none),
    ∀ᵐ ω ∂μ, ∀ (cut height : Fin m → ℝ) (D xₑ e₀ dT b : ℝ),
      0 ≤ D → D ≤ H → 0 ≤ b →
      (∀ k, ∃ q, ((nativeClock E a H ω true).search q).event = some (cut k, i)) →
      |activityPath E a i ω 0 - xₑ| ≤ e₀ →
      (∀ u ∈ Icc (0 : ℝ) D,
        |targetPath E a i ω u - visitsTarget cut height ((E.observed.member a).pause true) u| ≤ dT) →
      (∀ u ∈ Icc (0 : ℝ) D,
        |innovationPath E a i ω u - innovationPath E a i ω 0| ≤ b) →
      let comparison := xₑ * Real.exp (-(E.observed.member a).activity.ν * D) +
        ∑ k, if cut k < D then height k *
          (Real.exp (-(E.observed.member a).activity.ν *
              (D - min D (cut k + (E.observed.member a).pause true))) -
            Real.exp (-(E.observed.member a).activity.ν * (D - cut k))) else 0
      let error := e₀ * Real.exp (-(E.observed.member a).activity.ν * D) +
        dT * (1 - Real.exp (-(E.observed.member a).activity.ν * D)) + 4 * b
      |activityPath E a i ω D - comparison| ≤ error ∧
        (∀ threshold, threshold + error ≤ comparison → threshold ≤ activityPath E a i ω D) ∧
        (∀ threshold, comparison + error < threshold → activityPath E a i ω D < threshold)
  counts : ∀ (a : A) (H : ℝ≥0)
    (_hlo : ∀ i, (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (_hup : ∀ i, (E.normal.range a).upper (.inr (.inl i)) = none),
    ∀ᵐ ω ∂μ, ∀ (memory : Finset (Fin (N a))) (R : Fin (N a) → ℝ → ℝ)
      (xₑ e₀ dT b : Fin (N a) → ℝ) (D required : ℝ),
      0 ≤ D → D ≤ H →
      (∀ i, IntervalIntegrable (R i) volume 0 H) → (∀ i, 0 ≤ b i) →
      (∀ i, |activityPath E a i ω 0 - xₑ i| ≤ e₀ i) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) D, |targetPath E a i ω u - R i u| ≤ dT i) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) D,
        |innovationPath E a i ω u - innovationPath E a i ω 0| ≤ b i) →
      let y := fun i ↦ expConv (E.observed.member a).activity.ν (xₑ i) (R i) D
      let error := fun i ↦ trackingError (E.observed.member a).activity.ν (e₀ i) (dT i) (b i) D
      (∀ i, |activityPath E a i ω D - y i| ≤ error i) ∧
        (memory.filter fun i ↦ required + error i ≤ y i).card ≤
          usableCount memory (fun i ↦ activityPath E a i ω D) required ∧
        usableCount memory (fun i ↦ activityPath E a i ω D) required ≤
          (memory.filter fun i ↦ required - error i ≤ y i).card
  releases : ∀ (a : A) (H : ℝ≥0),
    ∀ᵐ ω ∂μ, ∀ who : ℕ → Fin (N a), E.observed.release a ω true = 0 →
      (∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H →
        (E.observed.member a).reads.awarenessBar ≤
          mindActivity (E.observed.path a
            (((k : ℝ) * (E.observed.member a).pause true).toNNReal) ω) (who k) ∧
        (E.observed.member a).reads.attentionBar ≤
          nativeScore E a ω (who k) (((k : ℝ) * (E.observed.member a).pause true).toNNReal)) →
      (∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H → ∀ j, j ≠ who k →
        nativeScore E a ω j (((k : ℝ) * (E.observed.member a).pause true).toNNReal) <
          nativeScore E a ω (who k) (((k : ℝ) * (E.observed.member a).pause true).toNNReal)) →
      ∀ k : ℕ, (k : ℝ) * (E.observed.member a).pause true ≤ H →
        ((nativeClock E a H ω true).search k).event =
          some ((k : ℝ) * (E.observed.member a).pause true, who k)
  tracking : ∀ (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (_hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (_hup : (E.normal.range a).upper (.inr (.inl i)) = none),
    ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
      ∀ (R : ℝ → ℝ) (y₀ e₀ dT b : ℝ),
        IntervalIntegrable R volume s H → 0 ≤ b →
        |activityPath E a i ω s - y₀| ≤ e₀ →
        (∀ u ∈ Icc s t, |targetPath E a i ω u - R u| ≤ dT) →
        (∀ u ∈ Icc s t, |innovationPath E a i ω u - innovationPath E a i ω s| ≤ b) →
        |activityPath E a i ω t -
          expConv (E.observed.member a).activity.ν y₀ (fun u ↦ R (s + u)) (t - s)| ≤
          e₀ * Real.exp (-(E.observed.member a).activity.ν * (t - s)) +
          dT * (1 - Real.exp (-(E.observed.member a).activity.ν * (t - s))) + 4 * b

/-- All fields are proved exports, not realization assumptions. -/
theorem native_round_certificate : NativeRoundCertificate E where
  full_pool := fun a t ω i b hb ↦ positive_target_iff_input _ _ _ i
    (E.observed.member a).activity.σ_pos (E.observed.member a).activity.g_pos
    (E.observed.member a).activity.g_lt_one
    (fun _ ↦ (E.observed.member a).transform.nonneg _) hb
  noise := by
    intro inst a H b G hb enclosure hm ε he hrow Q hQ
    exact native_noise_budget E a H b G hb enclosure hm (ε := ε) he hrow (Q := Q) hQ
  calculation := fun a b required xₑ count hb ha hx hn ↦
    round_calculation (b := b) (a := required) (xₑ := xₑ) (n := count)
      (E.observed.member a).activity.ν_pos
      (E.observed.pause_positive a true) hn hb ha hx
  visits := fun m a i H hlo hup ↦ native_visits_error (K := Fin m) E a i H hlo hup
  counts := native_usable_count_brackets E
  releases := native_selected_releases E
  tracking := native_interval_tracking E

end
end MindFormal.A881NativeBudgets
