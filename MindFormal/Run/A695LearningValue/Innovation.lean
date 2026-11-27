import MindFormal.Run.A630NativeMargins.ActivityInnovation
import MindFormal.Run.A672Repairs.OriginalL2

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows A630NativeMargins
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 × Ω → J → ℝ}

/-- Off the physical probability-one event only, replace an auxiliary
loading by zero. The original rows, stopped paths and coverage do not change. -/
def boundedLoading (G : ℝ) (σ : ℝ≥0 × Ω → J → ℝ) (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  if ∑ k, σ z k ^ 2 ≤ G ^ 2 then σ z j else 0

omit mΩ in
theorem boundedLoading_bound (G : ℝ) (σ : ℝ≥0 × Ω → J → ℝ) (z : ℝ≥0 × Ω) :
    ∑ j, boundedLoading G σ z j ^ 2 ≤ G ^ 2 := by
  by_cases h : ∑ k, σ z k ^ 2 ≤ G ^ 2
  · simpa only [boundedLoading, ite_eq_left h] using h
  · simpa only [boundedLoading, ite_eq_right h, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] using sq_nonneg G

def boundedWindow (G : ℝ) (w : Window hB H X σ)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    Window hB H X (boundedLoading G σ) :=
  { w with
    row_native := by
      filter_upwards [w.row_native, bound] with ω hw hb
      filter_upwards [hw, ae_restrict_mem measurableSet_Ioc] with t ht hm j
      simpa only [boundedLoading, ite_eq_left (hb t hm)] using ht j }

theorem bounded_innovation_mean_ae (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G : ℝ}
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (X H) μ ∧ (∫ ω, X H ω ∂μ) = 0 := by
  exact (bounded_innovation_mean (fun k ↦ boundedWindow G (w k) bound)
    cover (fun ω t _ ↦ boundedLoading_bound G σ (t, ω))).imp_right And.left

theorem bounded_damped_innovation_mean_ae (w : ℕ → Window hB H X σ)
    (cover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H) {G ν : ℝ} (hν : 0 < ν)
    (bound : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∑ j, σ (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (dampedInnovation ν H X) μ ∧
      (∫ ω, dampedInnovation ν H X ω ∂μ) = 0 :=
  bounded_damped_innovation_mean (fun k ↦ boundedWindow G (w k) bound)
    cover hν (fun ω t _ ↦ boundedLoading_bound G σ (t, ω))

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- C1 itself bounds the actual original row. State/input/mode are the
supplied run's physical arguments, with all original shared sources retained. -/
theorem native_activity_loading_bound (a : A) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ᵐ ω ∂μ, ∀ t i,
      ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2 := by
  obtain ⟨K, hK⟩ := (E.admitted a).activity_amplitude_bounded
  refine ⟨|K|, abs_nonneg K, ?_⟩
  filter_upwards [E.observed.physical] with ω hp t i
  let z := (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
  have hz : z ∈ instanceArgumentDomain :=
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
  calc
    _ = ‖(E.admitted a).rows z (.inr (.inl i))‖ ^ 2 := by
      rw [hilbertRow_norm_sq, tsum_fintype]
      apply Finset.sum_congr rfl
      intro j _
      rw [(E.admitted a).coordinate]
      simp only [Real.norm_eq_abs, sq_abs]
      rfl
    _ ≤ |K| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hK z hz i).trans
      (le_abs_self K)) 2

theorem native_activity_innovation_centered (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Integrable (activityInnovation E a i H) μ ∧
      (∫ ω, activityInnovation E a i H ω ∂μ) = 0 := by
  obtain ⟨G, _, hb⟩ := native_activity_loading_bound E a
  exact bounded_innovation_mean_ae (activityWindow E a i H)
    (activityWindow_covers E a i H) (hb.mono fun _ h t _ ↦ h t i)

theorem native_activity_convolution_centered (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Integrable (dampedInnovation (E.observed.member a).activity.ν H
      (activityInnovation E a i)) μ ∧
      (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω ∂μ) = 0 := by
  obtain ⟨G, _, hb⟩ := native_activity_loading_bound E a
  exact bounded_damped_innovation_mean_ae (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos
    (hb.mono fun _ h t _ ↦ h t i)

/-- D4 has no original Brownian row. Its unstopped remainder is therefore
zero, as follows by original-row uniqueness and localization coverage. -/
theorem native_trace_innovation_centered (a : A) (i : Fin (N a)) (l : Λ a)
    (H : ℝ≥0) :
    Integrable (CompleteProjection.coordinateInnovation E a
      (.inr (.inr (.inr (i,l)))) H) μ ∧
      (∫ ω, CompleteProjection.coordinateInnovation E a
        (.inr (.inr (.inr (i,l)))) H ω ∂μ) = 0 := by
  let h : A672Repairs.OriginalL2 (ℱ := ℱ) (μ := μ) H
      (A672Repairs.coordinateLoading E a (.inr (.inr (.inr (i,l))))) :=
    ⟨0, by
      have hz := ae_time_of_pred (ℱ := ℱ) (H := H)
        (ae_all_iff.mpr fun _ : J ↦ Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ H))
      filter_upwards [hz] with ω hω
      filter_upwards [hω] with t ht j
      exact (ht j).trans ((E.admitted a).trace_noise_zero _ i l j).symm⟩
  exact (A672Repairs.coordinate_originalL2 E a H _ h).2.2

end
end MindFormal.A695LearningValue
