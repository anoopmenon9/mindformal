import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Run.CountableScopeRepair.WindowEstimates
import MindFormal.Tools.A699Shared.FreshWindow
set_option linter.style.header false

/-! The closed original-row conditional excursion estimate passes through
the complete native equation windows. The price retains the mass of every
stopping-history subevent. No finite global input bound or fresh solver is
introduced, and the future row cap is paid on its actual event. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open CountableScopeRepair CountableScopeRepair.OriginalWindows
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

private theorem exhausting_duration {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ}
    {loading : ℝ≥0 × Ω → J → ℝ}
    (w : ℕ → Window hB H X loading)
    (hcover : ∀ᵐ ω ∂μ, ∃ k, (w k).time ω = H)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) (h : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet[hτ.measurableSpace] S)
    {b G : ℝ} (hb : 0 < b) (hV : 0 < G ^ 2 * h) :
    μ.real {ω | ω ∈ S ∧
      (∃ t ≤ H, b ≤ |stoppedProcess (stoppedProcess X σ)
        (fun ω ↦ τ ω + h) t ω - stoppedProcess (stoppedProcess X σ) τ t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 H),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (loading (s, ω) j) ^ 2 ≤ G ^ 2} ≤
      2 * Real.exp (-b ^ 2 / (2 * (G ^ 2 * h))) * μ.real S := by
  let v := Window.cumulative w
  let f k := (v k).row
  let g k j := restrictPred (stopSet σ) (measurableSet_stopSet hσ) (f k j)
  let bad k : Set Ω := {ω | ω ∈ S ∧
    (∃ t ≤ H, b ≤ |stoppedProcess (itoVecCont B H (g k))
      (fun ω ↦ τ ω + h) t ω - stoppedProcess (itoVecCont B H (g k)) τ t ω|) ∧
    sqIntegral H (fun z j ↦ eventWindowLoading hτ
      (isStoppingTime_add_const hτ h) hS (g k) j z) ω ≤ ENNReal.ofReal (G ^ 2 * h)}
  apply price_of_eventual _ bad
    (fun k ↦ A699Shared.fresh_duration_exp_bound hB (g k) hτ h hS hb hV)
  filter_upwards [Window.cumulative_exhausts w hcover,
    ae_all_iff.mpr fun k ↦ (v k).full_identity,
    ae_all_iff.mpr fun k ↦ (v k).row_native,
    ae_all_iff.mpr fun k ↦ rowCont_finite hB H (f k),
    ae_all_iff.mpr fun k ↦ itoVecCont_stopSet hB H (f k) hσ,
    ae_all_iff.mpr fun k ↦ ae_sqIntegral_cut_eventDuration_le (f k) hτ hσ h hS G]
    with ω ⟨K, hK⟩ hi hn hf hs hQ hbad
  refine ⟨K, fun k hk ↦ ?_⟩
  have hfull := hK k hk
  have hp := (hi k hfull).1
  have he : ∀ t ≤ H, itoVecCont B H (g k) t ω =
      stoppedProcess X σ t ω := by
    intro t ht
    rw [hs k t]
    change itoVecCont B H (f k) (stopTime (σ ω) t) ω = X (stopTime (σ ω) t) ω
    rw [← hf k _, hp _ ((stopTime_le _ _).trans ht)]
  refine ⟨hbad.1, ?_, hQ k ?_⟩
  · obtain ⟨t, ht, hbt⟩ := hbad.2.1
    refine ⟨t, ht, ?_⟩
    change b ≤ |itoVecCont B H (g k) (stopTime (τ ω + h) t) ω -
      itoVecCont B H (g k) (stopTime (τ ω) t) ω|
    rw [he _ ((stopTime_le _ _).trans ht), he _ ((stopTime_le _ _).trans ht)]
    exact hbt
  · filter_upwards [hn k, hbad.2.2, ae_restrict_mem measurableSet_Ioc]
      with s hn hc ht htime
    have heq (j : J) : f k j (s, ω) = loading (s, ω) j := by
      rw [hn j, hfull, ite_eq_left ht.2]
    simpa only [heq] using hc htime

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- The actual complete native projection, including its full drift and
normal-push subtraction, has the conditional fresh-window row price.
The original source family and the live continuation are retained. -/
theorem native_projection_duration
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (q : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (H : ℝ≥0) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (h : ℝ≥0)
    {S : Set Ω} (hS : MeasurableSet[hτ.measurableSpace] S)
    {b G : ℝ} (hb : 0 < b) (hV : 0 < G ^ 2 * h) :
    μ.real {ω | ω ∈ S ∧
      (∃ t ≤ H, b ≤ |stoppedProcess
        (stoppedProcess (CompleteProjection.innovation E a q) σ)
        (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (stoppedProcess (CompleteProjection.innovation E a q) σ) τ t ω|) ∧
      ∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 H),
        τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω + h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
          ∑ j, (CompleteProjection.loading E a q (s, ω) j) ^ 2 ≤ G ^ 2} ≤
      2 * Real.exp (-b ^ 2 / (2 * (G ^ 2 * h))) * μ.real S :=
  exhausting_duration (fun k ↦ CompleteProjection.window E a q H k)
    (CompleteProjection.window_covers E a q H) hτ hσ h hS hb hV

end
end MindFormal.A897NativeProbability
