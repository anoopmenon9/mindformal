import MindFormal.Run.A617Judgment.Stationary
import MindFormal.Run.CountableScopeRepair.CompleteProjection
import MindFormal.Tools.GroupsWorld.StochasticMean
import Mathlib.MeasureTheory.Function.UniformIntegrable

set_option linter.style.header false

/-! First-moment passage for a fixed finite horizon of the actual complete
experiment. Cumulative original windows exhaust that horizon. Uniform
integrability is the explicit stochastic passage hold in J7's required
moments; it is not inferred from endpoint stationarity or ordinary L1
moments. No square moment of the unstopped process is assumed. -/
namespace MindFormal.A652JudgmentBalance
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open CountableScopeRepair CompleteProjection
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem native_innovation_eq (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) :
    NativeExpectationRepair.innovation E a t c ω = coordinateInnovation E a c t ω := by
  change _ - _ - (_ + _) = _ - _ - _ - _
  dsimp only [NativeExpectationRepair.drift, NativeExpectationRepair.member,
    NativeExpectationRepair.input, NativeExpectationRepair.mode, NativeExpectationRepair.state,
    writer]
  ring

omit [Fintype J] in
private theorem delta_innovation (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) :
    CompleteProjection.innovation E a (fun d ↦ if d = c then 1 else 0) t ω =
      coordinateInnovation E a c t ω := by
  classical
  unfold CompleteProjection.innovation
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left rfl
  · intro d _ hd
    exact ite_eq_right hd
  · intro hc
    exact (hc (Finset.mem_univ c)).elim

/-- Delta projection of one native coordinate, on the same original sources. -/
def coordinateWindow (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :=
  window E a (fun d ↦ if d = c then 1 else 0) t k

/-- Joining stopped rows adds only their predictable, as yet uncovered part. -/
def cumulativeWindow (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :=
  OriginalWindows.Window.cumulative (coordinateWindow E a t c) k

def stoppedInnovation (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) : Ω → ℝ :=
  rowCont hB t (cumulativeWindow E a t c k).row t

theorem stoppedInnovation_native (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    stoppedInnovation E a t c k =ᵐ[μ] fun ω ↦
      NativeExpectationRepair.innovation E a ((cumulativeWindow E a t c k).time ω) c ω := by
  classical
  filter_upwards [(cumulativeWindow E a t c k).path_native] with ω hω
  have h := hω t le_rfl
  change stoppedInnovation E a t c k ω = _ at h
  rw [min_eq_right ((cumulativeWindow E a t c k).time_le ω)] at h
  exact h.trans ((delta_innovation E a _ c ω).trans (native_innovation_eq E a _ c ω).symm)

theorem stoppedInnovation_integrable (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    Integrable (stoppedInnovation E a t c k) μ :=
  (rowCont_martingale hB t (cumulativeWindow E a t c k).row).integrable t

theorem stoppedInnovation_mean (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (k : ℕ) :
    (∫ ω, stoppedInnovation E a t c k ω ∂μ) = 0 :=
  rowCont_integral_zero hB t t (cumulativeWindow E a t c k).row

theorem stoppedInnovation_tendsto (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ stoppedInnovation E a t c k ω) atTop
      (𝓝 (NativeExpectationRepair.innovation E a t c ω)) := by
  have hc := OriginalWindows.Window.cumulative_exhausts (coordinateWindow E a t c)
    (window_covers E a (fun d ↦ if d = c then 1 else 0) t)
  filter_upwards [hc, ae_all_iff.mpr (stoppedInnovation_native E a t c)] with ω hc hn
  obtain ⟨K, hK⟩ := hc
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [hn k]
  have hh : (cumulativeWindow E a t c k).time ω = t := hK k hk
  rw [hh]

/-- The required first-moment passage, stated on the actual original stopped
increments. This is UI, not a supplied zero mean or centered writer. J7's
wording differs from PM1's explicit stopped-expectation sentence. -/
def FirstMomentPassage (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : Prop :=
  UnifIntegrable (stoppedInnovation E a t c) 1 μ

theorem innovation_expectation_limit (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hi : Integrable (NativeExpectationRepair.innovation E a t c) μ)
    (passage : FirstMomentPassage E a t c) :
    Tendsto (fun k ↦ ∫ ω, stoppedInnovation E a t c k ω ∂μ) atTop
      (𝓝 (∫ ω, NativeExpectationRepair.innovation E a t c ω ∂μ)) := by
  apply tendsto_integral_of_L1' _
    (.of_forall (stoppedInnovation_integrable E a t c))
  exact tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun k ↦ (stoppedInnovation_integrable E a t c k).aestronglyMeasurable)
    (memLp_one_iff_integrable.mpr hi) passage (stoppedInnovation_tendsto E a t c)

theorem innovation_mean_zero (a : A) (t : ℝ≥0)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (H : A617Judgment.StationaryMoments E a t c)
    (passage : FirstMomentPassage E a t c) :
    (∫ ω, NativeExpectationRepair.innovation E a t c ω ∂μ) = 0 := by
  have h := innovation_expectation_limit E a t c
    (A617Judgment.stationary_balance E a t c H).1 passage
  simp only [stoppedInnovation_mean] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end
end MindFormal.A652JudgmentBalance
