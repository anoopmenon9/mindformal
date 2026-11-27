import MindFormal.Run.A784CutWellPosed.Window
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The constructed native group continuation as a complete native experiment
(`complete`), with only the activity floor (`complete_floorOnly`). -/

namespace MindFormal.A784CutWellPosed.Builder
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A617Judgment
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {r : PrimitiveGroup.NativeContinuation G hB}
  (L : r.Regulator) [ℱ.IsRightContinuous] (U : ℕ → ℕ)
  (hu : ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0), ∀ ω a, ‖r.rawInput t ω a‖ ≤ (U k : ℝ≥0))

include hu in
theorem window_equation (k : ℕ) : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ k →
    L.observed.path a (min t (time L k ω)) ω = L.observed.path a 0 ω +
      driftPath (drift L U a k) k t ω + L.observed.push a (min t (time L k ω)) ω +
      fun i ↦ rowCont hB k (rows L U a k i) t ω := by
  have he (a : A) (p : ℕ) := band_equation L p (U k) a k (fun t ht ω ↦ hu k t ht ω a)
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ he a p, time_eq_zero L k,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_rows L U a k i,
    primitive_floor_support L] with ω hω hz hr hs a t ht
  by_cases hk : startLevel (G.start a) ω ≤ k
  · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
    have hd : driftPath (drift L U a k) k t ω =
        driftPath (bandDrift L (startLevel (G.start a) ω) (U k) a k) k t ω := by
      unfold driftPath
      exact congrArg (fun f : ℝ≥0 → MindState (Fin (N a)) (n a) (V a) (Λ a) ↦
        ∫ s in Ioc 0 (min t (k : ℝ≥0)), f s ∂timeMeasure)
        (funext fun s ↦ drift_on_band L U hk hb s)
    have hrw : (fun i ↦ rowCont hB k (rows L U a k i) t ω) =
        fun i ↦ rowCont hB k (bandRows L (startLevel (G.start a) ω) (U k) a k i) t ω :=
      funext fun i ↦ rowCont_on_band L U hk hb (hr a i t)
    rw [hd, hrw]
    exact hω a _ hb t ht
  · have h0 := hz a (not_le.mp hk)
    have hd : driftPath (drift L U a k) k t ω = 0 := by
      unfold driftPath
      simp only [drift_off_band L U (not_le.mp hk), integral_zero]
    have hrw : (fun i ↦ rowCont hB k (rows L U a k i) t ω) = 0 :=
      funext fun i ↦ rowCont_off_band L U (not_le.mp hk) (hr a i t)
    have hp0 : L.observed.push a 0 ω = 0 := (hs a 0).zero
    rw [h0, show min t (0 : ℝ≥0) = 0 from min_eq_right zero_le, hd, hrw, hp0]
    simp

theorem drift_predictable (a : A) (k : ℕ) :
    StronglyMeasurable[ℱ.predictable] (drift L U a k) := by
  have hp : ∀ p ∈ Finset.range (k + 1), StronglyMeasurable[ℱ.predictable]
      ({z : ℝ≥0 × Ω | startLevel (G.start a) z.2 = p}.indicator (bandDrift L p (U k) a k)) :=
    fun p _ ↦ (CutoffEquation.drift_predictable (solution L p (U k) a k) (stopping L k)).indicator
      (measurableSet_initial_event (band G a p) (band_measurable a p))
  exact Finset.stronglyMeasurable_fun_sum _ hp

theorem drift_square (a : A) (k : ℕ) :
    MemLp (drift L U a k) 2 (predMeasure ℱ μ k) := by
  refine memLp_finsetSum _ fun p _ ↦ ?_
  exact (CutoffEquation.drift_square (solution L p (U k) a k) (stopping L k)).indicator
    (measurableSet_initial_event (band G a p) (band_measurable a p))

/-- Window `k` of the constructed continuation: the original stopped native equation. -/
def window (k : ℕ) : L.observed.EquationWindow hB k where
  time := time L k
  stopping := stopping L k
  time_le _ := stopTime_le _ _
  drift a := drift L U a k
  drift_predictable a := drift_predictable L U a k
  drift_square a := drift_square L U a k
  rows a := rows L U a k
  drift_native := drift_native L U hu k
  rows_native := rows_native L U hu k
  equation := window_equation L U hu k

/-- The windows cover all time on every path. -/
def equations : L.observed.NativeEquations hB where
  window := window L U hu
  coverage := .of_forall fun ω T ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge T
    have he : ∀ᶠ k : ℕ in atTop, ∀ a, T < exitTime (L.observed.path a) k ω := by
      exact Filter.eventually_all.mpr fun a ↦ eventually_lt_exitTime (L.observed.continuous a ω) T
    obtain ⟨k, hk, hx⟩ := ((eventually_ge_atTop m).and he).exists
    refine ⟨k, ?_⟩
    apply WithTop.coe_le_coe.mp
    change (T : WithTop ℝ≥0) ≤ (time L k ω : WithTop ℝ≥0)
    rw [time, coe_stopTime]
    exact le_min (WithTop.coe_le_coe.mpr (hm.trans (by exact_mod_cast hk)))
      (le_iInf fun a ↦ (hx a).le)

/-- **The constructed continuation is a complete native experiment.** -/
def complete : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB where
  observed := L.observed
  admitted := G.admission
  equations := equations L U hu
  normal := primitive_normal L
  receipts := L.causalReceipts

/-- Its only boundary is the activity floor at zero. -/
theorem complete_floorOnly : A674GeneralNoise.FloorOnly (complete L U hu) where
  activity _ _ := rfl
  upper _ _ := rfl
  links _ _ _ := rfl
  values _ _ _ _ := rfl

end
end MindFormal.A784CutWellPosed.Builder
