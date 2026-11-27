import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Equations.CompanionFoundations.Coefficients
import MindFormal.Tools.CompanionFoundations.DriftCovariance
import MindFormal.Tools.GroupsWorld.TimeVariation
import MindFormal.Run.CountableScopeRepair.CompleteVariation
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GivenCompleteHistory
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

/-- The unreflected coordinates are exactly II, III and D4, with no caps or
absorbing endpoints for either learning channel. -/
def Unreflected {C T Λ : Type*} {n : ℕ} (c : CoordinateIndex C n T Λ) : Prop :=
  ∀ i, c ≠ .inr (.inl i)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
theorem unreflected_push (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ a t c, Unreflected c → E.observed.push a t ω c = 0 := by
  filter_upwards [A674GeneralNoise.floor_only_push E floor] with ω hp a t c hc
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,v⟩ | ⟨i,l⟩))
  · exact (hp a t).1 i j
  · exact False.elim (hc i rfl)
  · exact (hp a t).2.1 i b v
  · exact (hp a t).2.2.1 i l

/-- Actual II/III/D4 integral identities, simultaneously on all original
covering windows. The drift is the assembled writer evaluated on the actual
state, strict-past world input and native focus pulse. -/
theorem native_increment (floor : A674GeneralNoise.FloorOnly E) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a (t : ℝ≥0), t ≤ (E.equations.window k).time ω →
      ∀ c, Unreflected c →
      E.observed.path a t ω c - E.observed.path a 0 ω c =
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c) + innovation E k a c ω t := by
  filter_upwards [coordinate_dynamics E, unreflected_push E floor] with ω he hp k a t ht c hc
  have h := (he k a t ht c).2 t le_rfl
  rw [hp a t c hc, add_zero] at h
  linarith

/-- The actual two-history write difference, including unequal initial
writes and both innovations. No error-only substitution or independent noise
assumption is made; product changes in presence and gain stay in the integral. -/
theorem native_write_difference (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k l : ℕ, ∀ a (t : ℝ≥0),
      t ≤ (E.equations.window k).time ω → t ≤ (F.equations.window l).time ω →
      ∀ c, Unreflected c →
      E.observed.path a t ω c - F.observed.path a t ω c =
        (E.observed.path a 0 ω c - F.observed.path a 0 ω c) +
        (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal c - writer F a ω s.toNNReal c) +
        (innovation E k a c ω t - innovation F l a c ω t) := by
  filter_upwards [native_increment E floorE, native_increment F floorF,
    coordinate_dynamics E, coordinate_dynamics F] with ω he hf hie hif k l a t htE htF c hc
  have h1 := he k a t htE c hc
  have h2 := hf l a t htF c hc
  rw [intervalIntegral.integral_sub (hie k a t htE c).1 (hif l a t htF c).1]
  linarith

/-- D4 is continuous finite variation on every actual finite horizon,
even though its forcing activities and the resulting traces are random. -/
theorem native_trace_finiteVariation :
    ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (T : ℝ≥0),
      BoundedVariationOn (fun t ↦ mindTrace (E.observed.path a t ω) i l) (Icc 0 T) := by
  filter_upwards [window_dynamics E, coordinate_dynamics E, E.equations.coverage,
    E.normal.trace_zero, GivenHistoryDynamics.trace_innovation_zero E]
    with ω hw he hcover hp hnoise a i l T
  obtain ⟨k, hk⟩ := hcover T
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inr (.inr (i,l)))
  let f : ℝ≥0 → ℝ := fun t ↦ writer E a ω t c
  have hint : IntegrableOn f (Ioc 0 T) timeMeasure :=
    (ContinuousLinearMap.proj c : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ).integrable_comp
      (hw k a T hk).1
  have hvar := timePrimitive_boundedVariation T f hint
  have hconst : BoundedVariationOn (fun _ : ℝ≥0 ↦ E.observed.path a 0 ω c) (Icc 0 T) :=
    (monotone_const.monotoneOn (Icc 0 T)).boundedVariationOn (fun _ _ ↦ le_rfl)
  have hv := boundedVariationOn_add_real hconst hvar
  have heq : EqOn (fun t ↦ mindTrace (E.observed.path a t ω) i l)
      (fun t ↦ E.observed.path a 0 ω c + timePrimitive T f t) (Icc 0 T) := by
    intro t ht
    have hh := (he k a T hk c).2 t ht.2
    rw [hp a t i l, hnoise k a i l t, add_zero, add_zero] at hh
    change E.observed.path a t ω c = E.observed.path a 0 ω c + timePrimitive T f t
    rw [timePrimitive_eq_interval T f ht.2]
    exact hh
  unfold BoundedVariationOn at hv ⊢
  rw [eVariationOn.congr heq]
  exact hv

theorem native_trace_zero_quadraticVariation :
    ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (T : ℝ≥0),
      Tendsto (fun n ↦ BrownianFiltration.quadraticSum
        (fun t ω ↦ mindTrace (E.observed.path a t ω) i l) T n ω) atTop (𝓝 0) := by
  filter_upwards [native_trace_finiteVariation E] with ω hv a i l T
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inr (.inr (i,l)))
  have hc : Continuous (fun t : ℝ≥0 ↦ E.observed.path a t ω c) :=
    (continuous_apply c).comp (E.observed.continuous a ω)
  simpa only [BrownianFiltration.quadraticSum, mindTrace] using
    tendsto_qv_zero_of_continuous_bv T (fun t ↦ E.observed.path a t ω c)
      hc.continuousOn (hv a i l T)

/-- The actual drift accumulated up to a native equation window's stopping
time. Every coordinate and all state-dependent coefficients remain live. -/
def stoppedDrift (k : ℕ) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 (min t ((E.equations.window k).time ω)), writer E a ω s c ∂timeMeasure

def stoppedIncrement (k : ℕ) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.path a (min t ((E.equations.window k).time ω)) ω c - E.observed.path a 0 ω c

theorem native_stopped_increment (floor : A674GeneralNoise.FloorOnly E) (k : ℕ)
    (a : A) (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : Unreflected c) {t : ℝ≥0} (ht : t ≤ k) :
    stoppedIncrement E k a c t =ᵐ[μ]
      stoppedDrift E k a c t + fun ω ↦ rowCont hB k ((E.equations.window k).rows a c) t ω := by
  filter_upwards [CountableScopeRepair.CompleteProjection.window_innovation E k,
    unreflected_push E floor] with ω hw hp
  have hh := hw a t ht c
  unfold CountableScopeRepair.CompleteProjection.coordinateInnovation at hh
  rw [hp a _ c hc] at hh
  change _ - stoppedDrift E k a c t ω - 0 = _ at hh
  change E.observed.path a (min t ((E.equations.window k).time ω)) ω c -
    E.observed.path a 0 ω c = stoppedDrift E k a c t ω +
      rowCont hB k ((E.equations.window k).rows a c) t ω
  linarith only [hh]

/-- Covariance of actual stopped structural/value increments, including both
mixed covariances and the full original-source loading cross product. -/
theorem native_covariance (floor : A674GeneralNoise.FloorOnly E) (k : ℕ)
    (a : A) (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hc : Unreflected c) (hd : Unreflected d) {t : ℝ≥0} (ht : t ≤ k)
    (hIc : MemLp (stoppedDrift E k a c t) 2 μ)
    (hId : MemLp (stoppedDrift E k a d t) 2 μ) :
    cov[stoppedIncrement E k a c t, stoppedIncrement E k a d t; μ] =
      cov[stoppedDrift E k a c t, stoppedDrift E k a d t; μ] +
        (∫ ω, rowCovPath ((E.equations.window k).rows a c)
          ((E.equations.window k).rows a d) t ω ∂μ) +
        cov[stoppedDrift E k a c t,
          (fun ω ↦ rowCont hB k ((E.equations.window k).rows a d) t ω); μ] +
        cov[(fun ω ↦ rowCont hB k ((E.equations.window k).rows a c) t ω),
          stoppedDrift E k a d t; μ] := by
  rw [covariance_congr_ae (native_stopped_increment E floor k a c hc ht)
    (native_stopped_increment E floor k a d hd ht)]
  let e : Bool → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)
    | false => c
    | true => d
  exact covariance_with_original_rows hB k t (fun b ↦ stoppedDrift E k a (e b) t)
    (fun b ↦ (E.equations.window k).rows a (e b))
    (fun b ↦ by
      cases b with
      | false => exact hIc
      | true => exact hId) false true

end
end MindFormal.CompanionFoundations
