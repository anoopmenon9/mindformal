import MindFormal.Run.A699Shared.CalibratedLoading
import MindFormal.Tools.A699Shared.CalibratedWindow
import MindFormal.Tools.A699Shared.CappedActivity
import MindFormal.Tools.A699Shared.StoppedTimeIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory ItoFiltration
open scoped NNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

set_option maxHeartbeats 1000000 in
-- A single native covering-window identity supplies every stopped-window field, including its row.
/-- Constructs the calibrated stopped window from a complete native
experiment with the printed one-source amplitude and zero-only activity
reflection. The target is the complete native normalized pool. No
transformed identity, success event, capped physical process, bounded
writer, usual filtration or Brownian path regularity is supplied. The
observation is stopped at its actual first awareness/deadline; an already
aware entering value is represented at α, preserving the same hit event.
All other native coordinates and continuing writers remain in E. -/
theorem native_calibrated_window (a : A) (i : Fin (N a)) {χ α : ℝ} (j₀ : J)
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∃ D : CalibratedWindow hB H (E.observed.member a).activity.ν χ α,
      D.X = cappedActivity (fun t ω ↦ activity E.observed a t ω i) α H ∧
      D.U = fun t ω ↦ nativeBoundedTarget E a t ω i := by
  let ν := (E.observed.member a).activity.ν
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let Z := fun t ω ↦ activity E.observed a t ω i
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω := activity_continuous E.observed a ω i
  have hZa : StronglyAdapted ℱ Z := activity_adapted E.observed a i
  let τ := cappedLevelHit Z α H
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_cappedLevelHit hZa hZc α H
  have hτH (ω : Ω) : τ ω ≤ H := cappedLevelHit_le Z α H ω
  let X := cappedActivity Z α H
  let U := fun t ω ↦ nativeBoundedTarget E a t ω i
  let K := fun t ω ↦ E.normal.lower a (min t (τ ω)) ω c
  let G := nativeCalibratedBound ν χ α
  have hb := native_calibrated_loading_bound E a i j₀ hα hχ hc
  let r₀ := boundedNativeRow E a c G H
  let r := restrictRow H (stopSet (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (measurableSet_stopSet hτ) r₀
  let A := fun t ω ↦ X t ω - X 0 ω - rowCont hB H r t ω
  have hXa : StronglyAdapted ℱ X := cappedActivity_adapted hZa hZc
  have hXm (t : ℝ≥0) : Measurable (X t) := ((hXa t).mono (ℱ.le t)).measurable
  have hAm (t : ℝ≥0) : Measurable (A t) :=
    ((hXm t).sub (hXm 0)).sub (((rowCont_adapted hB H r t).mono (ℱ.le t)).measurable)
  have hKc (ω : Ω) : Continuous fun t ↦ K t ω :=
    ((continuous_apply c).comp (E.normal.lower_continuous a ω)).comp
      (continuous_id.min continuous_const)
  have hdrift : ∀ᵐ ω ∂μ, IntegrableOn
      (fun t ↦ if t ≤ τ ω then ν * (U t ω - X t ω) else 0) (Ioc 0 H) timeMeasure ∧
      ∀ t, timePrimitive H (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0) t =
        ∫ s in (0 : ℝ)..((min t (τ ω) : ℝ≥0) : ℝ), writer E a ω s.toNNReal c := by
    filter_upwards [native_coordinate_time_integrable E a c H,
      nativeBoundedTarget_original E a] with ω hi hu
    have he : (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0)
        =ᵐ[timeMeasure.restrict (Ioc 0 H)] (Iic (τ ω)).indicator (fun s ↦ writer E a ω s c) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hst : s ≤ τ ω
      · rw [ite_eq_left hst, indicator_of_mem (show s ∈ Iic (τ ω) from hst)]
        change ν * (nativeBoundedTarget E a s ω i - cappedActivity Z α H s ω) = _
        rw [hu s i, cappedActivity_before (hZc ω) hs.1 hst]
        rfl
      · rw [ite_eq_right hst, indicator_of_notMem (show s ∉ Iic (τ ω) from hst)]
    refine ⟨(hi.indicator measurableSet_Iic).congr he.symm, ?_⟩
    intro t
    have ht : Ioc 0 (min t H) ⊆ Ioc 0 H := Ioc_subset_Ioc le_rfl (min_le_right _ _)
    have he' := ae_restrict_of_ae_restrict_of_subset ht he
    calc
      timePrimitive H (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0) t =
          timePrimitive H (fun s ↦ if s ≤ τ ω then writer E a ω s c else 0) t :=
        integral_congr_ae he'
      _ = ∫ s in Ioc 0 (min t (τ ω)), writer E a ω s c ∂timeMeasure :=
        timePrimitive_stopped H (τ ω) (hτH ω) _ t
      _ = _ := setIntegral_Ioc_timeMeasure _ _
  have hfinite : ∀ᵐ ω ∂μ, ∀ t, A t ω =
      timePrimitive H (fun s ↦ if s ≤ τ ω then ν * (U s ω - X s ω) else 0) t + K t ω := by
    filter_upwards [native_bounded_dynamics E a c G H hb, hdrift,
      rowCont_stopSet hB H r₀ hτ, E.normal.net, E.normal.upper_absent]
        with ω hd hi hr hn hu t
    have hpush (s : ℝ≥0) : E.observed.push a s ω c = E.normal.lower a s ω c := by
      have hh := congrFun (hn a s) c
      simpa only [Pi.sub_apply, hu a c hup s, sub_zero] using hh
    have hh := hd.2 (min t (τ ω)) ((min_le_right _ _).trans (hτH ω))
    rw [hpush] at hh
    have hr' := hr t
    change rowCont hB H r t ω = rowCont hB H r₀ (min t (τ ω)) ω at hr'
    have hx := cappedActivity_increment (α := α) (H := H) (hZc ω) t
    change X t ω - X 0 ω = E.observed.path a (min t (τ ω)) ω c -
      E.observed.path a 0 ω c at hx
    change X t ω - X 0 ω - rowCont hB H r t ω = _
    rw [hi.2 t, hr']
    change _ = _ + E.normal.lower a (min t (τ ω)) ω c
    linarith
  have hfloor : ∀ᵐ ω ∂μ, MonotoneOn (fun t ↦ K t ω) (Icc 0 H) ∧
      ∀ b d : ℝ≥0, b ≤ d → d ≤ H → (∀ t ∈ Icc b d, 0 < X t ω) → K b ω = K d ω := by
    filter_upwards [E.normal.lower_monotone, E.normal.lower_support] with ω hm hs
    have hf := floor_push_stopped (hτH ω) (fun t ↦ Z t ω)
      (fun t ↦ E.normal.lower a t ω c) ((hm a c).monotoneOn (Icc 0 H))
      (fun b d hbd _ hp ↦ hs a c 0 hlo b d hbd hp)
    refine ⟨hf.1, ?_⟩
    intro b d hbd hd hp
    apply hf.2 b d hbd hd
    intro t ht
    exact (hp t ht).trans_le (min_le_left _ _)
  have hcoeff (j : J) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      r j (t, ω) = if t ≤ τ ω then if j = j₀ then
        calibratedAmplitude ν χ α (U t ω) (X t ω) else 0 else 0 := by
    filter_upwards [restricted_original_coeff r₀ hτ j,
      boundedNativeRow_original E a c G H hb j, hc, nativeBoundedTarget_original E a]
        with ω hr ho hc hu
    filter_upwards [hr, ho, ae_restrict_mem measurableSet_Ioc] with t hr ho ht
    rw [hr, ho, hc t j]
    by_cases hst : t ≤ τ ω
    · simp only [ite_eq_left hst]
      change _ = if j = j₀ then calibratedAmplitude ν χ α
        (nativeBoundedTarget E a t ω i) (cappedActivity Z α H t ω) else 0
      rw [hu t i, cappedActivity_before (hZc ω) ht.1 hst]
    · rw [ite_eq_right hst, ite_eq_right hst]
  refine ⟨{
    X := X, U := U, K := K, A := A, c := X 0, j₀ := j₀, r := r, τ := τ
    stop_eq := fun ω ↦ (cappedActivity_stop hZc ω).symm
    stopping := hτ
    continuous := cappedActivity_continuous hZc
    adapted := hXa
    c_measurable := hXm 0
    A_measurable := hAm
    equation := .of_forall (fun ω t ↦ by dsimp only [A]; ring)
    drift_integrable := hdrift.mono (fun _ h ↦ h.1)
    finite_part := hfinite.mono (fun _ h t _ ↦ h t)
    K_continuous := .of_forall hKc
    K_monotone := hfloor.mono (fun _ h ↦ h.1)
    K_floor := hfloor.mono (fun _ h ↦ h.2)
    range := E.observed.physical.mono (fun ω hp t _ ↦
      cappedActivity_range hα (fun s ↦ (hp a s).1 i) t)
    target_nonnegative := .of_forall (fun ω t _ ↦ (nativeBoundedTarget_bounds E a t ω i).1)
    coefficients := hcoeff
  }, rfl, rfl⟩

end
end MindFormal.A699Shared
