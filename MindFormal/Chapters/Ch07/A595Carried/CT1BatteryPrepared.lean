import MindFormal.Chapters.Ch07.A595Carried.CT1BatteryCalendar

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set MeasureTheory CoholdingExample
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem uniform_probe_small (R : CommonReference) :
    ∃ q : ℝ,0 < q ∧ q ≤ 1/2 ∧ ∀ k,
      probeDefect (banks (batteryStage k)) R.horizon q q ≤
        probeTolerance (banks (batteryStage k)) R.horizon R.clearance := by
  let W := fun k ↦ banks (batteryStage k)
  let C := fun k ↦ (R.horizon : ℝ)*((6 : ℝ)^2/(17/1000))*
    (1+(R.horizon : ℝ)*probeWriteBound (W k) R.horizon)
  let d := fun k ↦ probeTolerance (W k) R.horizon R.clearance
  have hC (k : Fin 20) : 0 ≤ C k := by
    dsimp only [C,probeWriteBound,probeBankBound]
    positivity
  have hd (k : Fin 20) : 0 < d k :=
    div_pos R.clearance_pos (mul_pos (by norm_num) (Real.exp_pos _))
  let q := (Finset.univ : Finset (Fin 20)).inf' Finset.univ_nonempty
    (fun k ↦ min (1/2 : ℝ) (d k/(C k+1)))
  have hq : 0 < q := (Finset.lt_inf'_iff _).mpr (fun k _ ↦
    lt_min (by norm_num) (div_pos (hd k) (by linarith [hC k])))
  have hle (k : Fin 20) : q ≤ min (1/2 : ℝ) (d k/(C k+1)) :=
    Finset.inf'_le _ (Finset.mem_univ k)
  refine ⟨q,hq,(hle 0).trans (min_le_left _ _),?_⟩
  intro k
  have hqC := (le_div_iff₀ (by linarith [hC k] : 0 < C k+1)).mp
    ((hle k).trans (min_le_right _ _))
  have heq : probeDefect (W k) R.horizon q q=q*C k := by
    dsimp only [probeDefect,C]
    ring
  rw [heq]
  linarith

/-- A finite, from-zero battery. One positive gain and one common read
deadline work for every stage and view. All preparation durations include
their blank/down-ramp and the same physical triangular feature pulse. -/
structure PreparedBattery where
  reference : CommonReference
  calendar : Calendar
  parameters : Parameters
  activity_rate : parameters.ν=1
  trace_rate : parameters.rate=1
  gain_small : (parameters.m : ℝ) ≤ 1
  rowError : ℝ
  rowError_pos : 0 < rowError
  rowError_small : rowError ≤ 1
  calendar_error : ∀ s i j,|idealBank (calendar.words s) i j-banks s i j| < rowError/2
  preparationTime : Fin 20 → ℝ≥0
  preparation_pos : ∀ k,0 < preparationTime k
  preparation_duration : ∀ k,(preparationTime k : ℝ)=
    totalDose (calendar.words (batteryStage k))/(parameters.m : ℝ)+2
  preparation : ∀ k,ControlledBank parameters (preparationTime k) (start 6)
    (finishedActivity parameters.m (calendar.words (batteryStage k)) (views (batteryView k)))
    (featurePulse (totalDose (calendar.words (batteryStage k))/(parameters.m : ℝ))
      (views (batteryView k)))
  preparation_activity : ∀ k i,mindActivity ((preparation k).state (preparationTime k)) i=
    views (batteryView k) i
  preparation_bound : ∀ k t,t ∈ Icc (0 : ℝ) (preparationTime k) →
    ‖fullBank ((preparation k).state t)‖ ≤
      pulseBankBound 6 (totalDose (calendar.words (batteryStage k))+2)
  preparation_error : ∀ k i j,
    |mindRelation ((preparation k).state (preparationTime k)) i j-banks (batteryStage k) i j| ≤ rowError
  probe_error : ∀ k,probeDefect (banks (batteryStage k)) reference.horizon rowError (parameters.m : ℝ) ≤
    probeTolerance (banks (batteryStage k)) reference.horizon reference.clearance

set_option maxHeartbeats 1000000 in
-- The finite dependent preparation family shares one gain before all probability choices.
theorem prepared_battery : Nonempty PreparedBattery := by
  obtain ⟨R⟩ := common_reference
  obtain ⟨q,hq,hq₁,hsmall⟩ := uniform_probe_small R
  obtain ⟨C,hC⟩ := finite_calendar (half_pos hq)
  let bs := fun k ↦ C.words (batteryStage k)
  let z := fun k ↦ views (batteryView k)
  obtain ⟨P,hν,hr,hm,hprep⟩ := common_prepared_pulses bs z
    (fun k i ↦ views_unit (batteryView k) i) (half_pos hq) hq
  choose H hH hduration B hend hbound herr using hprep
  refine ⟨⟨R,C,P,hν,hr,by linarith,q,hq,by linarith,hC,
    H,hH,hduration,B,hend,hbound,?_,?_⟩⟩
  · intro k i j
    exact ((abs_sub_le (mindRelation ((B k).state (H k)) i j)
      (idealBank (bs k) i j) (banks (batteryStage k) i j)).trans_lt
        (add_lt_add (herr k i j) (hC (batteryStage k) i j))).le.trans_eq (by ring)
  · intro k
    have hw : 0 ≤ probeWriteBound (banks (batteryStage k)) R.horizon := by
      unfold probeWriteBound probeBankBound
      positivity
    have hg : (P.m : ℝ)*R.horizon*probeWriteBound (banks (batteryStage k)) R.horizon ≤
        q*R.horizon*probeWriteBound (banks (batteryStage k)) R.horizon :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm.le R.horizon.coe_nonneg) hw
    apply (show probeDefect (banks (batteryStage k)) R.horizon q (P.m : ℝ) ≤
        probeDefect (banks (batteryStage k)) R.horizon q q from
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) (by norm_num)) R.horizon.coe_nonneg).trans
    exact hsmall k

end
end MindFormal.A595Carried.CT1.Embedded
