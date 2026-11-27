import MindFormal.Run.A876HistoryRepair.ClockEvents
import MindFormal.Run.CompanionNoisePilot.GrainHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clock_history_native (R : PhysicalGlobalData 2 2 Unit Unit) (H : ℝ≥0) (c : Bool) :
    ((R.toFinite H).coupledHistory c).val = nativeActionHistory (R.native H c) := by
  rw [(physical_coupled_solution (R.toFinite H)).2 c]
  apply Subtype.ext
  funext k
  have he := physicalGlobal_native_event R H c k
  change ((R.native H c).search k).event =
    (((R.toFinite H).observe (R.toFinite H).coupledPath c).search k).event at he
  simp only [nativeActionHistory,← he]

theorem clock_histories_equal (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (hp : R.pause = clockMind.pause) (H : ℝ≥0) :
    ((R.toFinite H).coupledHistory true).val = ((R.toFinite H).coupledHistory false).val := by
  rw [clock_history_native,clock_history_native]
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory,clock_native_events_equal R hr hp H k]

theorem clock_early_rival_pulse (R : PhysicalGlobalData 2 2 Unit Unit)
    (hp : R.pause = clockMind.pause) (b : Bool)
    (he : ((R.native 1 true).search 0).event = some (clockFirst b,0))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : R.pulse t 1 = 0 := by
  rw [physicalGlobal_native_focus_field R 1 t ht]
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨k,s,hk,_,_⟩
  have hc := native_event_index_cap (R.native 1 true) hk
  have h4 : R.pause true = 4 := by rw [hp]; rfl
  norm_num [h4] at hc
  subst k
  rw [he] at hk
  norm_num at hk

theorem clockDose_early_one (b : Bool) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ clockDose b t := by
  rw [clockDose_early b t ht]
  have hs : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  cases b <;> norm_num [clockEarly,clockEarlySlope] <;> nlinarith [ht.1,ht.2]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strict causal returns cancel the actual half-open pulse in time
measure. The equality of IV/V histories is derived above; no common record
or event time is a hypothesis of this actual-run conclusion. -/
theorem clock_effective_input (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → ∀ i : Fin 2,
      min ((clockRun G hG bit hm ω).input t i) 1 +
        (clockRun G hG bit hm ω).pulse t i = 1 := by
  filter_upwards [clock_run_fields G hG bit hm,clock_native_first_events G hG bit hm]
    with ω hω he
  let R := clockRun G hG bit hm ω
  let D := R.toFinite (1:ℝ≥0)
  have hh : (D.coupledHistory true).val = (D.coupledHistory false).val :=
    clock_histories_equal R rfl rfl 1
  filter_upwards [CompanionNoisePilot.strict_history_pulse_ae
    (D.coupledHistory false).val 4] with t ht htime i
  have hu : R.input t = clockWorldRead (bit ω) t
      (actionPast t (D.coupledHistory false).val) := by
    rw [physicalGlobal_input_eq R 1 t htime]
    change R.read (max t 0) (actionPast (max t 0) (D.coupledHistory false).val) = _
    rw [max_eq_left htime.1,hω.2]
  have hq : R.pulse t = historyPulse 4 (D.coupledHistory false).val t := by
    funext j
    rw [physicalGlobal_pulse_eq R 1 t htime j]
    change historyPulse 4 (D.coupledHistory true).val t j = _
    rw [hh]
  change min (R.input t i) 1 + R.pulse t i = 1
  rw [hu]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hb := historyPulse_binary 4 (D.coupledHistory false).val t (0:Fin 2)
    simp only [clockWorldRead,↓reduceIte,htime.2]
    rw [hq,ht]
    rcases hb with hb | hb
    · simp only [hb]; norm_num
    · have hb' : historyPulse 4 (D.coupledHistory false).val t (0:Fin 2) = 1 := hb
      simp only [hb']; norm_num
  · have hq1 := clock_early_rival_pulse R rfl (bit ω) (he true).1 t htime
    rw [hq1]
    simp only [clockWorldRead,show (1:Fin 2) ≠ 0 from by decide,↓reduceIte,add_zero]
    exact min_eq_right (clockDose_early_one (bit ω) t htime)

end
end MindFormal.A876HistoryRepair
