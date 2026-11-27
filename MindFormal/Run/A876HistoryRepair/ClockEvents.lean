import MindFormal.Run.A876HistoryRepair.ClockEarly

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def clockFirst (b : Bool) : ℝ := if b then 1/2 else 7/12

theorem clockFirst_bounds (b : Bool) : clockFirst b ∈ Icc (0:ℝ) 1 := by
  cases b <;> norm_num [clockFirst]

theorem clockEarly_first (b : Bool) : clockEarly b (clockFirst b) = 7/4 := by
  cases b <;> norm_num [clockEarly,clockFirst]

theorem clockEarly_before (b : Bool) (s : ℝ) (_hs : 0 ≤ s) (hlt : s < clockFirst b) :
    clockEarly b s < 7/4 := by
  cases b
  · simp only [clockFirst,Bool.false_eq_true,↓reduceIte] at hlt
    simp only [clockEarly,Bool.false_eq_true,↓reduceIte]
    linarith
  · simp only [clockFirst,↓reduceIte] at hlt
    have hp : 0 < (1/2-s)*(7/2-s) := mul_pos (by linarith) (by linarith)
    simp only [clockEarly,↓reduceIte]
    nlinarith

theorem clock_guard_iff (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (c : Bool) (t : ℝ) (i : Fin 2) :
    0 ≤ R.reads.guards c (R.realPath t) i ↔ 7/4 ≤ clockRead (R.state t) i := by
  have ha : 0 ≤ clockMind.reads.guards false (R.realPath t) i ↔
      7/4 ≤ clockRead (R.state t) i := by
    have hc := (clock_reads (physicalReadState i (R.realPath t))).2
    have hb : clockMind.reads.actionBar = 7/4 := by
      norm_num [clockMind,RationalMind.toInstance,clockData]
    have ho : clockMind.reads.outputs i = true := rfl
    change 0 ≤ (if clockMind.reads.outputs i = true then
      clockMind.reads.output (physicalReadState i (R.realPath t)) -
        clockMind.reads.actionBar else -1) ↔ _
    rw [ite_eq_left ho,hc,hb]
    exact sub_nonneg
  cases c
  · rw [hr]; exact ha
  · exact (clock_qualification R hr t i).trans (by rw [hr]; exact ha)

theorem clock_score (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (c : Bool) (t : ℝ) (i : Fin 2) :
    R.reads.scores c (R.realPath t) i = clockRead (R.state t) i := by
  rw [hr]
  cases c
  · exact (clock_reads (physicalReadState i (R.realPath t))).2
  · exact (clock_reads (physicalReadState i (R.realPath t))).1

/-- First events of both actual native searches, calculated from III.
The release for slot zero is the schedule's own initial release. -/
theorem clock_first_event (R : PhysicalGlobalData 2 2 Unit Unit)
    (hr : R.reads = clockMind.reads) (b : Bool)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, clockRead (R.state t) 0 = clockEarly b t ∧
      clockRead (R.state t) 1 = clockEarly b t - 2) (c : Bool) :
    ((R.native 1 c).search 0).event = some (clockFirst b,0) := by
  apply (native_event_iff _ 0).mpr
  have ht := clockFirst_bounds b
  have hvh := hv (clockFirst b) ht
  rw [clockEarly_first] at hvh
  refine ⟨?_,ht.2,?_,?_,?_,?_⟩
  · rw [(R.native 1 c).initial_release]; exact ht.1
  · exact (clock_guard_iff R hr c _ _).mpr (by linarith [hvh.1])
  · intro s hs hst j
    rw [(R.native 1 c).initial_release] at hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs,(le_of_lt hst).trans ht.2⟩
    have hev := hv s hs1
    have hlt := clockEarly_before b s hs hst
    apply lt_of_not_ge
    intro hq
    have hq' := (clock_guard_iff R hr c s j).mp hq
    fin_cases j <;> simp_all <;> linarith
  · intro j _
    rw [clock_score R hr,clock_score R hr]
    fin_cases j <;> simp_all
  · intro j _ _
    exact Fin.zero_le j

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_native_first_events (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ c,
      (((clockRun G hG bit hm ω).native 1 c).search 0).event =
        some (clockFirst (bit ω),0) ∧
      ((clockRun G hG bit hm ω).native 1 c).release 1 = clockFirst (bit ω) + 4 := by
  filter_upwards [clock_native_early G hG bit hm,clock_run_fields G hG bit hm]
    with ω he hω c
  let R := clockRun G hG bit hm ω
  have hn : ∀ t i, R.driver t (.inr (.inr (.inl (i,0,())))) =
      R.driver t (.inr (.inr (.inl (i,1,())))) := by
    intro t i
    rw [hω.1,clock_driver_coordinates,clock_driver_coordinates]
  have hv : ∀ t ∈ Icc (0:ℝ) 1, clockRead (R.state t) 0 = clockEarly (bit ω) t ∧
      clockRead (R.state t) 1 = clockEarly (bit ω) t - 2 := by
    intro t ht
    refine ⟨he t ht,?_⟩
    rw [clock_read_offset R rfl rfl hn t ⟨ht.1,ht.2.trans (by norm_num)⟩,he t ht]
  have hf := clock_first_event R rfl (bit ω) hv c
  refine ⟨hf,?_⟩
  exact (R.native 1 c).next_release 0 _ _ hf

end
end MindFormal.A876HistoryRepair
