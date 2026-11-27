import MindFormal.Run.A876HistoryRepair.ClockProjection
import MindFormal.Run.A876HistoryRepair.ClockValueMatch

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clockCore_solution_unique
    (w x y : C(HorizonTime (1:ℝ),MindState (Fin 2) 0 Unit Unit))
    (hw : w ⟨0,by norm_num,by norm_num⟩ = 0)
    (hwt : ∀ t i l, mindTrace (w t) i l = 0)
    (hx : PhysicalFixedSolution (show (0:ℝ) ≤ 1 by norm_num) clockCoreData
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (clockCore clockStartValue) w x)
    (hy : PhysicalFixedSolution (show (0:ℝ) ≤ 1 by norm_num) clockCoreData
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (clockCore clockStartValue) w y) : x = y := by
  obtain ⟨z,_,hz⟩ := physicalDrift_nonexplosion clockCoreData clockCore_regular
    (fun _ ↦ by norm_num [clockCoreData]) (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    measurable_const measurable_const (fun _ _ ↦ by simp)
    (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by simp)
    (clockCore clockStartValue) (show PhysicalMindState (clockCore clockStartValue)
      from clockStart_physical) w hw hwt
  exact (hz x hx).trans (hz y hy).symm

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_native_core_match (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (a b : Ω → Bool)
    (ha : Measurable[G.filtration 0] a) (hb : Measurable[G.filtration 0] b) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) 1,
      clockCore ((clockRun G hG a ha ω).state t) =
        clockCore ((clockRun G hG b hb ω).state t) := by
  filter_upwards [clock_effective_input G hG a ha,clock_effective_input G hG b hb,
    clock_run_fields G hG a ha,clock_run_fields G hG b hb] with ω hA hB hfA hfB
  let R := clockRun G hG a ha ω
  let S := clockRun G hG b hb ω
  have hr := clockCorePath_solution R rfl rfl hA
  have hs := clockCorePath_solution S rfl rfl hB
  have hw : projectPath clockCoreIndex (R.toFinite 1).driver =
      projectPath clockCoreIndex (S.toFinite 1).driver := by
    ext t j
    change R.driver ⟨t,t.property.1⟩ (clockCoreIndex j) =
      S.driver ⟨t,t.property.1⟩ (clockCoreIndex j)
    rw [hfA.1,hfB.1]
  rw [← hw] at hs
  have hxy : clockCorePath R = clockCorePath S := by
    apply clockCore_solution_unique _ _ _ _ _ hr hs
    · change clockCore (R.driver 0) = 0
      rw [R.driver_zero]
      rfl
    · intro t i l
      exact R.driver_trace ⟨t,t.property.1⟩ i l
  intro t ht
  have h := congrArg (fun x : C(HorizonTime (1:ℝ),MindState (Fin 2) 0 Unit Unit) ↦
    x.IccExtend (by norm_num) t) hxy
  rw [clockCorePath_state R t ht,clockCorePath_state S t ht] at h
  exact h

theorem clock_native_read_at_one (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ i : Fin 2,
      clockRead ((clockRun G hG bit hm ω).state 1) i = if i = 0 then 3 else 1 := by
  filter_upwards [clock_native_early G hG bit hm,clock_run_fields G hG bit hm]
    with ω he hω i
  let R := clockRun G hG bit hm ω
  have h3 : clockEarly (bit ω) 1 = 3 := by cases bit ω <;> norm_num [clockEarly]
  have h0 : clockRead (R.state 1) 0 = 3 := (he 1 ⟨by norm_num,le_rfl⟩).trans h3
  have hn : ∀ t i, R.driver t (.inr (.inr (.inl (i,0,())))) =
      R.driver t (.inr (.inr (.inl (i,1,())))) := by
    intro t i
    rw [hω.1,clock_driver_coordinates,clock_driver_coordinates]
  have h1 := clock_read_offset R rfl rfl hn 1 ⟨by norm_num,by norm_num⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simpa only [↓reduceIte] using h0
  · simp only [show (1:Fin 2) ≠ 0 from by decide,↓reduceIte]
    change clockRead (R.state 1) 1 = 1
    linarith

/-- Both complete native physical states meet at the deterministic cut.
This includes every signed value and relation coordinate, the reflected
activities and moving traces. No equality of terminal states is assumed. -/
theorem clock_native_full_match (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (a b : Ω → Bool)
    (ha : Measurable[G.filtration 0] a) (hb : Measurable[G.filtration 0] b) :
    ∀ᵐ ω ∂G.μ, (clockRun G hG a ha ω).state 1 = (clockRun G hG b hb ω).state 1 := by
  filter_upwards [clock_native_core_match G hG a b ha hb,
    clock_second_kind_match G hG a b ha hb,
    clock_native_read_at_one G hG a ha,clock_native_read_at_one G hG b hb]
    with ω hcore hv hA hB
  have hc := hcore 1 ⟨by norm_num,le_rfl⟩
  funext j
  rcases j with ⟨i,j⟩ | (i | (⟨i,k,a'⟩ | ⟨i,l⟩))
  · exact congrFun hc (.inl (i,j))
  · exact congrFun hc (.inr (.inl i))
  · cases a'
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · have h1 := hv 1 ⟨by norm_num,by norm_num⟩ i
      have h0A := hA i
      have h0B := hB i
      unfold clockRead at h0A h0B
      change mindValue ((clockRun G hG a ha ω).state 1) i 0 () =
        mindValue ((clockRun G hG b hb ω).state 1) i 0 ()
      linarith
    · exact hv 1 ⟨by norm_num,by norm_num⟩ i
  · exact congrFun hc (.inr (.inr (.inr (i,l))))

end
end MindFormal.A876HistoryRepair
