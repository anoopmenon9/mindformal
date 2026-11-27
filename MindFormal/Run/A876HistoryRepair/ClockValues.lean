import MindFormal.Run.A876HistoryRepair.ClockFields
import MindFormal.Equations.A876HistoryRepair.ClockDynamics
import MindFormal.Run.WritingVariation

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clock_driver_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Fin 3)) (t : ℝ≥0) (ω : Ω) (c : ClockCoord) :
    (clockConstant.noise G).driver.path t ω c =
      match c with
      | .inl _ => G.brownian 1 t ω
      | .inr (.inl _) => G.brownian 0 t ω
      | .inr (.inr (.inl _)) => G.brownian 2 t ω
      | .inr (.inr (.inr _)) => 0 := by
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simp [ConstantNoise.driver,constantLoading,ConstantInstanceNoise.noise,
      clockConstant,clockData,Fin.sum_univ_succ]

/-- III determines the noise-cancelled read on the actual run. The
equality of the two driver rows is primitive loading data, not a chosen
value or event path. -/
theorem clock_read_integral (R : PhysicalGlobalData 2 2 Unit Unit)
    (hd : R.data = clockMind.drift) (hs : R.start.val = clockStartValue)
    (hn : ∀ t i, R.driver t (.inr (.inr (.inl (i,0,())))) =
      R.driver t (.inr (.inr (.inl (i,1,())))))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 5) (i : Fin 2) :
    clockRead (R.state t) i = (if i = 1 then -2 else 0) +
      ∫ s in (0:ℝ)..t, R.input s 1 - (clockRead (R.state s) 0 + clockRead (R.state s) 1) := by
  let j0 : ClockCoord := .inr (.inr (.inl (i,0,())))
  let j1 : ClockCoord := .inr (.inr (.inl (i,1,())))
  have he0 := physicalGlobal_coordinate_equation R t ht.1 j0
  have he1 := physicalGlobal_coordinate_equation R t ht.1 j1
  have hi0 := physicalGlobal_drift_coordinate_integrable R j0 le_rfl ht.1
  have hi1 := physicalGlobal_drift_coordinate_integrable R j1 le_rfl ht.1
  have hi : (∫ s in (0:ℝ)..t,
      assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j0) -
      (∫ s in (0:ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s) (R.state s) j1) =
      ∫ s in (0:ℝ)..t, R.input s 1 - (clockRead (R.state s) 0 + clockRead (R.state s) 1) := by
    rw [← intervalIntegral.integral_sub hi0 hi1]
    apply intervalIntegral.integral_congr
    intro s hst
    rw [uIcc_of_le ht.1] at hst
    rw [hd]
    exact clock_read_drift _ _ _ (clock_trace_plateau R hd hs s ⟨hst.1,hst.2.trans ht.2⟩) i
  have hstart : R.state 0 j0 - R.state 0 j1 = if i = 1 then -2 else 0 := by
    rw [physicalGlobal_state_zero,hs]
    simp [j0,j1,clockStartValue]
  have hn' := hn t.toNNReal i
  change R.driver t.toNNReal j0 = R.driver t.toNNReal j1 at hn'
  change R.state t j0 - R.state t j1 = _
  dsimp only [j0,j1] at he0 he1
  linarith

theorem clock_read_offset (R : PhysicalGlobalData 2 2 Unit Unit)
    (hd : R.data = clockMind.drift) (hs : R.start.val = clockStartValue)
    (hn : ∀ t i, R.driver t (.inr (.inr (.inl (i,0,())))) =
      R.driver t (.inr (.inr (.inl (i,1,())))))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 5) :
    clockRead (R.state t) 1 = clockRead (R.state t) 0 - 2 := by
  have h0 := clock_read_integral R hd hs hn t ht 0
  have h1 := clock_read_integral R hd hs hn t ht 1
  norm_num at h0 h1
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem clock_native_read_integral (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) (bit : Ω → Bool)
    (hm : Measurable[G.filtration 0] bit) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0:ℝ) 5,
      clockRead ((clockRun G hG bit hm ω).state t) 0 =
        ∫ s in (0:ℝ)..t, clockDose (bit ω) s -
          2 * clockRead ((clockRun G hG bit hm ω).state s) 0 + 2 := by
  filter_upwards [clock_run_fields G hG bit hm] with ω hω t ht
  let R := clockRun G hG bit hm ω
  have hn : ∀ t i, R.driver t (.inr (.inr (.inl (i,0,())))) =
      R.driver t (.inr (.inr (.inl (i,1,())))) := by
    intro t i
    rw [hω.1,clock_driver_coordinates,clock_driver_coordinates]
  have hi := clock_read_integral R rfl rfl hn t ht 0
  norm_num at hi
  rw [hi]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have ho := clock_read_offset R rfl rfl hn s ⟨hs.1,hs.2.trans ht.2⟩
  have hu : R.input s 1 = clockDose (bit ω) s := by
    unfold PhysicalGlobalData.input
    rw [hω.2]
    simp [clockWorldRead,max_eq_left hs.1]
  dsimp only
  rw [hu,ho]
  ring

end
end MindFormal.A876HistoryRepair
