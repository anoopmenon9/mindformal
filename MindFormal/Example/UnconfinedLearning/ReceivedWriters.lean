import MindFormal.Example.UnconfinedLearning.Construction
set_option linter.style.header false

/-! The actual received-outcome writers in ST6/ST7/ST13. All inputs,
pulses, states and drivers below come from the existing native constructor.
The two errors are retained even though the response copies the first.
-/
namespace MindFormal.UnconfinedLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The complete source error, including D4's moving presence rate. -/
def receivedError (ε : ℝ) (u : Fin 1 → ℝ)
    (s : MindState (Fin 1) 2 Unit Unit) (b : Fin 2) : ℝ :=
  u 0 + (assembledPresenceRate (mind ε).drift s 0 -
    (mind ε).drift.presence (mindTrace s 0)) * mindValue s 0 b ()

theorem residual_received (ε : ℝ) (u : Fin 1 → ℝ)
    (s : MindState (Fin 1) 2 Unit Unit) (b : Fin 2) :
    assembledResidual (mind ε).drift u s () b = receivedError ε u s b := by
  simp [assembledResidual, receivedError, EquationInstance.drift, mind]

/-- III retains both unequal-rate writers; no deterministic drift is
asserted to be nonzero at every instant. -/
theorem received_writers (ε : ℝ) (u q : Fin 1 → ℝ)
    (s : MindState (Fin 1) 2 Unit Unit) :
    mindValue (assembledDrift (mind ε).drift u q s) 0 0 () =
      (mind ε).drift.presence (mindTrace s 0) * receivedError ε u s 0 ∧
    mindValue (assembledDrift (mind ε).drift u q s) 0 1 () =
      2 * (mind ε).drift.presence (mindTrace s 0) * receivedError ε u s 0 := by
  constructor
  · change (mind ε).drift.presence (mindTrace s 0) * 1 *
      assembledResidual (mind ε).drift u s () 0 = _
    rw [residual_received]
    ring
  · change (mind ε).drift.presence (mindTrace s 0) * 2 *
      assembledResidual (mind ε).drift u s () 0 = _
    rw [residual_received]
    ring

/-- II's actual gain keeps the second delivered error as well as the first. -/
theorem received_gain (ε : ℝ) (u : Fin 1 → ℝ)
    (s : MindState (Fin 1) 2 Unit Unit) :
    (mind ε).drift.gain (fun a b ↦ |assembledResidual (mind ε).drift u s a b|) =
      1 + (1/4:ℝ) *
        (squareSat (receivedError ε u s 0) + squareSat (receivedError ε u s 1)) := by
  simp [EquationInstance.drift, mind, gain, Fin.sum_univ_two, squareSat,
    ← residual_received]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem value_loading (ε : ℝ) (z : InstanceArguments 1 2 Unit Unit) (b : Fin 2)
    (j : Coord) : (mind ε).amplitude z (valueCoord b) j =
      if j = valueCoord b then ε else 0 := rfl

/-- The full II equation uses the original relation innovation, gain,
drive, presence, return and prediction coordinates. -/
theorem ae_received_relation (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t →
      mindRelation ((global ε hε G hG ω).state t) 0 0 =
        (∫ r in (0:ℝ)..t,
          assembledDrift (mind ε).drift ((global ε hε G hG ω).input r)
            ((global ε hε G hG ω).pulse r) ((global ε hε G hG ω).state r) (.inl (0,0))) +
        ε * G.brownian (.inl (0,0)) t.toNNReal ω := by
  filter_upwards [physicalBrownian_global_identification
    (data ε hε G hG).toPhysicalNoiseData] with ω hi
  intro t ht
  have he := physicalGlobal_coordinate_equation (global ε hε G hG ω) t ht (.inl (0,0))
  rw [global_zero] at he
  have hv := congrArg (fun s ↦ s (.inl (0,0))) (hi.1 t.toNNReal)
  have hd : ((constantNoise ε).noise G).driver.path t.toNNReal ω (.inl (0,0)) =
      ε * G.brownian (.inl (0,0)) t.toNNReal ω := by
    simp [ConstantNoise.driver, constantLoading, ConstantInstanceNoise.noise,
      constantNoise, mind]
  change (global ε hε G hG ω).driver t.toNNReal (.inl (0,0)) =
    ((constantNoise ε).noise G).driver.path t.toNNReal ω (.inl (0,0)) at hv
  rw [hv,hd] at he
  simpa only [mindRelation,global_drift,Pi.zero_apply,zero_add,add_zero] using he

/-- Both integrated III equations on the original global run and the
actual constant-positive, separate source coordinates, at every time. -/
theorem ae_received_equations (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ b : Fin 2,
      mindValue ((global ε hε G hG ω).state t) 0 b () =
        (∫ r in (0:ℝ)..t,
          (mind ε).η b * (mind ε).drift.presence
            (mindTrace ((global ε hε G hG ω).state r) 0) *
            receivedError ε ((global ε hε G hG ω).input r)
              ((global ε hε G hG ω).state r) 0) +
        ε * G.brownian (valueCoord b) t.toNNReal ω := by
  filter_upwards [physicalBrownian_global_identification
    (data ε hε G hG).toPhysicalNoiseData] with ω hi
  intro t ht b
  have he := physicalGlobal_coordinate_equation (global ε hε G hG ω) t ht (valueCoord b)
  rw [global_zero] at he
  have hd := hi.1 t.toNNReal
  have hv := congrArg (fun s ↦ s (valueCoord b)) hd
  rw [show (data ε hε G hG).toPhysicalNoiseData.driver.path t.toNNReal ω =
    ((constantNoise ε).noise G).driver.path t.toNNReal ω from rfl,
    driver_value] at hv
  change (global ε hε G hG ω).driver t.toNNReal (valueCoord b) = _ at hv
  rw [hv] at he
  change mindValue ((global ε hε G hG ω).state t) 0 b () = _ at he
  convert he using 1
  simp only [valueCoord, Pi.zero_apply, zero_add, add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change _ = (mind ε).drift.presence
    (mindTrace ((global ε hε G hG ω).state r) 0) * (mind ε).η b *
    assembledResidual (mind ε).drift ((global ε hε G hG ω).input r)
      ((global ε hε G hG ω).state r) () 0
  rw [residual_received]
  ring

end
end MindFormal.UnconfinedLearning
