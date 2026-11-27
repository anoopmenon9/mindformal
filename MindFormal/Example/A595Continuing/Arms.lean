import MindFormal.Example.UnconfinedLearning.Construction
set_option linter.style.header false

/-! F5's two distinct parameter arms. `settling` is exactly ST6's identity
response and bounded signed action read; `escape` is the installed ST13
copy-first-error response and unbounded value-contrast read. Both retain
the same positive independent innovations, bounded moving drive and gain,
trace, link writer and native pauses. They are alternative instances.
Admission and constant loading are proved for every positive noise size.
Consumers pair an arm with the shared ST7 world and residual constructor.
-/
namespace MindFormal.A595Continuing
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

inductive Arm where
  | settling
  | escape
  deriving DecidableEq

def settlingOutput (z : ℝ × UnconfinedLearning.Values) : ℝ :=
  z.1 + (Real.tanh (z.2 0 ()) - Real.tanh (z.2 1 ()))/10

theorem settlingOutput_lipschitz : LipschitzWith (6/5) settlingOutput := by
  have hv b := Saturation.tanh_lipschitz.comp (UnconfinedLearning.value_projection b)
  have h := LipschitzWith.prod_fst.add
    ((lipschitzWith_smul (β := ℝ) (1/10 : ℝ)).comp ((hv 0).sub (hv 1)))
  convert h using 1
  · norm_num
  · funext z; dsimp [settlingOutput]; ring

def settlingReads : PhysicalNativeReads 1 2 Unit :=
  { UnconfinedLearning.reads with
    output := ⟨fun z ↦ settlingOutput z.val,
      settlingOutput_lipschitz.continuous.comp continuous_subtype_val⟩
    actionBar := 3 }

def mind (arm : Arm) (ε : ℝ) : EquationInstance 1 2 Unit Unit UnconfinedLearning.Coord :=
  match arm with
  | .escape => UnconfinedLearning.mind ε
  | .settling => { UnconfinedLearning.mind ε with response := id, reads := settlingReads }

theorem settling_regular (ε : ℝ) (hε : 0 < ε) :
    PresenceIndependentRegularity (mind .settling ε).drift := by
  refine { UnconfinedLearning.primitive_regular ε hε with
    response := (LipschitzWith.id).locallyLipschitz
    response_growth := ?_ }
  refine ⟨1, by norm_num, fun z ↦ ?_⟩
  change ‖z‖ ≤ 1 * (1 + ‖z‖)
  linarith

theorem settlingOutput_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z,
    |settlingReads.output z| ≤ K * (1 + ‖z.val‖) := by
  refine ⟨6/5, by norm_num, fun z ↦ ?_⟩
  have h := settlingOutput_lipschitz.norm_sub_le z.val 0
  have hz : settlingOutput 0 = 0 := by simp [settlingOutput]
  rw [hz, sub_zero, sub_zero] at h
  change |settlingOutput z.val| ≤ _
  exact h.trans (by norm_num)

theorem admission (arm : Arm) (ε : ℝ) (hε : 0 < ε) : InstanceAdmission (mind arm ε) := by
  cases arm with
  | escape => exact UnconfinedLearning.admission ε hε
  | settling =>
    refine { UnconfinedLearning.admission ε hε with
      regular := settling_regular ε hε
      response_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
        (LipschitzWith.id).locallyLipschitz _
      output_bounded_lipschitz := fun R _ ↦ ⟨6/5,
        LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
          settlingOutput_lipschitz.dist_le_mul x.val y.val⟩
      output_lipschitz := settlingOutput_lipschitz.locallyLipschitz.comp
        (LipschitzWith.subtype_val _).locallyLipschitz
      output_growth := settlingOutput_growth
      response_monotone := ?_
      output_activity_monotone := ?_
      output_value_monotone := ?_ }
    · intro b j
      left
      intro v r s hrs
      change Function.update v j r b ≤ Function.update v j s b
      by_cases h : b = j
      · subst b; simpa using hrs
      · simp [Function.update_of_ne h]
    · intro v x y hxy
      change (x : ℝ) + _ ≤ (y : ℝ) + _
      exact add_le_add (show (x : ℝ) ≤ y from hxy) le_rfl
    · intro b t
      cases t
      fin_cases b
      · left
        intro x v r s hrs
        have h := Saturation.tanh_strictMono.monotone hrs
        simp [mind, settlingReads, settlingOutput]
        linarith
      · right
        intro x v r s hrs
        have h := Saturation.tanh_strictMono.monotone hrs
        simp [mind, settlingReads, settlingOutput]
        linarith

def constantNoise (arm : Arm) (ε : ℝ) : ConstantInstanceNoise (mind arm ε) where
  matrix := (mind arm ε).amplitude (0,0,0)
  constant := by intro z; cases arm <;> rfl

/-- The parameter arms are not imposed on the same instance: their actual
responses disagree on a nonzero second-kind error. -/
theorem arms_distinct (ε : ℝ) : mind .settling ε ≠ mind .escape ε := by
  intro h
  have he := congrArg (fun I : EquationInstance 1 2 Unit Unit UnconfinedLearning.Coord ↦
    I.response ![0,1] 1) h
  norm_num [mind, UnconfinedLearning.mind] at he

end
end MindFormal.A595Continuing
