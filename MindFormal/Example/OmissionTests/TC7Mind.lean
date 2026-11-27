import MindFormal.Example.OmissionTests.TC7Reference
import MindFormal.Example.OmissionTests.PrimitiveMind
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false

/-! TC7's admitted six-content examination family. The activity and trace
rates remain free positive parameters, chosen after the later read margins. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

/-- The wrong thought alone receives the native attended drive. -/
def tc7Drives (i : Fin 6) : ℝ := if i = 0 then 1/1000 else 0

/-- The right cue deficit is positive and one hundred times smaller. -/
def tc7Deficit (i : Fin 6) : ℝ := if i = 0 then 1/10000 else if i = 1 then 1/1000000 else 0

/-- The cue is content 2, the compensating context content 3. -/
def tc7Perturbation (i j : Fin 6) : ℝ :=
  twoColumnDeficit tc7Levels 2 3 (tc7Deficit i) j

theorem tc7Perturbation_cancels (i : Fin 6) :
    ∑ j, tc7Perturbation i j*tc7Levels j = 0 :=
  twoColumnDeficit_cancels tc7Levels 2 3 (tc7Deficit i)
    (ne_of_gt (tc7Levels_properties.1 3))

theorem tc7_denominator (i : Fin 6) :
    0 < (1-(1/2:ℝ))*squareMass tc7Levels+(1/2:ℝ)*tc7Levels i := by
  have hx := tc7Levels_properties.1 i
  have hQ := tc7Levels_properties.2.2.2.2
  positivity

/-- The one smooth shared residue, selected from the proved interpolation.
It is fixed before the noise and the activity/trace rates are chosen. -/
def tc7Residue (ε : ℝ) : ℝ → ℝ := Classical.choose
  (smooth_residue_interpolation tc7Levels
    (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels tc7Drives)
    tc7Levels_properties.2.1)

theorem tc7Residue_spec (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tc7Residue ε) ∧ HasCompactSupport (tc7Residue ε) ∧
      (∀ i, tc7Residue ε (tc7Levels i) =
        tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels tc7Drives i) ∧
      ∃ K : ℝ≥0, LipschitzWith K (tc7Residue ε) := Classical.choose_spec
  (smooth_residue_interpolation tc7Levels
    (tc7ResidueLevels 1 (1/100) ε (1/2) tc7Levels tc7Drives)
    tc7Levels_properties.2.1)

/-- Both writers, identity k, Y=x, O=x+v, and every required noise row. -/
def tc7Data (ν lam : ℚ) : RationalMind 6 1 Unit Unit Unit :=
  omissionData ν lam 1 (1/100) (1/2) 1 1 (1/1000)
    (21/200) (11/100) (3/20) (1/10) 10 1 0

theorem tc7Data_admissible {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) :
    (tc7Data ν lam).Admissible := by
  apply omissionData_admissible <;> norm_num <;> assumption

/-- The existing EquationInstance, with only transform and residue updated. -/
def tc7Instance {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) (noise : ℝ) : EquationInstance 6 1 Unit Unit Unit :=
  { (tc7Data ν lam).toInstance (tc7Data_admissible hν hlam) noise with
    transform := scaledPositivePart ε hε
    residue := fun r ↦ tc7Residue ε (r ()) }

/-- C1--C3 hold for every positive innovation size. No required coordinate
is dropped, and III is present even though its reference values are zero. -/
theorem tc7_admission {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) {noise : ℝ} (hn : 0 < noise) :
    InstanceAdmission (tc7Instance hν hlam ε hε noise) := by
  obtain ⟨K,hK⟩ := (tc7Residue_spec ε).2.2.2
  exact customized_admission _ ((tc7Data ν lam).admission (tc7Data_admissible hν hlam) hn)
    ε hε _ (hK.comp (LipschitzWith.eval ()))

/-- The full verified reference for this admitted mind at any finite
horizon and any positive activity/trace rates. -/
def tc7MindReference {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) (noise : ℝ) (H : ℝ≥0) :
    LearningReference (tc7Instance hν hlam ε hε noise).drift H := by
  apply tc7Reference _ H 1 ε hε tc7Levels tc7Drives (heldMode (some 0)) tc7Perturbation
  · exact fun i ↦ (tc7Levels_properties.1 i).le
  · simpa [tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      tc7Levels_properties.2.2.2.1
  · exact tc7Perturbation_cancels
  · intro i
    simpa [tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      (tc7_denominator i).ne'
  · rfl
  · intro r
    simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · simpa [tc7Instance,EquationInstance.drift,tc7Data,omissionData,RationalMind.toInstance] using
      (tc7Residue_spec ε).2.2.1
  · intro i
    simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,heldMode,tc7Drives,
      EquationInstance.drift,eq_comm]
  · intro z
    simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · ext b
    simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
  · intro i
    simp only [heldMode]
    split_ifs <;> simp

/-- The instantiated reference has exactly TC7's displayed full path. -/
theorem tc7MindReference_path {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) (noise : ℝ) (H : ℝ≥0) (t : HorizonTime (H:ℝ)) :
    (tc7MindReference hν hlam ε hε noise H).path t =
      tc7State (n := 1) (T := Unit) 1 (1/2) tc7Levels tc7Drives tc7Perturbation t := by
  change tc7State 1 (↑(1/2:ℚ)) tc7Levels tc7Drives tc7Perturbation t = _
  norm_num

/-- Both output cue links strengthen on the exact reference, and the
wrong increment strictly exceeds the positive right increment at every t>0. -/
theorem tc7_reference_gains {t : ℝ} (ht : 0 < t) :
    0 < mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
      tc7Levels tc7Drives tc7Perturbation t) 1 2-
      mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
        tc7Levels tc7Drives tc7Perturbation 0) 1 2 ∧
    mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
      tc7Levels tc7Drives tc7Perturbation t) 1 2-
      mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
        tc7Levels tc7Drives tc7Perturbation 0) 1 2 <
    mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
      tc7Levels tc7Drives tc7Perturbation t) 0 2-
      mindRelation (tc7State (n := 1) (T := Unit) 1 (1/2)
        tc7Levels tc7Drives tc7Perturbation 0) 0 2 := by
  have hi (i : Fin 6) : tc7Perturbation i 2 = -tc7Deficit i :=
    twoColumnDeficit_cue tc7Levels (by decide) _
  simp only [mindRelation,tc7State,Sum.elim_inl,
    compensatedRow_increment 1 (1/2) tc7Levels (tc7Drives 1) (tc7Levels 1)
      (tc7Perturbation 1) 2 (hi 1),
    compensatedRow_increment 1 (1/2) tc7Levels (tc7Drives 0) (tc7Levels 0)
      (tc7Perturbation 0) 2 (hi 0)]
  norm_num [tc7Deficit,tc7Levels]
  have he : Real.exp (-(1/20:ℝ)*t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hmono : Real.exp (-(3/50:ℝ)*t) < Real.exp (-(1/20:ℝ)*t) :=
    Real.exp_lt_exp.mpr (by linarith)
  simp only [neg_mul] at he hmono
  constructor <;> linarith

/-- TC7's primitive reads retain the moving value bank in V. -/
theorem tc7_reads {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) (noise : ℝ) (y : NativeReadState 1 Unit) :
    (tc7Instance hν hlam ε hε noise).reads.attention y = y.val.1 ∧
      (tc7Instance hν hlam ε hε noise).reads.output y = y.val.1+y.val.2 0 () := by
  simp [tc7Instance,tc7Data,omissionData,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply]

end
end MindFormal.OmissionTests
