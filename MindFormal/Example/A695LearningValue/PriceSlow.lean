import MindFormal.Example.A695LearningValue.PricePrimitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A positive common learning scale slows both complete II writers and
every III element. Activity and D4 retain their original time constants. -/
def slowData (information : Bool) (s : ℚ) : RationalMind 7 2 Unit Unit Sources :=
  let D := if information then informationData else data
  {D with gainFloor:=s,η:=fun b ↦ s*D.η b}

theorem slowData_admitted (information : Bool) {s : ℚ} (hs : 0 < s) :
    (slowData information s).Admissible := by
  let D := if information then informationData else data
  have hD : D.Admissible := by
    cases information
    · exact data_admitted
    · exact informationData_admitted
  exact {hD with η_pos:=fun b ↦ mul_pos hs (hD.η_pos b),gainFloor_pos:=hs}

def slowMind (information : Bool) (s : ℚ) (hs : 0 < s) (noise : ℝ) :=
  withDrive ((slowData information s).toInstance (slowData_admitted information hs) noise) epsilon

theorem slow_admitted (information : Bool) {s : ℚ} (hs : 0 < s)
    {noise : ℝ} (hn : 0 < noise) : InstanceAdmission (slowMind information s hs noise) :=
  withDrive_admitted _
    ((slowData information s).admission (slowData_admitted information hs) hn)
    (by norm_num [epsilon])

def slowDrift (information : Bool) (s : ℝ) : MindDriftData (Fin 7) 2 Unit Unit :=
  {drift information with gain:=fun _ ↦ s,η:=fun b ↦ s*(drift information).η b}

theorem slow_regular_real (information : Bool) (s : ℝ) :
    PhysicalCoefficientRegularity (slowDrift information s) := by
  exact {regular information with
    gain:=lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const s) _
    gain_bound:=⟨|s|,abs_nonneg s,fun _ _ ↦ le_rfl⟩}

theorem slow_mind_drift (information : Bool) {s : ℚ} (hs : 0 < s) (noise : ℝ) :
    canonicalPresenceData (slowMind information s hs noise).drift=slowDrift information s := by
  cases information
  all_goals
    simp only [canonicalPresenceData,slowMind,slowData,slowDrift,drift,mind,withDrive,
      RationalMind.toInstance,EquationInstance.drift,data,informationData,
      Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul]
    congr 1
    funext z
    simp

theorem slow_regular (information : Bool) {s : ℚ} (hs : 0 < s) :
    PhysicalCoefficientRegularity (slowDrift information s) := by
  rw [← slow_mind_drift information hs 1]
  exact canonicalPresence_regular_of_primitives _
    (slow_admitted information hs (by norm_num : (0:ℝ)<1)).regular
    (slow_admitted information hs (by norm_num : (0:ℝ)<1)).presence_derivative_lipschitz

def learningFactor (s : ℝ) : Coord → ℝ
  | .inl _ => s
  | .inr (.inr (.inl _)) => s
  | _ => 1

theorem slow_drift_coordinate (information : Bool) (s : ℝ)
    (u q : Fin 7 → ℝ) (x : State) (c : Coord) :
    assembledDrift (slowDrift information s) u q x c =
      learningFactor s c*assembledDrift (drift information) u q x c := by
  have hg : (drift information).gain=fun _ ↦ (1:ℝ) := by
    cases information <;> simp [drift,canonicalPresenceData,mind,withDrive,
      RationalMind.toInstance,EquationInstance.drift,data,informationData]
  have hr : assembledResidual (slowDrift information s) u x =
      assembledResidual (drift information) u x := rfl
  have hi : assembledInputs (slowDrift information s) u q x =
      assembledInputs (drift information) u q x := rfl
  rcases c with ij | (i | (iba | il))
  · simp only [assembledDrift,slowDrift,learningFactor,Sum.elim_inl,hg]
    ring
  · simp only [assembledDrift,learningFactor,Sum.elim_inr,Sum.elim_inl,one_mul]
    rfl
  · change _*(s*_)*(slowDrift information s).response
      (assembledResidual (slowDrift information s) u x iba.2.2) iba.2.1 = _
    rw [hr]
    dsimp only [slowDrift,learningFactor,assembledDrift,Sum.elim_inr,Sum.elim_inl]
    ring
  · simp only [assembledDrift,learningFactor,Sum.elim_inr,one_mul]
    rfl

theorem slow_difference (information : Bool) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (u q v p : Fin 7 → ℝ) (x y : State) :
    ‖assembledDrift (slowDrift information s) u q x-
      assembledDrift (slowDrift information s) v p y‖ ≤
        ‖assembledDrift (drift information) u q x-assembledDrift (drift information) v p y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro c
  change |assembledDrift (slowDrift information s) u q x c-
    assembledDrift (slowDrift information s) v p y c| ≤ _
  rw [slow_drift_coordinate,slow_drift_coordinate,← mul_sub,abs_mul]
  have hc : |learningFactor s c| ≤ 1 := by
    rcases c with ij | (i | (iba | il)) <;> simp [learningFactor,abs_of_nonneg hs,hs1]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
    (by simpa only [one_mul,Pi.sub_apply,Real.norm_eq_abs] using (norm_le_pi_norm
      (assembledDrift (drift information) u q x - assembledDrift (drift information) v p y) c))

theorem slow_box_difference (information : Bool) {s U R : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u q : Fin 7 → ℝ) (x y : State) (hu : ‖u‖ ≤ U) (hun : 0 ≤ u)
    (hqb : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hxr : ∀ i, 0 ≤ mindTrace x i) (hyr : ∀ i, 0 ≤ mindTrace y i) :
    ‖assembledDrift (slowDrift information s) u q x-
      assembledDrift (slowDrift information s) u q y‖ ≤
        fullBoxLipschitz (drift information) (regular information) U R*‖x-y‖ := by
  exact (slow_difference information hs hs1 u q u q x y).trans (by
    simpa only [sub_self,norm_zero,zero_add] using
      (physicalDrift_box_difference (drift information) (regular information) hU hR
        u q u q x y hu (binary_array_norm q hqb) hx hu (binary_array_norm q hqb) hy
        hun hun hqb hqb hxr hyr))

end
end MindFormal.A695LearningValue.Price
