import MindFormal.Example.Coholding.CH1.Reference
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! A computed local Lipschitz bound for the complete CH1 drift, including
its received input. This charges the strict-past sensory step at zero. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

abbrev LocalVar := RationalMind.Var 3 2 Unit Unit

def localDriftE (c : Coord) : RExpr LocalVar :=
  driftE (.const epsilon) (fun c ↦ .var (.inl c))
    (fun i ↦ .var (.inr (.inl i))) (fun i ↦ .var (.inr (.inr i))) c

def localBox : LocalVar → ℚ × ℚ
  | .inl (.inr (.inl _)) => (0,1)
  | .inl (.inr (.inr (.inr _))) => (0,1)
  | .inl _ => (-1,1)
  | .inr _ => (0,1)

set_option maxRecDepth 16000 in
theorem local_enclosure_check : ∀ c, ((localDriftE c).bound localBox).ok = true ∧
    ((localDriftE c).bound localBox).lip ≤ 10^25 := by decide +kernel

theorem arguments_in_box (u q : Fin 3 → ℝ) (hu : ∀ i, u i ∈ Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (z : State) (hz : PhysicalMindState z) (hn : ‖z‖ ≤ 1) :
    RExpr.InBox localBox (Sum.elim z (Sum.elim u q)) := by
  intro v
  have hc (c : Coord) : -1 ≤ z c ∧ z c ≤ 1 := abs_le.mp ((norm_le_pi_norm z c).trans hn)
  rcases v with c | (i | i)
  · rcases c with ij | (i | (iba | il))
    · simpa [localBox] using hc (.inl ij)
    · simpa [localBox,mindActivity] using And.intro (hz.1 i) (hc (.inr (.inl i))).2
    · simpa [localBox] using hc (.inr (.inr (.inl iba)))
    · simpa [localBox,mindTrace] using And.intro (hz.2 il.1 il.2) (hc (.inr (.inr (.inr il)))).2
  · simpa [localBox] using hu i
  · simpa [localBox] using hq i

theorem eval_localDriftE (joint : Bool) (e : ℝ) (u q : Fin 3 → ℝ) (z : State)
    (hz : PhysicalMindState z) (c : Coord) :
    (localDriftE c).eval (Sum.elim z (Sum.elim u q)) =
      assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift u q z c := by
  rw [localDriftE,eval_driftE]
  exact (explicit_drift joint epsilon epsilon_positive epsilon_admissible e u q z hz c).symm

theorem local_drift_lipschitz (joint : Bool) (e : ℝ) (u v q : Fin 3 → ℝ)
    (hu : ∀ i, u i ∈ Icc (0:ℝ) 1) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) (z y : State)
    (hz : PhysicalMindState z) (hy : PhysicalMindState y) (hnz : ‖z‖ ≤ 1) (hny : ‖y‖ ≤ 1) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift u q z-
      assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift v q y‖ ≤
        (10:ℝ)^25*(‖z-y‖+‖u-v‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ (10:ℝ)^25*(‖z-y‖+‖u-v‖))).mpr
  intro c
  change |assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift u q z c-
    assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift v q y c| ≤ _
  rw [←eval_localDriftE joint e u q z hz,←eval_localDriftE joint e v q y hy]
  have hc := local_enclosure_check c
  have hd := (RExpr.bound_sound localBox (localDriftE c) hc.1).2 _ _ (‖z-y‖+‖u-v‖)
    (arguments_in_box u q hu hq z hz hnz) (arguments_in_box v q hv hq y hy hny) (by
      intro a
      rcases a with c | (i | i)
      · exact (norm_le_pi_norm (z-y) c).trans (le_add_of_nonneg_right (norm_nonneg _))
      · exact (norm_le_pi_norm (u-v) i).trans (le_add_of_nonneg_left (norm_nonneg _))
      · simp only [Sum.elim_inr,sub_self,abs_zero]; positivity)
  have hl : (((localDriftE c).bound localBox).lip:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast hc.2
  exact hd.trans (mul_le_mul_of_nonneg_right hl (by positivity))

theorem right_input_bounds (joint : Bool) (i : Fin 3) :
    rightInput joint epsilon i ∈ Icc (0:ℝ) 1 := by
  fin_cases i <;> cases joint <;> norm_num [rightInput,epsilon]

theorem holding_focus_bounds (i : Fin 3) : holdingFocus i ∈ Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [holdingFocus]

theorem held_mode_value : heldMode (some (0:Fin 3)) = holdingFocus := by
  funext i
  fin_cases i <;> norm_num [heldMode,holdingFocus]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_input_bounds (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) :
    (∀ i, ((experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).supportHistory ω).input t i ∈ Icc (0:ℝ) 1) ∧
    ‖((experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).supportHistory ω).input t-
      rightInput joint epsilon‖ ≤ (epsilon:ℝ)^2 := by
  rw [actual_input joint epsilon epsilon_positive epsilon_admissible e he G hG ω hω t t.property]
  constructor
  · intro i
    fin_cases i <;> cases joint <;> by_cases ht : 0 < (t:ℝ) <;> norm_num [ht,epsilon]
  · apply (pi_norm_le_iff_of_nonneg (sq_nonneg (epsilon:ℝ))).mpr
    intro i
    fin_cases i <;> cases joint <;> by_cases ht : 0 < (t:ℝ) <;> norm_num [ht,rightInput,epsilon]

theorem native_local_residual (joint : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : HorizonTime (finiteHorizon:ℝ)) (z : State) (hz : PhysicalMindState z)
    (hclose : ‖z-(reference joint).path t‖ ≤ 1/5) :
    ‖assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (((experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).supportHistory ω).input t)
      (((experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).supportHistory ω).pulse t) z-
      (reference joint).forcing t‖ ≤
        (10:ℝ)^25*‖z-(reference joint).path t‖+2*(10:ℝ)^25*(epsilon:ℝ)^2 := by
  have hp := (native_short_window joint epsilon epsilon_positive epsilon_admissible e he G hG ω).2.2 t t.property
  rw [hp,held_mode_value]
  have hi := actual_input_bounds joint e he G hG ω hω t
  have hy := reference_norm_bound joint t
  have hz1 : ‖z‖ ≤ 1 := by
    have hn := norm_add_le (z-(reference joint).path t) ((reference joint).path t)
    rw [sub_add_cancel] at hn
    linarith
  have hh := window_box t
  have hl := local_drift_lipschitz joint e _ _ holdingFocus hi.1 (right_input_bounds joint)
    holding_focus_bounds z ((reference joint).path t) hz (reference_physical joint hh.1 hh.2)
    hz1 (hy.trans (by norm_num))
  have hb := complete_reference_defect joint e t
  have htri := norm_add_le
    (assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (((experiment joint epsilon epsilon_positive epsilon_admissible e he G hG).supportHistory ω).input t) holdingFocus z-
      assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
        (rightInput joint epsilon) holdingFocus ((reference joint).path t))
    (assembledDrift (mind joint epsilon epsilon_positive epsilon_admissible e).drift
      (rightInput joint epsilon) holdingFocus ((reference joint).path t)-(reference joint).forcing t)
  rw [sub_add_sub_cancel] at htri
  linarith [mul_le_mul_of_nonneg_left hi.2 (by positivity : (0:ℝ) ≤ (10:ℝ)^25)]

end
end MindFormal.CoholdingCH1
