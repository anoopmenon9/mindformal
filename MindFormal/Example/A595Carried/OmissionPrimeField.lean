import MindFormal.Example.A595Carried.OmissionUnfed

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Prime

def selected : Coord 3 → Bool
  | .inl (i,j) => decide (i ≠ 2 ∧ j = 2)
  | .inr (.inl i) => decide (i ≠ 2)
  | _ => false

def part : State 3 →L[ℝ] State 3 := ContinuousLinearMap.pi fun c ↦
  if selected c then ContinuousLinearMap.proj c else 0

theorem part_apply (s : State 3) (c : Coord 3) :
    part s c = if selected c then s c else 0 := by
  simp [part]
  split_ifs <;> rfl

theorem activity_bound (s : State 3) (i : Fin 3) (hi : i ≠ 2) :
    |mindActivity s i| ≤ ‖part s‖ := by
  have h := norm_le_pi_norm (part s) (.inr (.inl i))
  simpa [Real.norm_eq_abs,part_apply,selected,hi,mindActivity] using h

theorem column_bound (s : State 3) (i : Fin 3) (hi : i ≠ 2) :
    |mindRelation s i 2| ≤ ‖part s‖ := by
  have h := norm_le_pi_norm (part s) (.inl (i,2))
  simpa [Real.norm_eq_abs,part_apply,selected,hi,mindRelation] using h

theorem prediction_bound (s : State 3)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ 1) (i : Fin 3) (hi : i ≠ 2) :
    |∑ j, mindRelation s i j*mindActivity s j| ≤ 3*‖part s‖ := by
  calc
    _ ≤ ∑ j, |mindRelation s i j*mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖part s‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (hx j).1]
      by_cases hj : j = 2
      · subst j
        exact (mul_le_mul_of_nonneg_left (hx 2).2 (abs_nonneg _)).trans
          (by simpa only [mul_one] using column_bound s i hi)
      · have hh := mul_le_mul (hw i j) (activity_bound s j hj)
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa only [one_mul,abs_of_nonneg (hx j).1] using hh
    _ = _ := by simp

theorem target_bound (P : Parameters) (s : State 3) (u : Fin 3 → ℝ)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ 1) (i : Fin 3) (hi : i ≠ 2) (hu : u i = 0) :
    normalizedTarget 1 (P.m^2) (neutralInputs u s) i ≤ 3*‖part s‖ := by
  have hJ := neutral_inputs_nonnegative u s
  have hp : 1 ≤ pool 1 (neutralInputs u s) := by
    unfold pool
    linarith [Finset.sum_nonneg (fun j (_ : j∈Finset.univ) ↦ hJ j)]
  have hn : neutralInputs u s i ≤ 3*‖part s‖ := by
    unfold neutralInputs
    rw [hu,zero_add]
    exact max_le ((le_abs_self _).trans (prediction_bound s hx hw i hi)) (by positivity)
  unfold normalizedTarget
  apply max_le
  · have hh := div_le_self (hJ i) hp
    nlinarith [sq_nonneg P.m]
  · positivity

theorem column_field_bound (P : Parameters) (s : State 3) (u : Fin 3 → ℝ)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ 1) (i : Fin 3) (hi : i ≠ 2) (hu : u i = 0) :
    |assembledDrift (neutralData 3 P) u 0 s (.inl (i,2))| ≤ 5*P.m*‖part s‖ := by
  have hp := prediction_bound s hx hw i hi
  have hc : |mindTrace s 2 ()-mindRelation s i 2| ≤ 2 := by
    have hrabs : |mindTrace s 2 ()| ≤ 1 := by
      rw [abs_of_nonneg (hr 2).1]
      exact (hr 2).2
    have h := (abs_sub _ _).trans (add_le_add hrabs (hw i 2))
    linarith
  have ha : |(1-P.β)*mindTrace s 2 ()*(-∑ j, mindRelation s i j*mindActivity s j)| ≤
      3*‖part s‖ := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr P.β_lt_one.le),
      abs_of_nonneg (hr 2).1]
    have hk : (1-P.β)*mindTrace s 2 () ≤ 1 := by nlinarith [P.β_pos,(hr 2).1,(hr 2).2]
    exact (mul_le_mul_of_nonneg_left hp
      (mul_nonneg (sub_nonneg.mpr P.β_lt_one.le) (hr 2).1)).trans (by
        nlinarith [norm_nonneg (part s)])
  have hb : |P.β*mindActivity s i*(mindTrace s 2 ()-mindRelation s i 2)| ≤ 2*‖part s‖ := by
    rw [abs_mul,abs_mul,abs_of_pos P.β_pos,abs_of_nonneg (hx i).1]
    have he : P.β*mindActivity s i ≤ ‖part s‖ := by
      have h := activity_bound s i hi
      rw [abs_of_nonneg (hx i).1] at h
      nlinarith [P.β_lt_one,(hx i).1]
    have hh := mul_le_mul he hc (abs_nonneg _) (norm_nonneg _)
    nlinarith
  rw [neutral_relation,hu,zero_sub,abs_mul,abs_of_pos P.m_pos]
  have hh := (abs_add_le _ _).trans (add_le_add ha hb)
  nlinarith [P.m_pos]

/-- Old activities and the two new incoming links form a closed small
subsystem during third-content priming. Its bound is independent of the
small gain and the length of the earlier blank. -/
theorem field_bound (P : Parameters) (s : State 3) (u : Fin 3 → ℝ)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ 1) (hu : ∀ i, i ≠ 2 → u i = 0) :
    ‖part (assembledDrift (neutralData 3 P) u 0 s)‖ ≤ 5*‖part s‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  rw [Real.norm_eq_abs,part_apply]
  rcases c with ⟨i,j⟩ | (i | (iba | il))
  · by_cases hi : i = 2
    · simp [selected,hi]
    · by_cases hj : j = 2
      · subst j
        simp only [selected,hi,ne_eq,not_false_eq_true,and_self,decide_true,ite_true]
        exact (column_field_bound P s u hx hr hw i hi (hu i hi)).trans (by
          nlinarith [P.m_lt_one,norm_nonneg (part s)])
      · simp [selected,hi,hj]
  · by_cases hi : i = 2
    · simp [selected,hi]
    · simp only [selected,hi,ne_eq,not_false_eq_true,decide_true,ite_true]
      have hinputs : assembledInputs (neutralData 3 P) u 0 s=neutralInputs u s := by
        funext j
        unfold MindFormal.assembledInputs MindFormal.rawInput neutralInputs
        simp [neutralData,canonicalPresenceData,EquationInstance.drift,mind,
          CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,
          positivePartTransform,oneContentDriftData]
      have hfield : assembledDrift (neutralData 3 P) u 0 s (.inr (.inl i)) =
          normalizedTarget 1 (P.m^2) (neutralInputs u s) i-mindActivity s i := by
        change 1*(normalizedTarget 1 (P.m^2)
          (assembledInputs (neutralData 3 P) u 0 s) i-mindActivity s i) = _
        rw [one_mul,hinputs]
      rw [hfield]
      have hh := abs_sub (normalizedTarget 1 (P.m^2) (neutralInputs u s) i) (mindActivity s i)
      rw [abs_of_nonneg (show 0 ≤ normalizedTarget 1 (P.m^2) (neutralInputs u s) i from
        le_max_right _ _),abs_of_nonneg (hx i).1] at hh
      have hact := activity_bound s i hi
      rw [abs_of_nonneg (hx i).1] at hact
      linarith [target_bound P s u hx hw i hi (hu i hi),norm_nonneg (part s)]
  · simp [selected]
  · simp [selected]

end Prime
end
end MindFormal.A595Carried.Omission
