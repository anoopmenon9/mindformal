import MindFormal.Example.A695LearningValue.FormationPrimitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Formation
noncomputable section
open Set MeasureTheory AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def activity (t : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then (smoothPulse 3 t + smoothPulse 4 t)/10
  else if i=1 then (smoothPulse 3 t + smoothPulse 5 t)/10
  else if i=2 then smoothPulse 6 t/10 else 2

theorem activity_smooth (i : Fin 4) : ContDiff ℝ 1 (fun t ↦ activity t i) := by
  unfold activity
  split_ifs
  · exact ((smoothPulse_contDiff 3).add (smoothPulse_contDiff 4)).div_const 10
  · exact ((smoothPulse_contDiff 3).add (smoothPulse_contDiff 5)).div_const 10
  · exact (smoothPulse_contDiff 6).div_const 10
  · exact contDiff_const

theorem activity_bounds (t : ℝ) (i : Fin 4) :
    0 ≤ activity t i ∧ activity t i ≤ if i=3 then 2 else 1 / 5 := by
  have h3 := smoothPulse_bounds 3 t
  have h4 := smoothPulse_bounds 4 t
  have h5 := smoothPulse_bounds 5 t
  have h6 := smoothPulse_bounds 6 t
  fin_cases i <;> norm_num [activity] <;> constructor <;> linarith [h3.1,h3.2,h4.1,h4.2,
    h5.1,h5.2,h6.1,h6.2]

def link (i j : Fin 4) : ℝ :=
  if i=2 ∧ (j=0 ∨ j=1) then 1 else if (i=0 ∨ i=1) ∧ j=2 then 2 else 0

theorem link_bounds (i j : Fin 4) : link i j ∈ Icc (0 : ℝ) 2 := by
  unfold link
  split_ifs <;> norm_num

/-- Complete smooth paths for the two support tubes. The noisy paths
can follow either one; neither is installed as a learned bank or activity. -/
def state (pass : Bool) (t : ℝ) : State
  | .inl (i,j) => (if pass then link i j else 0) * Real.smoothTransition t
  | .inr (.inl i) => activity t i
  | .inr (.inr (.inl (_,b,_))) =>
      Real.smoothTransition t * (if b=0 then 1 / 10 else 1 / 5)
  | .inr (.inr (.inr (i,_))) =>
      if i=3 then 2 else expConv 1 0 (fun s ↦ activity s i) t

theorem state_smooth (pass : Bool) (c : Coord) :
    ContDiff ℝ 1 (fun t ↦ state pass t c) := by
  rcases c with ij | (i | (⟨i,b,u⟩ | ⟨i,l⟩))
  · exact contDiff_const.mul Real.smoothTransition.contDiff
  · exact activity_smooth i
  · exact Real.smoothTransition.contDiff.mul contDiff_const
  · change ContDiff ℝ 1 (fun t ↦ if i=3 then (2 : ℝ) else expConv 1 0 _ t)
    split_ifs
    · exact contDiff_const
    · exact expConv_contDiff_one (activity_smooth i).continuous 1 0

theorem activity_zero : activity 0 = fun i ↦ if i=3 then 2 else 0 := by
  have hp (a : ℝ) (ha : 1 / 4 ≤ a) : smoothPulse a 0 = 0 :=
    smoothPulse_left (by linarith)
  funext i
  fin_cases i <;> norm_num [activity,hp 3 (by norm_num),hp 4 (by norm_num),
    hp 5 (by norm_num),hp 6 (by norm_num)]

theorem state_zero (pass : Bool) : state pass 0 = startState := by
  funext c
  rcases c with ij | (i | (iba | il))
  · simp [state,startState]
  · exact congrFun activity_zero i
  · simp [state,startState]
  · simp [state,startState,expConv_zero]

theorem trace_bounds {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) :
    0 ≤ mindTrace (state true t) i () ∧
      mindTrace (state true t) i () ≤ if i=3 then 2 else 1 / 5 := by
  by_cases hi : i=3
  · simp [mindTrace,state,hi]
  have hb := expConv_bounds (ν := (1 : ℝ)) (x₀ := 0) (M := 1 / 5)
    (by norm_num) ht le_rfl ((activity_smooth i).continuous.intervalIntegrable 0 t)
    (fun s _ ↦ (activity_bounds s i).1) (fun s _ ↦ by
      simpa only [hi,ite_false] using (activity_bounds s i).2)
  simpa only [mindTrace,state,hi,ite_false,max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 5)]
    using hb

theorem state_physical (pass : Bool) {t : ℝ} (ht : 0 ≤ t) :
    PhysicalMindState (state pass t) := by
  refine ⟨fun i ↦ (activity_bounds t i).1,fun i l ↦ ?_⟩
  change 0 ≤ if i=3 then (2 : ℝ) else expConv 1 0 (fun s ↦ activity s i) t
  exact (trace_bounds ht i).1

theorem state_bound (pass : Bool) {t : ℝ} (ht : 0 ≤ t) : ‖state pass t‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro c
  have hs0 := Real.smoothTransition.nonneg t
  have hs1 := Real.smoothTransition.le_one t
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,u⟩ | ⟨i,l⟩))
  · have hl := link_bounds i j
    cases pass <;> simp only [state,Bool.false_eq_true,ite_false,zero_mul,norm_zero,
      ite_true,Real.norm_eq_abs]
    · norm_num
    · rw [abs_of_nonneg (mul_nonneg hl.1 hs0)]
      nlinarith [hl.2,mul_le_mul_of_nonneg_left hs1 hl.1]
  · have ha := activity_bounds t i
    change |activity t i| ≤ 2
    rw [abs_of_nonneg ha.1]
    exact ha.2.trans (by split_ifs <;> norm_num)
  · change |Real.smoothTransition t * (if b=0 then (1 / 10 : ℝ) else 1 / 5)| ≤ 2
    split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> nlinarith
  · have hr := trace_bounds ht i
    change 0 ≤ (if i=3 then (2 : ℝ) else expConv 1 0 (fun s ↦ activity s i) t) ∧
      (if i=3 then (2 : ℝ) else expConv 1 0 (fun s ↦ activity s i) t) ≤ _ at hr
    change |if i=3 then (2 : ℝ) else expConv 1 0 (fun s ↦ activity s i) t| ≤ 2
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans (by split_ifs <;> norm_num)

theorem state_trace_derivative (pass : Bool) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s ↦ mindTrace (state pass s) i ())
      (mindActivity (state pass t) i - mindTrace (state pass t) i ()) t := by
  by_cases hi : i=3
  · simpa [mindTrace,mindActivity,state,activity,hi] using hasDerivAt_const t (2 : ℝ)
  · simpa only [mindTrace,mindActivity,state,hi,ite_false,one_mul] using
      expConv_hasDerivAt_continuous (activity_smooth i).continuous 1 0 t

end
end MindFormal.A695LearningValue.Formation
