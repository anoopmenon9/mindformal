import MindFormal.Example.A695LearningValue.PriceTrainingSeed

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def queryTrace (information priced : Bool) (view : Fin 2) (i : Fin 7) : ℝ :=
  expConv 1 (trainingTrace priced i)
    (fun t ↦ if information then 0 else if i=f view then pulseLevel t else 0) pulseLength

def queryCenter (information priced : Bool) (view : Fin 2) : State :=
  withTrace (center information priced view) (queryTrace information priced view)

theorem queryTrace_bounds (information priced : Bool) (view : Fin 2) (i : Fin 7) :
    queryTrace information priced view i ∈ Icc (0:ℝ) 1 :=
  pulse_trace_bounds information view (trainingTrace priced) (trainingTrace_bounds priced)
    ⟨pulseLength_positive.le,le_rfl⟩ i

theorem queryCenter_physical (information priced : Bool) (view : Fin 2) :
    PhysicalMindState (queryCenter information priced view) := by
  refine ⟨?_,fun i l ↦ (queryTrace_bounds information priced view i).1⟩
  intro i
  change 0 ≤ queryActivity information view i
  unfold queryActivity
  split_ifs <;> norm_num

theorem queryCenter_norm (information priced : Bool) (view : Fin 2) :
    ‖queryCenter information priced view‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro c
  rcases c with ⟨i,j⟩ | (i | (iba | ⟨i,l⟩))
  · change |if information then (0:ℝ) else limitingRow priced i j| ≤ 1
    split_ifs
    · norm_num
    · exact limitingRow_bound priced i j
  · change |queryActivity information view i| ≤ 1
    unfold queryActivity
    split_ifs <;> norm_num
  · norm_num [queryCenter,withTrace,center]
  · change |queryTrace information priced view i| ≤ 1
    exact abs_le.mpr ⟨by linarith [(queryTrace_bounds information priced view i).1],
      (queryTrace_bounds information priced view i).2⟩

theorem pulse_endpoint_distance (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) {b : ℝ} (hb : 0 ≤ b) (hv : ∀ j, |v j| ≤ b) :
    ‖pulseState information priced view v (trainingTrace priced) pulseLength-
      queryCenter information priced view‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro c
  rcases c with ij | (i | (⟨i,j,u⟩ | il))
  · simpa [pulseState,queryCenter,withTrace,center] using hb
  · simpa [pulseState,queryCenter,withTrace,center,queryActivity,pulseLevel_final] using hb
  · change |(if i=hub then v j else 0)-(0:ℝ)| ≤ b
    split_ifs
    · simpa using hv j
    · simpa using hb
  · simpa [pulseState,queryCenter,withTrace,queryTrace] using hb

theorem uniform_query_margin (information : Bool) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ priced view, ∀ z : State,
      ‖z-queryCenter information priced view‖ < C → ∀ i : Fin 3,
      if winner information priced view=some i then
        1/4000 < target information (queryInput information priced view) z (concept i)
      else target information (queryInput information priced view) z (concept i)=0 := by
  obtain ⟨a,ha,hma⟩ := margin_box information false 0 (queryTrace information false 0)
  obtain ⟨b,hb,hmb⟩ := margin_box information false 1 (queryTrace information false 1)
  obtain ⟨c,hc,hmc⟩ := margin_box information true 0 (queryTrace information true 0)
  obtain ⟨d,hd,hmd⟩ := margin_box information true 1 (queryTrace information true 1)
  let C := min 1 (min a (min b (min c d)))
  have hp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hp,min_le_left _ _,?_⟩
  have hCa : C ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hCb : C ≤ b := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hCc : C ≤ c := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCd : C ≤ d := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro priced view z hz
  cases priced <;> fin_cases view
  · exact hma z (hz.trans_le hCa)
  · exact hmb z (hz.trans_le hCb)
  · exact hmc z (hz.trans_le hCc)
  · exact hmd z (hz.trans_le hCd)

theorem slow_norm_bound (information : Bool) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (u q : Fin 7 → ℝ) (z : State) :
    ‖assembledDrift (slowDrift information s) u q z‖ ≤
      ‖assembledDrift (drift information) u q z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro c
  rw [show assembledDrift (slowDrift information s) u q z c=
    learningFactor s c*assembledDrift (drift information) u q z c from
      slow_drift_coordinate information s u q z c]
  have hc : |learningFactor s c| ≤ 1 := by
    rcases c with ij | (i | (iba | il)) <;> simp [learningFactor,abs_of_nonneg hs,hs1]
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
    (by simpa using norm_le_pi_norm (assembledDrift (drift information) u q z) c)

end
end MindFormal.A695LearningValue.Price
