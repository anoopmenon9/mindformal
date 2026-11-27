import MindFormal.Example.A695LearningValue.PricePulsePath
import MindFormal.Run.A695LearningValue.UniformShortBox

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem slow_defect (information : Bool) {s : ℝ} (hs : 0 ≤ s)
    (u q : Fin 7 → ℝ) (x : State) :
    ‖assembledDrift (slowDrift information s) u q x-
      assembledDrift (slowDrift information 0) u q x‖ ≤
        s*‖assembledDrift (drift information) u q x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg _))).mpr
  intro c
  change |assembledDrift (slowDrift information s) u q x c-
    assembledDrift (slowDrift information 0) u q x c| ≤ _
  rw [slow_drift_coordinate,slow_drift_coordinate]
  have hb := mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (assembledDrift (drift information) u q x) c) hs
  rcases c with ij | (i | (iba | il))
  all_goals first
    | simpa [learningFactor,abs_mul,abs_of_nonneg hs] using hb
    | simpa [learningFactor] using
        mul_nonneg hs (norm_nonneg (assembledDrift (drift information) u q x))

theorem pulse_trace_bounds (information : Bool) (view : Fin 2)
    (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 pulseLength) (i : Fin 7) :
    expConv 1 (r i) (fun t ↦ if information then 0 else if i=f view then pulseLevel t else 0) t
      ∈ Icc (0 : ℝ) 1 := by
  have hc : Continuous (fun t ↦ if information then (0 : ℝ)
      else if i=f view then pulseLevel t else 0) := by
    unfold pulseLevel
    split_ifs <;> fun_prop
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) :
      (if information then (0 : ℝ) else if i=f view then pulseLevel s else 0) ∈ Icc (0 : ℝ) 1 := by
    have hh := pulseLevel_bounds ⟨hs.1,hs.2.trans ht.2⟩
    split_ifs <;> constructor <;> linarith [hh.1,hh.2]
  have hh := expConv_bounds (ν := (1:ℝ)) (x₀ := r i) (M := 1) (by norm_num)
    ht.1 (hr i).1 (hc.intervalIntegrable 0 t) (fun s hs ↦ (hb s hs).1)
      (fun s hs ↦ (hb s hs).2)
  exact ⟨hh.1,hh.2.trans (max_le (hr i).2 le_rfl)⟩

theorem limitingRow_bound (priced : Bool) (i j : Fin 7) : |limitingRow priced i j| ≤ 1 := by
  cases priced <;> fin_cases i <;> fin_cases j
  all_goals norm_num [limitingRow,activeContent,groupSize,PriceRows.equilibrium]

theorem pulseState_norm (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (hv : ∀ b, |v b| ≤ 1)
    (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 pulseLength) :
    ‖pulseState information priced view v r t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,u⟩ | ⟨i,l⟩))
  · change |if information then (0 : ℝ) else limitingRow priced i j| ≤ 1
    split_ifs
    · norm_num
    · exact limitingRow_bound priced i j
  · have hz := pulseLevel_bounds ht
    change |if information then (0 : ℝ) else if i=f view then pulseLevel t else 0| ≤ 1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hz.1,hz.2]
  · change |if i=hub then v b else 0| ≤ 1
    split_ifs
    · exact hv b
    · norm_num
  · change |expConv 1 (r i)
      (fun t ↦ if information then (0 : ℝ) else if i=f view then pulseLevel t else 0) t| ≤ 1
    exact abs_le.mpr ⟨by linarith [(pulse_trace_bounds information view r hr ht i).1],
      (pulse_trace_bounds information view r hr ht i).2⟩

set_option maxHeartbeats 1000000 in
-- Elaborating the complete seven-content drift requires the larger local budget.
theorem pulse_required_zero (information priced : Bool) (view : Fin 2)
    (v : Fin 2 → ℝ) (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (t : HorizonTime pulseLength) :
    (pulsePath information priced view 0 v r hr).requiredDriver
      (slow_regular_real information 0) t=0 := by
  let R := pulsePath information priced view 0 v r hr
  let F := learningForcing (slowDrift information 0) pulseLength_positive.le R.input R.mode R.path
  have hi := (R.forcing_integrable (slow_regular_real information 0)).mono_set
    (by
      change uIcc 0 (t:ℝ) ⊆ uIcc 0 pulseLength
      rw [uIcc_of_le t.property.1,uIcc_of_le pulseLength_positive.le]
      exact Icc_subset_Icc_right t.property.2)
  have he (s : ℝ) (hs : s ∈ Icc 0 (t:ℝ)) :
      F s=assembledDrift (slowDrift information 0) (pulseReceived information priced view s)
        (heldMode none) (pulseState information priced view v r s) := by
    change assembledDrift _ _ _ (R.path.IccExtend pulseLength_positive.le s)=_
    rw [show R.path.IccExtend pulseLength_positive.le s=R.path
      ⟨s,hs.1,hs.2.trans t.property.2⟩ from
        Set.IccExtend_val pulseLength_positive.le R.path
          (⟨s,hs.1,hs.2.trans t.property.2⟩ : HorizonTime pulseLength)]
    rfl
  have hd (s : ℝ) (hs : s ∈ uIcc 0 (t:ℝ)) :
      HasDerivAt (pulseState information priced view v r) (F s) s := by
    rw [uIcc_of_le t.property.1] at hs
    rw [he s hs]
    exact pulseState_derivative information priced view v r ⟨hs.1,hs.2.trans t.property.2⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  change pulseState information priced view v r t-pulseState information priced view v r 0-
    ∫ s in (0 : ℝ)..(t:ℝ),F s=0
  rw [hh,sub_self]

theorem pulse_required_bound (information priced : Bool) (view : Fin 2)
    {s : ℝ} (hs : 0 ≤ s) (v : Fin 2 → ℝ) (hv : ∀ b, |v b| ≤ 1)
    (r : Fin 7 → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (t : HorizonTime pulseLength) :
    ‖(pulsePath information priced view s v r hr).requiredDriver
      (slow_regular_real information s) t‖ ≤
      s*fullBoxDriftBound (drift information) (regular information) 20 1*pulseLength := by
  let R := pulsePath information priced view s v r hr
  let Z := pulsePath information priced view 0 v r hr
  let Fs := learningForcing (slowDrift information s) pulseLength_positive.le R.input R.mode R.path
  let Fz := learningForcing (slowDrift information 0) pulseLength_positive.le Z.input Z.mode Z.path
  have his := (R.forcing_integrable (slow_regular_real information s)).mono_set
    (by
      change uIcc 0 (t:ℝ) ⊆ uIcc 0 pulseLength
      rw [uIcc_of_le t.property.1,uIcc_of_le pulseLength_positive.le]
      exact Icc_subset_Icc_right t.property.2)
  have hiz := (Z.forcing_integrable (slow_regular_real information 0)).mono_set
    (by
      change uIcc 0 (t:ℝ) ⊆ uIcc 0 pulseLength
      rw [uIcc_of_le t.property.1,uIcc_of_le pulseLength_positive.le]
      exact Icc_subset_Icc_right t.property.2)
  have he : R.requiredDriver (slow_regular_real information s) t =
      -∫ z in (0 : ℝ)..(t:ℝ),Fs z-Fz z := by
    have hz := pulse_required_zero information priced view v r hr t
    change R.path t-R.start.val-∫ z in (0 : ℝ)..(t:ℝ),Fs z=_
    change Z.path t-Z.start.val-∫ z in (0 : ℝ)..(t:ℝ),Fz z=0 at hz
    rw [intervalIntegral.integral_sub his hiz]
    change R.path t-R.start.val-∫ z in (0 : ℝ)..(t:ℝ),Fz z=0 at hz
    rw [sub_eq_zero.mp hz]
    abel
  rw [he,norm_neg]
  let M := fullBoxDriftBound (drift information) (regular information) 20 1
  have hM : 0 ≤ M := fullBoxDriftBound_nonneg _ _ (by norm_num) (by norm_num)
  have hb (z : ℝ) (hz : z ∈ uIoc 0 (t:ℝ)) : ‖Fs z-Fz z‖ ≤ s*M := by
    rw [uIoc_of_le t.property.1] at hz
    let a : HorizonTime pulseLength := ⟨z,hz.1.le,hz.2.trans t.property.2⟩
    have hrz : R.path.IccExtend pulseLength_positive.le z=R.path a := Set.IccExtend_val _ R.path a
    have hzz : Z.path.IccExtend pulseLength_positive.le z=Z.path a := Set.IccExtend_val _ Z.path a
    dsimp only [Fs,Fz,learningForcing]
    rw [hrz,hzz]
    exact (slow_defect information hs _ _ _).trans (mul_le_mul_of_nonneg_left
      (physicalDrift_box_bound (drift information) (regular information)
        (by norm_num : (0 : ℝ)≤20) (by norm_num : (0 : ℝ)≤1)
        (pulseReceived information priced view z) (heldMode none) (R.path a)
        ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤20)).mpr (fun i ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (pulseReceived_bounds information priced view z i).1]
          exact (pulseReceived_bounds information priced view z i).2))
        (by change ‖(0 : Fin 7 → ℝ)‖ ≤ 1; norm_num)
        (pulseState_norm information priced view v hv r hr a.property)
        (fun i ↦ (pulseReceived_bounds information priced view z i).1)
        (by intros; simp [heldMode]) (R.physical a).2) hs)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.1),sub_zero]
    exact mul_le_mul_of_nonneg_left t.property.2 (mul_nonneg hs hM))

end
end MindFormal.A695LearningValue.Price
