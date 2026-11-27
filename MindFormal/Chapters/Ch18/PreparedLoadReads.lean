import MindFormal.Chapters.Ch18.PreparedLoadCore
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.PreparedLoad
noncomputable section
open Set MeasureTheory ReadWitness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- Strict awareness margins for every compared port and every pool. -/
theorem awareness_of_enclosure (a : Fin 5) (i : Fin 2) {x : ℝ}
    (hx : |x - (comparison G hG a).reference (Fin.castLE (by omega) i) 3| ≤ error) :
    ((1/5 : ℝ) ≤ x ↔ if i = 0 then a.val < 4 else a.val < 2) := by
  let j : Fin 4 := Fin.castLE (by omega) i
  have ha := abs_le.mp hx
  rw [reference G hG a (by norm_num)] at ha
  have hT := target_nonneg a j
  have hd := LoadRegions.example_decay.2
  have hp := Real.exp_pos (-3)
  have hc := awareness_checked a i
  have hj : (j = 0) ↔ (i = 0) := by fin_cases i <;> decide
  change (if (if j = 0 then a.val < 4 else a.val < 2) then _ else _) at hc
  simp only [hj] at hc
  by_cases h : if i = 0 then a.val < 4 else a.val < 2
  · have hm : (1/5 : ℚ) + 1/10000 <
        (19/20)*targetQ (1/10) (1/10) (input a) j := by
      simpa only [h,ite_true] using hc
    have hm' : ((1/5 + 1/10000 : ℚ) : ℝ) <
        ((19/20*targetQ (1/10) (1/10) (input a) j : ℚ) : ℝ) := Rat.cast_lt.mpr hm
    push_cast at hm'
    exact iff_of_true (by unfold error at ha; dsimp [j] at hT hm'; nlinarith [ha.1]) h
  · have hm : targetQ (1/10) (1/10) (input a) j + 1/10000 < (1/5 : ℚ) := by
      simpa only [h,ite_false] using hc
    have hm' : ((targetQ (1/10) (1/10) (input a) j + 1/10000 : ℚ) : ℝ) <
        ((1/5 : ℚ) : ℝ) := Rat.cast_lt.mpr hm
    push_cast at hm'
    exact iff_of_false (by unfold error at ha; dsimp [j] at hT hm'; nlinarith [ha.2]) h

/-- The predeclared diffuse unit is positive and leaves ample tolerance
for the uniform activity error, including the two-atom total. -/
theorem unit_bounds : (3/5 : ℝ) < unit ∧ error/unit < 1/1000 ∧ 2*error/unit < tolerance := by
  have hd := LoadRegions.example_decay.2
  have hu : (3/5 : ℝ) < unit := by unfold unit; linarith
  have hp : 0 < unit := lt_trans (by norm_num) hu
  refine ⟨hu,?_,?_⟩
  · rw [div_lt_iff₀ hp]
    unfold error
    linarith
  · rw [div_lt_iff₀ hp]
    unfold error tolerance
    linarith

/-- The fixed unit cancels the same finite rise at every load; it is never
refitted. These values are comparison reads, not exact actual probabilities. -/
theorem reference_scaled (a : Fin 5) (i : Fin 4) :
    (comparison G hG a).reference i 3 / unit =
      ((3/2 * targetQ (1/10) (1/10) (input a) i : ℚ) : ℝ) := by
  rw [reference G hG a (by norm_num)]
  have hh : 1 - Real.exp (-3) ≠ 0 := by linarith [LoadRegions.example_decay.2]
  unfold unit
  push_cast
  field_simp

/-- At pool three both frequencies and their total lie inside the fixed
tolerance on the same activity event. The proof uses L28a's carried margins. -/
theorem calibrated_of_enclosure (x : Fin 4 → ℝ)
    (hx : ∀ i, |x i - (comparison G hG 0).reference i 3| ≤ error) :
    (∀ i : Fin 2, |x (Fin.castLE (by omega) i) / unit - (frequency i : ℝ)| ≤ tolerance) ∧
    |(x 0 + x 1)/unit - 1| ≤ tolerance := by
  have hχ : 0 < unit := lt_trans (by norm_num) unit_bounds.1
  have hquot (i : Fin 4) : |x i/unit - (comparison G hG 0).reference i 3/unit| ≤ error/unit := by
    exact Judgment.read_of_enclosure hχ (hx i)
  have href (i : Fin 2) :
      (comparison G hG 0).reference (Fin.castLE (by omega) i) 3 / unit = (frequency i : ℝ) := by
    rw [reference_scaled,calibration_checked.1 i]
  constructor
  · intro i
    have hm := FourReads.contrast_tolerance_of_error (p := (frequency i : ℝ))
      (ε := tolerance) (hquot (Fin.castLE (by omega) i))
    apply hm.1
    rw [href]
    norm_num only [sub_self,abs_zero,zero_add]
    exact unit_bounds.2.1.le.trans (by norm_num [tolerance])
  · have hs := finite_contrast_error (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun i ↦ x (Fin.castLE (by omega) i)/unit)
      (fun i ↦ (comparison G hG 0).reference (Fin.castLE (by omega) i) 3/unit)
      (fun _ ↦ error/unit) (fun i ↦ hquot (Fin.castLE (by omega) i))
    simp_rw [href] at hs
    norm_num [Fin.sum_univ_succ,frequency] at hs
    have hm := FourReads.contrast_tolerance_of_error (p := (1 : ℝ)) (ε := tolerance) hs
    have hbill : 2*(error/unit) < tolerance := by
      simpa only [mul_div_assoc] using unit_bounds.2.2
    have hsum := hm.1 (by norm_num only [sub_self,abs_zero,zero_add]; exact hbill.le)
    simpa only [add_div] using hsum

/-- At the next pool the same unit fails both a coordinate tolerance and
the atom-total tolerance. No exact probability or mean-path claim is made. -/
theorem uncalibrated_of_enclosure (x : Fin 4 → ℝ)
    (hx : ∀ i, |x i - (comparison G hG 1).reference i 3| ≤ error) :
    tolerance < |x 0/unit - (frequency 0 : ℝ)| ∧
    tolerance < |(x 0 + x 1)/unit - 1| := by
  have hχ : 0 < unit := lt_trans (by norm_num) unit_bounds.1
  have hquot (i : Fin 4) : |x i/unit - (comparison G hG 1).reference i 3/unit| ≤ error/unit := by
    exact Judgment.read_of_enclosure hχ (hx i)
  have hgap : ((1/50 : ℚ) : ℝ) <
      ((frequency 0 - (3/2)*targetQ (1/10) (1/10) (input 1) 0 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr calibration_checked.2.1
  have htotal : ((1/25 : ℚ) : ℝ) <
      ((1 - (3/2)*(targetQ (1/10) (1/10) (input 1) 0 +
        targetQ (1/10) (1/10) (input 1) 1) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr calibration_checked.2.2
  push_cast at hgap htotal
  constructor
  · apply (FourReads.contrast_tolerance_of_error (p := (frequency 0 : ℝ))
      (ε := tolerance) (hquot 0)).2
    rw [reference_scaled,abs_of_neg (by push_cast; linarith)]
    unfold tolerance
    push_cast
    linarith [unit_bounds.2.1]
  · have hs := finite_contrast_error (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun i ↦ x (Fin.castLE (by omega) i)/unit)
      (fun i ↦ (comparison G hG 1).reference (Fin.castLE (by omega) i) 3/unit)
      (fun _ ↦ error/unit) (fun i ↦ hquot (Fin.castLE (by omega) i))
    norm_num [Fin.sum_univ_succ] at hs
    have hm := FourReads.contrast_tolerance_of_error (p := (1 : ℝ)) (ε := tolerance) hs
    have hsum := hm.2 (by
      rw [reference_scaled,reference_scaled]
      rw [abs_of_neg (by push_cast; linarith)]
      unfold tolerance
      push_cast
      linarith [unit_bounds.2.1])
    simpa only [add_div] using hsum

end
end MindFormal.PreparedLoad
