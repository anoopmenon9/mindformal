import MindFormal.Tools.Saturation
set_option linter.style.header false

/-! The MS1.4/MS5 pulse family. The single denominator contains both
value elements, as in the source; its value multiplier is bounded globally. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

def valueSize (v : Values) : ℝ := (v 0 ()) ^ 2 + (v 1 ()) ^ 2
def salience (v : Values) : ℝ := valueSize v / (1 + valueSize v)
def drive (strength u q : ℝ) (v : Values) : ℝ :=
  (u + strength * q) * (1 + salience v)

theorem salience_bounds (v : Values) : 0 ≤ salience v ∧ salience v < 1 :=
  Saturation.ratio_bounds (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem salience_mono (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) :
    salience v ≤ salience w := by
  apply Saturation.ratio_strictMono.monotoneOn
    (show 0 ≤ valueSize v from add_nonneg (sq_nonneg _) (sq_nonneg _))
    (show 0 ≤ valueSize w from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h0 := h 0 ()
  have h1 := h 1 ()
  dsimp only [valueSize]
  nlinarith [sq_abs (v 0 ()), sq_abs (w 0 ()),
    sq_abs (v 1 ()), sq_abs (w 1 ()), abs_nonneg (v 0 ()),
    abs_nonneg (v 1 ()), abs_nonneg (w 0 ()), abs_nonneg (w 1 ())]

theorem salience_smooth : ContDiff ℝ ⊤ salience := by
  unfold salience valueSize
  fun_prop (disch := intro v; exact ne_of_gt (by positivity :
    0 < 1 + ((v 0 ()) ^ 2 + (v 1 ()) ^ 2)))

theorem drive_joint (strength : ℝ) : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive strength z.1 z.2.1 z.2.2) := by
  have h : ContDiff ℝ 1
      (fun z : ℝ × ℝ × Values ↦ drive strength z.1 z.2.1 z.2.2) := by
    have hv : ContDiff ℝ 1 (fun z : ℝ × ℝ × Values ↦ salience z.2.2) :=
      (salience_smooth.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)
    exact (contDiff_fst.add (contDiff_const.mul
      (contDiff_fst.comp contDiff_snd))).mul (contDiff_const.add hv)
  exact h.locallyLipschitz

theorem drive_branch (strength q : ℝ) : LocallyLipschitz
    (fun z : ℝ × Values ↦ drive strength z.1 q z.2) := by
  exact (drive_joint strength).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_bounds {strength u q : ℝ} (hs : 0 ≤ strength) (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    0 ≤ drive strength u q v ∧ drive strength u q v ≤ 2 * (u + strength) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hv := salience_bounds v
  have ha : 0 ≤ u + strength * q := add_nonneg hu (mul_nonneg hs hq'.1)
  have hb : u + strength * q ≤ u + strength := by nlinarith
  refine ⟨mul_nonneg ha (by linarith), ?_⟩
  dsimp only [drive]
  nlinarith [mul_le_mul hb (show 1 + salience v ≤ 2 by linarith)
    (by linarith : 0 ≤ 1 + salience v) (by positivity : 0 ≤ u + strength)]

theorem drive_input_mono (strength q : ℝ) (v : Values) :
    Monotone (fun u ↦ drive strength u q v) := by
  intro u w huw
  exact mul_le_mul_of_nonneg_right (add_le_add huw le_rfl)
    (by linarith [(salience_bounds v).1])

theorem drive_focus {strength : ℝ} (hs : 0 < strength) (u : ℝ) (v : Values) :
    drive strength u 0 v < drive strength u 1 v := by
  unfold drive
  apply mul_lt_mul_of_pos_right _ (by linarith [(salience_bounds v).1])
  simpa using hs

theorem drive_magnitude {strength u q : ℝ} (hs : 0 ≤ strength) (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) :
    drive strength u q v ≤ drive strength u q w := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (salience_mono v w h))
    (add_nonneg hu (mul_nonneg hs hq0))

theorem drive_zero (strength : ℝ) (v : Values) : drive strength 0 0 v = 0 := by
  simp [drive]

theorem drive_unfocused (a b u : ℝ) (v : Values) : drive a u 0 v = drive b u 0 v := by
  simp [drive]

theorem drive_increment (a b u : ℝ) (v : Values) :
    drive b u 1 v - drive a u 1 v = (b - a) * (1 + salience v) := by
  simp only [drive, mul_one]
  ring

end
end MindFormal.A640ImaginedGoal
