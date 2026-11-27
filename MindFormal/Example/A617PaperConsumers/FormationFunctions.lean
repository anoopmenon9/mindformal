import MindFormal.Example.PageFunctions

set_option linter.style.header false

/-! The exact drive and surprise gain of 06.26, including both signed value kinds. -/
namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

def totalMagnitude (v : Values) : ℝ := |v 0 ()| + |v 1 ()|
def valueEffect (v : Values) : ℝ := Saturation.ratio (totalMagnitude v) / 100
def drive (u q : ℝ) (v : Values) : ℝ :=
  u + q / 100 + (Saturation.ratio u + q / 100) * valueEffect v
def gain (ε : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  (1 + ε * Saturation.ratio (z () 0 + z () 1)) / 100

theorem value_effect_bounds (v : Values) : 0 ≤ valueEffect v ∧ valueEffect v < 1 / 100 := by
  have h := Saturation.ratio_bounds (add_nonneg (abs_nonneg (v 0 ()))
    (abs_nonneg (v 1 ())))
  dsimp [valueEffect, totalMagnitude]
  constructor <;> linarith

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
    (v : Values) : u ≤ drive u q v ∧ drive u q v ≤ u + 201 / 10000 := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hr := Saturation.ratio_bounds hu
  have hv := value_effect_bounds v
  have hp : 0 ≤ Saturation.ratio u + q / 100 := by linarith
  have hprod := mul_le_mul (show Saturation.ratio u + q / 100 ≤ 101 / 100 by linarith)
    hv.2.le hv.1 (by norm_num : (0 : ℝ) ≤ 101 / 100)
  dsimp [drive]
  constructor
  · nlinarith [mul_nonneg hp hv.1]
  · nlinarith

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro u hu w hw huw
  have h := mul_le_mul_of_nonneg_right
    (Saturation.ratio_strictMono.monotoneOn hu hw huw) (value_effect_bounds v).1
  dsimp [drive]
  linarith

theorem drive_attended (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  dsimp [drive]
  linarith [(value_effect_bounds v).1]

theorem drive_magnitude_mono {u q : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) {v w : Values}
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hq' : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hsum := add_le_add (h 0 ()) (h 1 ())
  have he := Saturation.ratio_strictMono.monotoneOn
    (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ())))
    (add_nonneg (abs_nonneg (w 0 ())) (abs_nonneg (w 1 ()))) hsum
  have hc : 0 ≤ Saturation.ratio u + q / 100 := by
    have := (Saturation.ratio_bounds hu).1
    positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
    dsimp [valueEffect, totalMagnitude]
    linarith) hc)

private theorem ratio_extension : LocallyLipschitz
    (fun x : ℝ ↦ Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun x ↦ ne_of_gt (by positivity)))

theorem value_effect_regular : LocallyLipschitz valueEffect := by
  have hv (b : Fin 2) : LocallyLipschitz (fun v : Values ↦ |v b ()|) := by
    have he₀ : LipschitzWith 1 (fun v : Values ↦ v b) := LipschitzWith.eval b
    have he₁ : LipschitzWith 1 (fun v : Unit → ℝ ↦ v ()) := LipschitzWith.eval ()
    have he : LipschitzWith 1 (fun v : Values ↦ v b ()) := by
      simpa only [one_mul, Function.comp_def] using he₁.comp he₀
    have ha : LipschitzWith 1 (fun x : ℝ ↦ |x|) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        abs_abs_sub_abs_le_abs_sub x y
    exact (ha.comp he).locallyLipschitz
  have h := ratio_extension.comp ((hv 0).add (hv 1))
  have he : (fun v : Values ↦ Saturation.ratio (max (|v 0 ()| + |v 1 ()|) 0)) =
      fun v ↦ Saturation.ratio (totalMagnitude v) := by
    funext v
    rw [max_eq_left (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ())))]
    rfl
  change LocallyLipschitz (fun v : Values ↦
    Saturation.ratio (max (|v 0 ()| + |v 1 ()|) 0)) at h
  rw [he] at h
  exact localLipschitz_real_mul h (LocallyLipschitz.const ((100 : ℝ)⁻¹))

def driveExtension (z : ℝ × ℝ × Values) : ℝ :=
  z.1 + z.2.1 / 100 +
    (Saturation.ratio (max z.1 0) + z.2.1 / 100) * valueEffect z.2.2

theorem drive_extension_regular : LocallyLipschitz driveExtension := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1 / 100) :=
    localLipschitz_real_mul
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
      (LocallyLipschitz.const ((100 : ℝ)⁻¹))
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ valueEffect z.2.2) :=
    value_effect_regular.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  exact (hu.add hq).add (localLipschitz_real_mul ((ratio_extension.comp hu).add hq) hv)

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1, he hy.1]
  exact hK.dist_le_mul x hx y hy

theorem drive_regular : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0, 1} : Set ℝ)} := by
  apply balls_of_extension drive_extension_regular
  intro z hz
  simp only [drive, driveExtension, max_eq_left hz.1]

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  apply balls_of_extension (drive_extension_regular.comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)))
  intro z hz
  simp only [drive, driveExtension, Function.comp_def, max_eq_left (show 0 ≤ z.1 from hz)]

theorem gain_bounds {ε : ℝ} (hε : 0 ≤ ε) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    1 / 100 ≤ gain ε z ∧ gain ε z ≤ (1 + ε) / 100 := by
  have h := Saturation.ratio_bounds (add_nonneg (hz () 0) (hz () 1))
  dsimp [gain]
  constructor <;> nlinarith [mul_nonneg hε h.1, mul_le_mul_of_nonneg_left h.2.le hε]

theorem gain_mono {ε : ℝ} (hε : 0 ≤ ε) : MonotoneOn (gain ε) {z | 0 ≤ z} := by
  intro v hv w hw h
  have hr := Saturation.ratio_strictMono.monotoneOn
    (add_nonneg (hv () 0) (hv () 1)) (add_nonneg (hw () 0) (hw () 1))
    (add_le_add (h () 0) (h () 1))
  dsimp [gain]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hr hε)) (by norm_num)

theorem gain_regular (ε : ℝ) : LipschitzOnBalls (gain ε) {z | 0 ≤ z} := by
  have hz : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ z () 0 + z () 1) :=
    ((LipschitzWith.eval 0).comp (LipschitzWith.eval ())).locallyLipschitz.add
      ((LipschitzWith.eval 1).comp (LipschitzWith.eval ())).locallyLipschitz
  apply balls_of_extension (localLipschitz_real_mul
    ((LocallyLipschitz.const 1).add (localLipschitz_real_mul
      (LocallyLipschitz.const ε) (ratio_extension.comp hz)))
    (LocallyLipschitz.const ((100 : ℝ)⁻¹)))
  intro z hz
  simp only [gain, Function.comp_def, max_eq_left (add_nonneg (hz () 0) (hz () 1)),
    div_eq_mul_inv]

end
end MindFormal.A617PaperConsumers.Formation
