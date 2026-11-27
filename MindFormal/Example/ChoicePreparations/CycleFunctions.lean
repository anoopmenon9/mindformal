import MindFormal.Example.PageFunctions

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Cycle
noncomputable section
open Set

abbrev Values := Fin 2 → Unit → ℝ

/-- Both signed value magnitudes enter the shared completion's drive. -/
def mass (v : Values) : ℝ := |v 0 ()| + |v 1 ()|

theorem mass_nonneg (v : Values) : 0 ≤ mass v := add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The positive-part extension only specifies off-domain negative input.
On the physical domain this is precisely 02.1's printed D. -/
def drive (u q : ℝ) (v : Values) : ℝ :=
  u + q/100 + (Saturation.ratio (max u 0) + q/100) * Saturation.ratio (mass v)/100

theorem drive_source {u : ℝ} (hu : 0 ≤ u) (q : ℝ) (v : Values) :
    drive u q v = u + q/100 + (u/(1+u) + q/100) * mass v/(100*(1+mass v)) := by
  unfold drive Saturation.ratio
  rw [max_eq_left hu]
  have hv : 1 + mass v ≠ 0 := by have := mass_nonneg v; linarith
  have hu' : 1 + u ≠ 0 := by linarith
  field_simp

theorem ratio_extension_regular : LocallyLipschitz (fun x : ℝ ↦
    Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun x ↦ ne_of_gt (by positivity)))

theorem mass_regular : LocallyLipschitz mass := by
  have ha (b : Fin 2) : LipschitzWith 1 (fun v : Values ↦ |v b ()|) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    calc
      _ ≤ |v b () - w b ()| := by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (v b ()) (w b ())
      _ ≤ ‖v b - w b‖ := norm_le_pi_norm (v b - w b) ()
      _ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) b
      _ = _ := by simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (ha 0).locallyLipschitz.add (ha 1).locallyLipschitz

theorem value_ratio_regular : LocallyLipschitz (fun v : Values ↦
    Saturation.ratio (mass v)) := by
  exact localLipschitz_real_mul mass_regular
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add mass_regular)
      (fun v ↦ ne_of_gt (by have := mass_nonneg v; linarith)))

theorem drive_local : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1/100) :=
    localLipschitz_real_mul
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
      (LocallyLipschitz.const (100:ℝ)⁻¹)
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ Saturation.ratio (mass z.2.2)) :=
    value_ratio_regular.comp
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  exact (hu.add hq).add (localLipschitz_real_mul
    (localLipschitz_real_mul ((ratio_extension_regular.comp hu).add hq) hv)
    (LocallyLipschitz.const (100:ℝ)⁻¹))

theorem drive_regular : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1}:Set ℝ)} :=
  lipschitzOnBalls_of_locallyLipschitz drive_local _

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  apply lipschitzOnBalls_of_locallyLipschitz
  exact drive_local.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
    ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

/-- Uniform over the full moving bank and every native focus bit. -/
theorem drive_bounds {u q : ℝ} (hq : q ∈ ({0,1}:Set ℝ)) (v : Values) :
    u ≤ drive u q v ∧ drive u q v ≤ u + 201/10000 := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hr := Saturation.ratio_bounds (show 0 ≤ max u 0 from le_max_right _ _)
  have hv := Saturation.ratio_bounds (mass_nonneg v)
  have ha : 0 ≤ Saturation.ratio (max u 0) + q/100 :=
    add_nonneg hr.1 (div_nonneg hq'.1 (by norm_num))
  have hb : Saturation.ratio (max u 0) + q/100 ≤ 101/100 := by linarith
  have hp := mul_nonneg ha hv.1
  have hp' := mul_le_mul hb hv.2.le hv.1 (by norm_num : (0:ℝ) ≤ 101/100)
  unfold drive
  constructor <;> nlinarith

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro u hu w hw huw
  have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
  have hv := (Saturation.ratio_bounds (mass_nonneg v)).1
  have hp := mul_le_mul_of_nonneg_right hr hv
  simp only [drive, max_eq_left (show 0 ≤ u from hu), max_eq_left (show 0 ≤ w from hw)]
  nlinarith

theorem drive_attended (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  have hv := (Saturation.ratio_bounds (mass_nonneg v)).1
  unfold drive
  nlinarith

theorem drive_magnitude_mono {u q : ℝ}
    (hq : q ∈ ({0,1}:Set ℝ)) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hq' : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hm : mass v ≤ mass w := add_le_add (h 0 ()) (h 1 ())
  have hr := Saturation.ratio_strictMono.monotoneOn (mass_nonneg v) (mass_nonneg w) hm
  have ha : 0 ≤ Saturation.ratio (max u 0) + q/100 := by
    have := (Saturation.ratio_bounds (le_max_right u 0)).1
    positivity
  have hp := mul_le_mul_of_nonneg_left hr ha
  unfold drive
  linarith

theorem drive_zero (v : Values) : drive 0 0 v = 0 := by simp [drive, Saturation.ratio]

end
end MindFormal.ChoicePreparations.Cycle
