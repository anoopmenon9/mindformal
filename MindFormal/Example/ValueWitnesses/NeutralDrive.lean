import MindFormal.Example.ValueWitnesses.CappedPresence

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ValueWitnesses.NeutralFocus
noncomputable section
open Set
open scoped NNReal
abbrev Values := Fin 1 → Unit → ℝ

/-- VH1.6's common drive, including the bounded positive-input sensitivity
to the signed value magnitude. -/
def drive (u q : ℝ) (v : Values) : ℝ :=
  u+100*q+min (u/100) 1*Saturation.magnitude (v 0 ())

theorem drive_local (q : ℝ) :
    LocallyLipschitz (fun z : ℝ × Values ↦ drive z.1 q z.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × Values ↦ Saturation.magnitude (z.2 0 ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
      LipschitzWith.prod_snd)).locallyLipschitz
  have hm : LocallyLipschitz (fun z : ℝ × Values ↦ min (z.1/100) 1) := by
    simpa only [div_eq_mul_inv] using
      (localLipschitz_real_mul hu (LocallyLipschitz.const (100:ℝ)⁻¹)).min_const 1
  exact (hu.add (LocallyLipschitz.const (100*q))).add
    (localLipschitz_real_mul hm hv)

theorem drive_joint_local :
    LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 0 ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval 0).comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  have hm : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ min (z.1/100) 1) := by
    simpa only [div_eq_mul_inv] using
      (localLipschitz_real_mul hu (LocallyLipschitz.const (100:ℝ)⁻¹)).min_const 1
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const 100) hq)).add
    (localLipschitz_real_mul hm hv)

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ ({0,1}:Set ℝ)) (v : Values) :
    u ≤ drive u q v ∧ drive u q v ≤ u+101 := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hm0 : 0 ≤ min (u/100) 1 := le_min (by positivity) (by norm_num)
  have hm1 : min (u/100) 1 ≤ 1 := min_le_right _ _
  have hv := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  change 0 ≤ Saturation.magnitude (v 0 ()) ∧ Saturation.magnitude (v 0 ()) < 1 at hv
  have hp := mul_nonneg hm0 hv.1
  have hp1 := mul_le_mul hm1 hv.2.le hv.1 (by norm_num : (0:ℝ) ≤ 1)
  dsimp only [drive]
  constructor <;> nlinarith

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro x hx y hy hxy
  have hm : min (x/100) 1 ≤ min (y/100) 1 :=
    min_le_min (div_le_div_of_nonneg_right hxy (by norm_num)) le_rfl
  have hv := (Saturation.ratio_bounds (abs_nonneg (v 0 ()))).1
  change 0 ≤ Saturation.magnitude (v 0 ()) at hv
  dsimp [drive]
  have hh := mul_le_mul_of_nonneg_right hm hv
  linarith

theorem drive_focus (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  dsimp [drive]
  linarith

theorem drive_magnitude (u q : ℝ) (hu : 0 ≤ u) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  have hm := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
    (abs_nonneg (w 0 ())) (h 0 ())
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm
    (le_min (by positivity) (by norm_num)))

theorem drive_zero (v : Values) : drive 0 0 v = 0 := by
  norm_num [drive, Saturation.magnitude, Saturation.ratio]

theorem drive_growth : ∃ G : ℝ, 0 ≤ G ∧ ∀ u, 0 ≤ u →
    ∀ q ∈ ({0,1}:Set ℝ), ∀ v, |drive u q v| ≤ G*(1+u+‖v‖) := by
  refine ⟨101, by norm_num, fun u hu q hq v ↦ ?_⟩
  rw [abs_of_nonneg (hu.trans (drive_bounds hu hq v).1)]
  have hb := (drive_bounds hu hq v).2
  nlinarith [norm_nonneg v]

/-- At the common source input one hundred, values affect the drive by
less than one, while attending contributes exactly one hundred. -/
theorem drive_source_bounds (q : ℝ) (hq : q ∈ ({0,1}:Set ℝ)) (v : Values) :
    100 ≤ drive 100 q v ∧ drive 100 q v ≤ 201 := by
  convert drive_bounds (by norm_num : (0:ℝ) ≤ 100) hq v using 1
  norm_num

end
end MindFormal.ValueWitnesses.NeutralFocus
