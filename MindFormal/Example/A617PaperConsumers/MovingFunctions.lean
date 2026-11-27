import MindFormal.Example.PageFunctions

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Fin 2 → ℝ

def mean (v : Values) : ℝ := (v 0 0 + v 0 1 + v 1 0 + v 1 1) / 4
def magnitude (v : Values) : ℝ := mean (fun b t ↦ Saturation.magnitude (v b t))
def signed (v : Values) : ℝ :=
  (Real.tanh (v 0 0) + Real.tanh (v 0 1) - Real.tanh (v 1 0) - Real.tanh (v 1 1)) / 4
def drive (ε u q : ℝ) (v : Values) : ℝ := u + ε * q + ε * Saturation.ratio u * magnitude v
def gain (m γ : ℝ) (z : Values) : ℝ := m * (1 + γ * magnitude z)
def score (ε : ℝ) (z : ℝ × Values) : ℝ := z.1 + ε * signed z.2

theorem mean_mono {v w : Values} (h : ∀ b t, v b t ≤ w b t) : mean v ≤ mean w := by
  dsimp [mean]; linarith [h 0 0, h 0 1, h 1 0, h 1 1]

theorem magnitude_bounds (v : Values) : 0 ≤ magnitude v ∧ magnitude v < 1 := by
  have h00 := Saturation.ratio_bounds (abs_nonneg (v 0 0))
  have h01 := Saturation.ratio_bounds (abs_nonneg (v 0 1))
  have h10 := Saturation.ratio_bounds (abs_nonneg (v 1 0))
  have h11 := Saturation.ratio_bounds (abs_nonneg (v 1 1))
  dsimp [magnitude, mean, Saturation.magnitude]
  constructor <;> linarith

theorem magnitude_mono {v w : Values} (h : ∀ b t, |v b t| ≤ |w b t|) :
    magnitude v ≤ magnitude w :=
  mean_mono (v := fun b t ↦ Saturation.magnitude (v b t))
    (w := fun b t ↦ Saturation.magnitude (w b t)) fun b t ↦
      Saturation.ratio_strictMono.monotoneOn
        (abs_nonneg (v b t)) (abs_nonneg (w b t)) (h b t)

theorem drive_bounds {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    u ≤ drive ε u q v ∧ drive ε u q v ≤ u + 2 * ε := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hr := Saturation.ratio_bounds hu
  have hv := magnitude_bounds v
  have hp : 0 ≤ Saturation.ratio u * magnitude v := mul_nonneg hr.1 hv.1
  have hp1 : Saturation.ratio u * magnitude v ≤ 1 := by nlinarith [hv.2, hr.2]
  dsimp [drive]
  constructor <;> nlinarith [mul_nonneg hε hq'.1, mul_nonneg hε hp,
    mul_le_mul_of_nonneg_left hq'.2 hε, mul_le_mul_of_nonneg_left hp1 hε]

theorem drive_input_mono {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive ε u q v) (Ici 0) := by
  intro u hu w hw huw
  have h := mul_le_mul_of_nonneg_right
    (Saturation.ratio_strictMono.monotoneOn hu hw huw)
    (mul_nonneg hε (magnitude_bounds v).1)
  dsimp [drive]; nlinarith

theorem drive_magnitude_mono {ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (q : ℝ) {v w : Values} (h : ∀ b t, |v b t| ≤ |w b t|) :
    drive ε u q v ≤ drive ε u q w := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (magnitude_mono (v := v) (w := w) h)
    (mul_nonneg hε (Saturation.ratio_bounds hu).1))

theorem gain_bounds {m γ : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (z : Values) :
    m ≤ gain m γ z ∧ gain m γ z ≤ m * (1 + γ) := by
  have h := magnitude_bounds z
  dsimp [gain]
  constructor <;> nlinarith [mul_nonneg hγ h.1,
    mul_le_mul_of_nonneg_left h.2.le hγ]

theorem gain_mono {m γ : ℝ} (hm : 0 ≤ m) (hγ : 0 ≤ γ) :
    MonotoneOn (gain m γ) {z | 0 ≤ z} := by
  intro v hv w hw h
  have hm' := magnitude_mono (v := v) (w := w) (fun b t ↦ by
    rw [abs_of_nonneg (hv b t), abs_of_nonneg (hw b t)]; exact h b t)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' hγ)) hm

theorem gain_nonconstant {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ) :
    gain m γ 0 < gain m γ (fun _ _ ↦ 1) := by
  norm_num [gain, magnitude, mean, Saturation.magnitude, Saturation.ratio]
  nlinarith

theorem signed_bound (v : Values) : |signed v| < 1 := by
  have h00 := abs_lt.mp (Real.abs_tanh_lt_one (v 0 0))
  have h01 := abs_lt.mp (Real.abs_tanh_lt_one (v 0 1))
  have h10 := abs_lt.mp (Real.abs_tanh_lt_one (v 1 0))
  have h11 := abs_lt.mp (Real.abs_tanh_lt_one (v 1 1))
  rw [abs_lt]; dsimp [signed]; constructor <;> linarith

theorem score_error {ε : ℝ} (hε : 0 < ε) (z : ℝ × Values) :
    |score ε z - z.1| < ε := by
  simp only [score, add_sub_cancel_left, abs_mul, abs_of_pos hε]
  nlinarith [signed_bound z.2]

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1, he hy.1]
  exact hK.dist_le_mul x hx y hy

theorem mean_local {E : Type*} [PseudoMetricSpace E] {f : E → Values}
    (hf : ∀ b t, LocallyLipschitz (fun x ↦ f x b t)) :
    LocallyLipschitz (fun x ↦ mean (f x)) :=
  localLipschitz_real_mul ((((hf 0 0).add (hf 0 1)).add (hf 1 0)).add (hf 1 1))
    (LocallyLipschitz.const ((4 : ℝ)⁻¹))

theorem magnitude_local : LocallyLipschitz magnitude := by
  exact mean_local fun b t ↦ Saturation.magnitude_lipschitz.locallyLipschitz.comp
    (((LipschitzWith.eval t).comp (LipschitzWith.eval b)).locallyLipschitz)

private theorem ratio_extension : LocallyLipschitz (fun x : ℝ ↦
    Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp) (fun x ↦ ne_of_gt (by positivity)))

def driveExtension (ε : ℝ) (z : ℝ × ℝ × Values) : ℝ :=
  z.1 + ε * z.2.1 + ε * Saturation.ratio (max z.1 0) * magnitude z.2.2

theorem drive_extension_local (ε : ℝ) : LocallyLipschitz (driveExtension ε) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ magnitude z.2.2) :=
    magnitude_local.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const ε) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const ε) (ratio_extension.comp hu)) hv)

theorem drive_regular (ε : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive ε z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0, 1} : Set ℝ)} := by
  apply balls_of_extension (drive_extension_local ε)
  intro z hz; simp only [drive, driveExtension, max_eq_left hz.1]

theorem drive_branch_regular (ε q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive ε z.1 q z.2) {z | 0 ≤ z.1} := by
  apply balls_of_extension ((drive_extension_local ε).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)))
  intro z hz
  simp only [drive, driveExtension, Function.comp_def, max_eq_left (show 0 ≤ z.1 from hz)]

theorem gain_regular (m γ : ℝ) : LocallyLipschitz (gain m γ) :=
  localLipschitz_real_mul (LocallyLipschitz.const m)
    ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const γ) magnitude_local))

theorem score_regular (ε : ℝ) : LocallyLipschitz (score ε) := by
  have hv (b t : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦ Real.tanh (z.2 b t)) :=
    Saturation.tanh_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval t).comp ((LipschitzWith.eval b).comp
        LipschitzWith.prod_snd)).locallyLipschitz
  exact LipschitzWith.prod_fst.locallyLipschitz.add
    (localLipschitz_real_mul (LocallyLipschitz.const ε)
      (localLipschitz_real_mul ((((hv 0 0).add (hv 0 1)).sub (hv 1 0)).sub (hv 1 1))
        (LocallyLipschitz.const ((4 : ℝ)⁻¹))))

theorem score_value_monotone {ε : ℝ} (hε : 0 < ε) :
    ReadValueMonotone (fun z : NativeReadState 2 (Fin 2) ↦ score ε z.val) := by
  intro b t
  fin_cases b
  · left
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    fin_cases t <;> norm_num [score, signed, Function.update_apply] <;> nlinarith
  · right
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    fin_cases t <;> norm_num [score, signed, Function.update_apply] <;> nlinarith

theorem score_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 (Fin 2),
      |score ε z.val| ≤ K * (1 + ‖z.val‖) := by
  refine ⟨1 + ε, by positivity, fun z ↦ ?_⟩
  have he := (score_error hε z.val).le
  have hx : |z.val.1| ≤ ‖z.val‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le z.val
  have hs := abs_add_le (score ε z.val - z.val.1) z.val.1
  rw [sub_add_cancel] at hs
  nlinarith [norm_nonneg z.val]

theorem score_bounded_regular (ε R : ℝ) (hR : 0 ≤ R) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun z : NativeReadState 2 (Fin 2) ↦ score ε z.val)
      {z | ‖z.val‖ ≤ R} := by
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz (score_regular ε) univ
    (R + 1) (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change ‖x.val‖ ≤ R at hx
  change ‖y.val‖ ≤ R at hy
  exact hK.dist_le_mul x.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩ y.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩

end
end MindFormal.A617PaperConsumers.Moving
