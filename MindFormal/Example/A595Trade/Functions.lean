import MindFormal.Example.PageFunctions
set_option linter.style.header false

/-! Exact primitives in TR3.3, including both trace rates, both value
magnitudes and the nonconstant bounded gain. -/

namespace MindFormal.A595Trade.Exclusion
noncomputable section
open Set
open scoped NNReal
abbrev Values := Fin 2 → Unit → ℝ

def drive (ε u q : ℝ) (v : Values) : ℝ :=
  Saturation.ratio u * (1 + ε *
    (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))) + ε*q

def presence (r : Fin 2 → ℝ) : ℝ := Saturation.ratio (r 0) + Saturation.ratio (r 1)

def gain (ε : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  1 + ε * (Saturation.ratio (z () 0) + Saturation.ratio (z () 1))

def output (z : ℝ × Values) : ℝ :=
  2 + Saturation.ratio z.1 + (Real.tanh (z.2 0 ()) - Real.tanh (z.2 1 ()))/10

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1, he hy.1]
  exact hK.dist_le_mul x hx y hy

theorem ratio_extension : LocallyLipschitz (fun x : ℝ ↦ Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun x ↦ ne_of_gt (by positivity)))

def driveExtension (ε : ℝ) (z : ℝ × ℝ × Values) : ℝ :=
  Saturation.ratio (max z.1 0) * (1 + ε *
    (Saturation.magnitude (z.2.2 0 ()) + Saturation.magnitude (z.2.2 1 ()))) + ε*z.2.1

theorem drive_extension_local (ε : ℝ) : LocallyLipschitz (driveExtension ε) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (localLipschitz_real_mul (ratio_extension.comp hu)
    ((LocallyLipschitz.const 1).add (localLipschitz_real_mul (LocallyLipschitz.const ε)
      ((hv 0).add (hv 1))))).add
        (localLipschitz_real_mul (LocallyLipschitz.const ε) hq)

theorem drive_regular (ε : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive ε z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  apply balls_of_extension (drive_extension_local ε)
  intro z hz
  simp only [drive, driveExtension, max_eq_left hz.1]

theorem drive_branch (ε q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive ε z.1 q z.2) {z | 0 ≤ z.1} := by
  apply balls_of_extension ((drive_extension_local ε).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)))
  intro z hz
  simp only [drive, driveExtension, Function.comp_def, max_eq_left (show 0 ≤ z.1 from hz)]

theorem drive_bounds {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    0 ≤ drive ε u q v ∧ drive ε u q v ≤ 1+3*ε := by
  have hr := Saturation.ratio_bounds hu
  have hv := PageFamily.value_bounds v
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hv' : 0 ≤ 1+ε*(Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())) := by
    nlinarith [mul_nonneg hε hv.1]
  have hm := mul_le_mul_of_nonneg_right hr.2.le hv'
  dsimp [drive]
  constructor
  · exact add_nonneg (mul_nonneg hr.1 hv') (mul_nonneg hε hq'.1)
  · nlinarith [mul_le_mul_of_nonneg_left hv.2.le hε, mul_le_mul_of_nonneg_left hq'.2 hε]

theorem drive_order {ε : ℝ} (hε : 0 < ε) :
    (∀ q v, MonotoneOn (fun u ↦ drive ε u q v) (Ici 0)) ∧
    (∀ u v, drive ε u 0 v < drive ε u 1 v) ∧
    (∀ u, 0 ≤ u → ∀ q v w, (∀ b t, |v b t| ≤ |w b t|) →
      drive ε u q v ≤ drive ε u q w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q v u hu w hw huw
    have hv := (PageFamily.value_bounds v).1
    dsimp [drive]
    have hh := mul_le_mul_of_nonneg_right
      (Saturation.ratio_strictMono.monotoneOn hu hw huw)
      (show 0 ≤ 1+ε*(Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())) by
        nlinarith [mul_nonneg hε.le hv])
    linarith
  · intro u v
    dsimp [drive]
    linarith
  · intro u hu q v w h
    have hv := add_le_add
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ())) (abs_nonneg (w 0 ())) (h 0 ()))
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ())) (abs_nonneg (w 1 ())) (h 1 ()))
    dsimp [drive]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hε.le)
      (Saturation.ratio_bounds hu).1
    dsimp [Saturation.magnitude] at *
    nlinarith

theorem presence_order : (∀ r, 0 ≤ r → 0 ≤ presence r) ∧
    MonotoneOn presence {r | 0 ≤ r} ∧ presence 0 = 0 := by
  refine ⟨fun r hr ↦ add_nonneg (Saturation.ratio_bounds (hr 0)).1
    (Saturation.ratio_bounds (hr 1)).1, ?_, by norm_num [presence, Saturation.ratio]⟩
  intro r hr s hs h
  exact add_le_add (Saturation.ratio_strictMono.monotoneOn (hr 0) (hs 0) (h 0))
    (Saturation.ratio_strictMono.monotoneOn (hr 1) (hs 1) (h 1))

theorem presence_regular : LipschitzOnBalls presence {r | 0 ≤ r} := by
  apply balls_of_extension ((ratio_extension.comp (LipschitzWith.eval 0).locallyLipschitz).add
    (ratio_extension.comp (LipschitzWith.eval 1).locallyLipschitz))
  intro r hr
  simp only [Function.comp_def, presence, max_eq_left (show 0 ≤ r 0 from hr 0),
    max_eq_left (show 0 ≤ r 1 from hr 1)]

theorem presence_deriv (r : Fin 2 → ℝ) (hr : 0 ≤ r) :
    HasFDerivAt presence
      ((1/(1+r 0)^2) • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        (1/(1+r 1)^2) • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)) r := by
  exact ((Saturation.ratio_deriv (hr 0)).comp_hasFDerivAt r
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt).add
      ((Saturation.ratio_deriv (hr 1)).comp_hasFDerivAt r
        (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt)

theorem presence_fderiv (r : Fin 2 → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ presence {r | 0 ≤ r} r =
      (1/(1+r 0)^2) • ContinuousLinearMap.proj 0 +
        (1/(1+r 1)^2) • ContinuousLinearMap.proj 1 :=
  (presence_deriv r hr).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn (Fin 2) r hr)

theorem presence_derivative_regular :
    LipschitzOnBalls (fderivWithin ℝ presence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  let L (i : Fin 2) : ℝ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj i)
  have hf (i : Fin 2) : LocallyLipschitz (fun r : Fin 2 → ℝ ↦
      1-Saturation.ratio (max (r i) 0)) := (LocallyLipschitz.const 1).sub
    (ratio_extension.comp (LipschitzWith.eval i).locallyLipschitz)
  apply balls_of_extension
    ((L 0).lipschitzWith.locallyLipschitz.comp (localLipschitz_real_mul (hf 0) (hf 0)) |>.add
      ((L 1).lipschitzWith.locallyLipschitz.comp (localLipschitz_real_mul (hf 1) (hf 1))))
  intro r hr
  rw [presence_fderiv r hr]
  dsimp [L]
  have hid (i : Fin 2) : 1/(1+r i)^2 =
      (1-Saturation.ratio (max (r i) 0))*(1-Saturation.ratio (max (r i) 0)) := by
    rw [max_eq_left (show 0 ≤ r i from hr i)]
    unfold Saturation.ratio
    have hd : 1+r i ≠ 0 := by have hri : 0 ≤ r i := hr i; linarith
    field_simp [hd]
    ring
  rw [hid 0, hid 1]

theorem gain_bounds {ε : ℝ} (hε : 0 ≤ ε) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    1 ≤ gain ε z ∧ gain ε z ≤ 1+2*ε := by
  have h0 := Saturation.ratio_bounds (hz () 0)
  have h1 := Saturation.ratio_bounds (hz () 1)
  dsimp [gain]
  constructor <;> nlinarith [mul_nonneg hε (add_nonneg h0.1 h1.1),
    mul_le_mul_of_nonneg_left (add_le_add h0.2.le h1.2.le) hε]

theorem gain_regular (ε : ℝ) : LipschitzOnBalls (gain ε) {z | 0 ≤ z} := by
  have hf (i : Fin 2) : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ z () i) :=
    ((LipschitzWith.eval i).comp (LipschitzWith.eval ())).locallyLipschitz
  apply balls_of_extension ((LocallyLipschitz.const 1).add
    (localLipschitz_real_mul (LocallyLipschitz.const ε)
      ((ratio_extension.comp (hf 0)).add (ratio_extension.comp (hf 1)))))
  intro z hz
  simp only [Function.comp_def, gain, max_eq_left (show 0 ≤ z () 0 from hz () 0),
    max_eq_left (show 0 ≤ z () 1 from hz () 1)]

theorem gain_mono {ε : ℝ} (hε : 0 ≤ ε) : MonotoneOn (gain ε) {z | 0 ≤ z} := by
  intro z hz w hw h
  simpa only [gain, add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (Saturation.ratio_strictMono.monotoneOn (hz () 0) (hw () 0) (h () 0))
    (Saturation.ratio_strictMono.monotoneOn (hz () 1) (hw () 1) (h () 1))) hε) 1

theorem gain_nonconstant {ε : ℝ} (hε : 0 < ε) : gain ε 0 < gain ε (fun _ _ ↦ 1) := by
  norm_num [gain, Saturation.ratio]
  linarith

theorem presence_growth : PrimitiveGrowth presence {r | 0 ≤ r} := by
  refine ⟨2, by norm_num, fun r hr ↦ ?_⟩
  have h0 := Saturation.ratio_bounds (hr 0)
  have h1 := Saturation.ratio_bounds (hr 1)
  rw [Real.norm_eq_abs, abs_of_nonneg (presence_order.1 r hr)]
  dsimp [presence]
  nlinarith [norm_nonneg r]

def outputExtension (z : ℝ × Values) : ℝ :=
  2 + Saturation.ratio (max z.1 0) +
    (Real.tanh (z.2 0 ()) - Real.tanh (z.2 1 ()))/10

theorem output_extension_local : LocallyLipschitz outputExtension := by
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦ Real.tanh (z.2 b ())) :=
    Saturation.tanh_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        LipschitzWith.prod_snd)).locallyLipschitz
  exact ((LocallyLipschitz.const 2).add
    (ratio_extension.comp LipschitzWith.prod_fst.locallyLipschitz)).add
      (localLipschitz_real_mul ((hv 0).sub (hv 1)) (LocallyLipschitz.const (10:ℝ)⁻¹))

theorem output_eq_extension (z : NativeReadState 2 Unit) :
    output z.val = outputExtension z.val := by
  simp only [output, outputExtension, max_eq_left z.property]

theorem output_local : LocallyLipschitz (fun z : NativeReadState 2 Unit ↦ output z.val) := by
  have he : (fun z : NativeReadState 2 Unit ↦ output z.val) =
      outputExtension ∘ Subtype.val := funext output_eq_extension
  rw [he]
  exact output_extension_local.comp isometry_subtype_coe.lipschitzWith.locallyLipschitz

theorem output_bounded_regular (R : ℝ) (hR : 0 ≤ R) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun z : NativeReadState 2 Unit ↦ output z.val) {z | ‖z.val‖ ≤ R} := by
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz output_extension_local univ
    (R+1) (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change ‖x.val‖ ≤ R at hx
  change ‖y.val‖ ≤ R at hy
  rw [output_eq_extension, output_eq_extension]
  exact hK.dist_le_mul x.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩ y.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩

theorem output_bounds (z : NativeReadState 2 Unit) : 9/5 < output z.val ∧ output z.val < 16/5 := by
  have hr := Saturation.ratio_bounds z.property
  have h0 := abs_lt.mp (Real.abs_tanh_lt_one (z.val.2 0 ()))
  have h1 := abs_lt.mp (Real.abs_tanh_lt_one (z.val.2 1 ()))
  dsimp [output]
  constructor <;> linarith

theorem output_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit,
    |output z.val| ≤ K*(1+‖z.val‖) := by
  refine ⟨4, by norm_num, fun z ↦ ?_⟩
  have hb := output_bounds z
  rw [abs_of_pos (by linarith : 0 < output z.val)]
  nlinarith [norm_nonneg z.val]

theorem output_activity_mono (v : Values) : Monotone (fun x : ℝ≥0 ↦ output (x,v)) := by
  intro x y hxy
  have h := Saturation.ratio_strictMono.monotoneOn x.coe_nonneg y.coe_nonneg hxy
  dsimp [output]
  linarith

theorem output_value_mono : ReadValueMonotone (fun z : NativeReadState 2 Unit ↦ output z.val) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    simp [output]
    linarith
  · right
    intro x v r s hrs
    have h := Saturation.tanh_strictMono.monotone hrs
    simp [output]
    linarith

end
end MindFormal.A595Trade.Exclusion
