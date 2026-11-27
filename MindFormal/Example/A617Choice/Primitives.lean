import MindFormal.Example.PageFunctions

set_option linter.style.header false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

/-- DW1.9 uses the saturation of the sum of both magnitudes. -/
def magnitude (v : Values) : ℝ :=
  Saturation.ratio (|v 0 ()| + |v 1 ()|)

def drive (e u q : ℝ) (v : Values) : ℝ :=
  u + e * q + e * Saturation.ratio u * magnitude v

/-- The two exact DW1.8 functions, defined on the original real domain. -/
def presence (convex : Bool) (r : Unit → ℝ) : ℝ :=
  if convex then r () - Saturation.ratio (r ()) else Saturation.ratio (r ())

def score (z : ℝ × Values) : ℝ := z.1 + z.2 0 () - z.2 1 ()

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  exact ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [he hx.1, he hy.1]
    exact hK.dist_le_mul x hx y hy⟩

private theorem ratio_extension : LocallyLipschitz (fun x : ℝ ↦
    Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun x ↦ ne_of_gt (by positivity)))

theorem magnitude_regular : LocallyLipschitz magnitude := by
  have h (b : Fin 2) : LocallyLipschitz (fun v : Values ↦ |v b ()|) :=
    (show LipschitzWith 1 (fun x : ℝ ↦ |x|) from
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le x
          y).locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp (LipschitzWith.eval b)).locallyLipschitz
  have he : magnitude = fun v : Values ↦
      Saturation.ratio (max (|v 0 ()| + |v 1 ()|) 0) := by
    funext v
    rw [max_eq_left (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    rfl
  rw [he]
  exact ratio_extension.comp ((h 0).add (h 1))

theorem magnitude_bounds (v : Values) : 0 ≤ magnitude v ∧ magnitude v < 1 :=
  Saturation.ratio_bounds (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem drive_regular (e : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive e z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0, 1} : Set ℝ)} := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ magnitude z.2.2) :=
    magnitude_regular.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  apply balls_of_extension
    ((hu.add (localLipschitz_real_mul (LocallyLipschitz.const e) hq)).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const e) (ratio_extension.comp hu)) hv))
  intro z hz
  simp only [drive, Function.comp_def, max_eq_left hz.1]

theorem drive_branch_regular (e q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive e z.1 q z.2) {z | 0 ≤ z.1} := by
  have hu : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv : LocallyLipschitz (fun z : ℝ × Values ↦ magnitude z.2) :=
    magnitude_regular.comp LipschitzWith.prod_snd.locallyLipschitz
  apply balls_of_extension
    ((hu.add (LocallyLipschitz.const (e * q))).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const e) (ratio_extension.comp hu)) hv))
  intro z hz
  simp only [drive, Function.comp_def, max_eq_left (show 0 ≤ z.1 from hz)]

theorem drive_bounds {e u q : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u)
    (hq : q ∈ ({0, 1} : Set ℝ)) (v : Values) :
    u ≤ drive e u q v ∧ drive e u q v ≤ u + 2 * e := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hr := Saturation.ratio_bounds hu
  have hv := magnitude_bounds v
  have hp := mul_nonneg hr.1 hv.1
  have hp' : Saturation.ratio u * magnitude v ≤ 1 :=
    (mul_le_mul hr.2.le hv.2.le hv.1 (by norm_num)).trans (by norm_num)
  dsimp [drive]
  constructor <;> nlinarith

theorem drive_input_mono {e : ℝ} (he : 0 ≤ e) (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive e u q v) (Ici 0) := by
  intro u hu w hw huw
  have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
  dsimp [drive]
  nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg he (magnitude_bounds v).1)]

theorem drive_focus (e u : ℝ) (v : Values) :
    drive e u 1 v - drive e u 0 v = e := by unfold drive; ring

theorem drive_magnitude_mono {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) (q : ℝ)
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) : drive e u q v ≤ drive e u q w := by
  have hv := Saturation.ratio_strictMono.monotoneOn
    (add_nonneg (abs_nonneg (v 0 ())) (abs_nonneg (v 1 ())))
    (add_nonneg (abs_nonneg (w 0 ())) (abs_nonneg (w 1 ())))
    (add_le_add (h 0 ()) (h 1 ()))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
    (mul_nonneg he (Saturation.ratio_bounds hu).1))

theorem drive_zero_input (e q : ℝ) (v : Values) : drive e 0 q v = e * q := by
  simp [drive, Saturation.ratio]

theorem presence_formula (r : Unit → ℝ) (hr : 0 ≤ r) :
    presence false r = r () / (1 + r ()) ∧
    presence true r = (r ()) ^ 2 / (1 + r ()) := by
  have hd : 1 + r () ≠ 0 := by have hh : 0 ≤ r () := hr (); linarith
  constructor
  · rfl
  · dsimp [presence, Saturation.ratio]
    field_simp [hd]
    ring

theorem presence_order (convex : Bool) :
    (∀ r, 0 ≤ r → 0 ≤ presence convex r) ∧
      MonotoneOn (presence convex) {r | 0 ≤ r} ∧ presence convex 0 = 0 := by
  cases convex
  · exact PageFamily.presence_order true
  · refine ⟨fun r hr ↦ by
      rw [(presence_formula r hr).2]
      exact div_nonneg (sq_nonneg _) (by have hh : 0 ≤ r () := hr (); linarith), ?_, by
      simp [presence, Saturation.ratio]⟩
    intro r hr s hs hrs
    have hd := Saturation.ratio_lipschitz.dist_le_mul (r ()) (hr ()) (s ()) (hs ())
    have hmono := Saturation.ratio_strictMono.monotoneOn (hr ()) (hs ()) (hrs ())
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmono),
      abs_of_nonpos (sub_nonpos.mpr (hrs ()))] at hd
    dsimp [presence]
    norm_num only [NNReal.coe_one, one_mul] at hd
    linarith

theorem presence_lipschitz (convex : Bool) :
    LipschitzOnWith 2 (presence convex) {r | 0 ≤ r} := by
  cases convex
  · exact (PageFamily.presence_lipschitz true).weaken (by norm_num)
  · change LipschitzOnWith 2
      ((fun r : Unit → ℝ ↦ r ()) - PageFamily.presence true) {r | 0 ≤ r}
    convert (LipschitzWith.eval ()).lipschitzOnWith.sub
      (PageFamily.presence_lipschitz true) using 1; norm_num

theorem presence_deriv (convex : Bool) (r : Unit → ℝ) (hr : 0 ≤ r) :
    HasFDerivAt (presence convex)
      ((if convex then 1 - 1 / (1 + r ()) ^ 2 else 1 / (1 + r ()) ^ 2) •
        (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r := by
  cases convex
  · exact PageFamily.presence_deriv true r hr
  · have h := (PageFamily.presence_deriv false r hr).sub
        (PageFamily.presence_deriv true r hr)
    change HasFDerivAt (PageFamily.presence false - PageFamily.presence true)
      ((1 - 1 / (1 + r ()) ^ 2) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r
    simpa only [Bool.false_eq_true, ↓reduceIte, ← sub_smul] using h

theorem presence_derivative_regular (convex : Bool) :
    LipschitzOnBalls (fderivWithin ℝ (presence convex) {r | 0 ≤ r}) {r | 0 ≤ r} := by
  intro R hR
  obtain ⟨K, hK⟩ := PageFamily.presence_derivative_regular true R hR
  cases convex
  · exact ⟨K, hK⟩
  · refine ⟨K, LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
    have hf (x : Unit → ℝ) (hx : 0 ≤ x) :
        fderivWithin ℝ (presence true) {r | 0 ≤ r} x =
          ContinuousLinearMap.proj () -
            fderivWithin ℝ (PageFamily.presence true) {r | 0 ≤ r} x := by
      rw [(presence_deriv true x hx).hasFDerivWithinAt.fderivWithin
        (orthant_uniqueDiffOn Unit x hx), PageFamily.presence_fderiv true x hx]
      simp only [↓reduceIte, sub_smul, one_smul]
    rw [hf r hr.1, hf s hs.1, dist_sub_left]
    exact hK.dist_le_mul r hr s hs

theorem presence_growth (convex : Bool) : PrimitiveGrowth (presence convex) {r | 0 ≤ r} := by
  refine ⟨2, by norm_num, fun r hr ↦ ?_⟩
  have h := (presence_lipschitz convex).dist_le_mul r hr 0 (by simp)
  rw [(presence_order convex).2.2, dist_zero_right, dist_zero_right] at h
  norm_num only [NNReal.coe_ofNat] at h
  linarith

theorem score_regular : LocallyLipschitz score := by
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦ z.2 b ()) :=
    ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
      LipschitzWith.prod_snd)).locallyLipschitz
  exact (LipschitzWith.prod_fst.locallyLipschitz.add (hv 0)).sub (hv 1)

theorem score_value_monotone :
    ReadValueMonotone (fun z : NativeReadState 2 Unit ↦ score z.val) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    simpa [score] using add_le_add_right (add_le_add_left hrs x) (-v 1 ())
  · right
    intro x v r s hrs
    simpa [score] using sub_le_sub_left hrs (x + v 0 ())

theorem score_growth :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit, |score z.val| ≤ K * (1 + ‖z.val‖) := by
  refine ⟨3, by norm_num, fun z ↦ ?_⟩
  have hx : |z.val.1| ≤ ‖z.val‖ := by simpa using norm_fst_le z.val
  have hv (b : Fin 2) : |z.val.2 b ()| ≤ ‖z.val‖ :=
    (norm_le_pi_norm (z.val.2 b) ()).trans
      ((norm_le_pi_norm z.val.2 b).trans (norm_snd_le z.val))
  have h := (abs_sub (z.val.1 + z.val.2 0 ()) (z.val.2 1 ())).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  dsimp [score]
  linarith [hv 0, hv 1]

theorem score_bounded_regular (R : ℝ) (hR : 0 ≤ R) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun z : NativeReadState 2 Unit ↦ score z.val)
      {z | ‖z.val‖ ≤ R} := by
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz score_regular univ
    (R + 1) (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change ‖x.val‖ ≤ R at hx
  change ‖y.val‖ ≤ R at hy
  exact hK.dist_le_mul x.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩ y.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩

end
end MindFormal.A617Choice.DescriptionFamily
