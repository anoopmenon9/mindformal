import MindFormal.Tools.Saturation
import MindFormal.Equations.RationalMind
set_option linter.style.header false

/-! PG1.6/PG1.14a: the shared page primitives, at every allowed real parameter. -/
namespace MindFormal.PageFamily
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ

/-- The page drive retains focus and both saturating value magnitudes. -/
def drive (a u q : ℝ) (v : Values) : ℝ :=
  u + a * q + a * Saturation.ratio u *
    (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))

/-- The page gain reads the sum of both nonnegative surprise elements. -/
def gain (m : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  m * (1 + Saturation.ratio (z () 0 + z () 1))

/-- Both native reads use the same activity and two signed value elements. -/
def score (a : ℝ) (z : ℝ × Values) : ℝ :=
  z.1 + a * (Real.tanh (z.2 0 ()) - Real.tanh (z.2 1 ()))

/-- False selects PG1.6's linear presence, true PG1.14a's saturating presence. -/
def presence (saturated : Bool) (r : Unit → ℝ) : ℝ :=
  if saturated then Saturation.ratio (r ()) else r ()

/-- A locally Lipschitz extension supplies bounded-set regularity wherever
it equals the physical formula; no off-domain formula is changed. -/
private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1, he hy.1]
  exact hK.dist_le_mul x hx y hy

/-- The nonnegative-argument quotient has a locally Lipschitz extension
obtained by positive-part retraction, used only in regularity proofs. -/
private theorem ratio_extension : LocallyLipschitz (fun x : ℝ ↦
    Saturation.ratio (max x 0)) := by
  have hp := (LipschitzWith.id.max_const 0).locallyLipschitz
  exact localLipschitz_real_mul hp
    (localLipschitz_real_inv ((LocallyLipschitz.const 1).add hp)
      (fun x ↦ ne_of_gt (by positivity)))

/-- The drive is jointly Lipschitz on bounded physical input/focus/value sets. -/
theorem drive_regular (a : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive a z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  have hf : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  apply balls_of_extension
    (hf.add (localLipschitz_real_mul (LocallyLipschitz.const a) hq) |>.add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const a) (ratio_extension.comp hf))
        ((hv 0).add (hv 1))))
  intro z hz
  simp only [drive, Function.comp_def, max_eq_left hz.1]

/-- The fixed-focus branch has the required joint input/value regularity. -/
theorem drive_branch_regular (a q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive a z.1 q z.2) {z | 0 ≤ z.1} := by
  have hf : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦
      Saturation.magnitude (z.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        LipschitzWith.prod_snd)).locallyLipschitz
  apply balls_of_extension
    ((hf.add (LocallyLipschitz.const (a * q))).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const a) (ratio_extension.comp hf))
        ((hv 0).add (hv 1))))
  intro z hz
  simp only [drive, Function.comp_def, max_eq_left (show 0 ≤ z.1 from hz)]

/-- Every value path is covered: the two value effects together are between zero and two. -/
theorem value_bounds (v : Values) :
    0 ≤ Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()) ∧
      Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()) < 2 := by
  have h0 := Saturation.ratio_bounds (abs_nonneg (v 0 ()))
  have h1 := Saturation.ratio_bounds (abs_nonneg (v 1 ()))
  dsimp [Saturation.magnitude]
  constructor <;> linarith

/-- At nonnegative input and binary focus the drive lies between u and u+3a. -/
theorem drive_bounds {a u q : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hq : q ∈ ({0,1} : Set ℝ)) (v : Values) :
    u ≤ drive a u q v ∧ drive a u q v ≤ u + 3 * a := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hr := Saturation.ratio_bounds hu
  have hv := value_bounds v
  have hp : 0 ≤ Saturation.ratio u *
      (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ())) := mul_nonneg hr.1 hv.1
  have hp' : Saturation.ratio u *
      (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ())) ≤ 2 :=
    (mul_le_mul hr.2.le hv.2.le hv.1 (by norm_num)).trans (by norm_num)
  dsimp [drive]
  constructor <;> nlinarith

/-- Input monotonicity includes zero and is uniform over all learned values. -/
theorem drive_input_mono {a : ℝ} (ha : 0 ≤ a) (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive a u q v) (Ici 0) := by
  intro u hu w hw huw
  have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
  have hv := (value_bounds v).1
  dsimp [drive]
  nlinarith [mul_le_mul_of_nonneg_right hr (mul_nonneg ha hv)]

/-- Focus changes the drive by exactly its positive coefficient at every input and value. -/
theorem drive_focus (a u q q' : ℝ) (v : Values) :
    drive a u q' v - drive a u q v = a * (q' - q) := by
  unfold drive
  ring

/-- Value magnitude monotonicity follows from strict saturation monotonicity. -/
theorem drive_magnitude_mono {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (q : ℝ)
    (v w : Values) (h : ∀ b t, |v b t| ≤ |w b t|) : drive a u q v ≤ drive a u q w := by
  have h0 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
    (abs_nonneg (w 0 ())) (h 0 ())
  have h1 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
    (abs_nonneg (w 1 ())) (h 1 ())
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add h0 h1)
    (mul_nonneg ha (Saturation.ratio_bounds hu).1))

/-- With positive input, increasing either value magnitude strictly increases the drive. -/
theorem drive_value_strict {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (q : ℝ)
    (v : Values) (b : Fin 2) {x y : ℝ} (hxy : |x| < |y|) :
    drive a u q (Function.update v b (fun _ ↦ x)) <
      drive a u q (Function.update v b (fun _ ↦ y)) := by
  have hr : 0 < a * Saturation.ratio u := mul_pos ha (div_pos hu (by linarith))
  have hs := Saturation.ratio_strictMono (abs_nonneg x) (abs_nonneg y) hxy
  fin_cases b <;> simp [drive, Saturation.magnitude] <;> nlinarith

/-- Zero input removes every value contribution, as the entry explicitly requires. -/
theorem drive_zero_input (a q : ℝ) (v : Values) : drive a 0 q v = a * q := by
  simp [drive, Saturation.ratio]

/-- The gain remains between its positive scale and twice that scale on every surprise. -/
theorem gain_bounds {m : ℝ} (hm : 0 < m) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    m ≤ gain m z ∧ gain m z < 2 * m := by
  have h := Saturation.ratio_bounds (add_nonneg (hz () 0) (hz () 1))
  dsimp [gain]
  constructor <;> nlinarith

/-- The gain is nondecreasing on the full nonnegative surprise domain. -/
theorem gain_mono {m : ℝ} (hm : 0 ≤ m) : MonotoneOn (gain m) {z | 0 ≤ z} := by
  intro z hz w hw hzw
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Saturation.ratio_strictMono.monotoneOn (add_nonneg (hz () 0) (hz () 1))
      (add_nonneg (hw () 0) (hw () 1)) (add_le_add (hzw () 0) (hzw () 1)))) hm

/-- The gain is nonconstant whenever its scale is positive. -/
theorem gain_nonconstant {m : ℝ} (hm : 0 < m) : gain m 0 < gain m (fun _ _ ↦ 1) := by
  norm_num [gain, Saturation.ratio]
  linarith

/-- Gain regularity is proved on its nonnegative domain, with no pole there. -/
theorem gain_regular (m : ℝ) : LipschitzOnBalls (gain m) {z | 0 ≤ z} := by
  have hz : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦ z () 0 + z () 1) :=
    ((LipschitzWith.eval 0).comp (LipschitzWith.eval ())).locallyLipschitz.add
      ((LipschitzWith.eval 1).comp (LipschitzWith.eval ())).locallyLipschitz
  apply balls_of_extension (localLipschitz_real_mul (LocallyLipschitz.const m)
    ((LocallyLipschitz.const 1).add (ratio_extension.comp hz)))
  intro z hz
  simp only [gain, Function.comp_def, max_eq_left (add_nonneg (hz () 0) (hz () 1))]

/-- Both full-state score formulas are locally Lipschitz, including at every signed value. -/
theorem score_regular (a : ℝ) : LocallyLipschitz (score a) := by
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦ Real.tanh (z.2 b ())) :=
    Saturation.tanh_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        LipschitzWith.prod_snd)).locallyLipschitz
  exact LipschitzWith.prod_fst.locallyLipschitz.add
    (localLipschitz_real_mul (LocallyLipschitz.const a) ((hv 0).sub (hv 1)))

/-- Every value path perturbs either score by less than 2a, uniformly in activity. -/
theorem score_error {a : ℝ} (ha : 0 < a) (z : ℝ × Values) : |score a z - z.1| < 2 * a := by
  have h := (abs_sub (Real.tanh (z.2 0 ())) (Real.tanh (z.2 1 ()))).trans_lt
    (add_lt_add (Real.abs_tanh_lt_one _) (Real.abs_tanh_lt_one _))
  simp only [score, add_sub_cancel_left, abs_mul, abs_of_pos ha]
  nlinarith

/-- Either specified presence is nonnegative, nondecreasing and zero at zero. -/
theorem presence_order (saturated : Bool) :
    (∀ r, 0 ≤ r → 0 ≤ presence saturated r) ∧
      MonotoneOn (presence saturated) {r | 0 ≤ r} ∧ presence saturated 0 = 0 := by
  cases saturated
  · exact ⟨fun r hr ↦ hr (), fun _ _ _ _ hrs ↦ hrs (), rfl⟩
  · refine ⟨fun r hr ↦ (Saturation.ratio_bounds (hr ())).1, ?_, ?_⟩
    · exact fun r hr s hs hrs ↦
        Saturation.ratio_strictMono.monotoneOn (hr ()) (hs ()) (hrs ())
    · simp [presence, Saturation.ratio]

/-- Both presence choices have Lipschitz constant one on physical traces. -/
theorem presence_lipschitz (saturated : Bool) :
    LipschitzOnWith 1 (presence saturated) {r | 0 ≤ r} := by
  cases saturated
  · exact (LipschitzWith.eval ()).lipschitzOnWith
  · apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    exact (Saturation.ratio_lipschitz.dist_le_mul (r ()) (hr ()) (s ()) (hs ())).trans
      (by simpa only [NNReal.coe_one, one_mul] using
        (LipschitzWith.eval ()).dist_le_mul r s)

/-- Presence is differentiable at every physical trace, including the zero boundary. -/
theorem presence_deriv (saturated : Bool) (r : Unit → ℝ) (hr : 0 ≤ r) :
    HasFDerivAt (presence saturated)
      ((if saturated then 1 / (1 + r ()) ^ 2 else 1) •
        (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r := by
  cases saturated
  · change HasFDerivAt (fun x : Unit → ℝ ↦ x ())
      (1 • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r
    convert (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := r)
      using 1
    · ext x
      rfl
    · simp
  · change HasFDerivAt (fun x : Unit → ℝ ↦ Saturation.ratio (x ()))
      ((1 / (1 + r ()) ^ 2) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r
    exact
      (Saturation.ratio_deriv (hr ())).comp_hasFDerivAt r
        (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt

/-- The actual physical-domain presence derivative is computed, never supplied. -/
theorem presence_fderiv (saturated : Bool) (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ (presence saturated) {r | 0 ≤ r} r =
      (if saturated then 1 / (1 + r ()) ^ 2 else 1) •
        (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (presence_deriv saturated r hr).hasFDerivWithinAt.fderivWithin
    (orthant_uniqueDiffOn Unit r hr)

/-- The actual presence derivative is Lipschitz on every bounded part of its domain. -/
theorem presence_derivative_regular (saturated : Bool) :
    LipschitzOnBalls (fderivWithin ℝ (presence saturated) {r | 0 ≤ r}) {r | 0 ≤ r} := by
  cases saturated
  · apply balls_of_extension (LocallyLipschitz.const
      (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ))
    intro r hr
    simp only [presence_fderiv false r hr, Bool.false_eq_true, ↓reduceIte, one_smul]
  · let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
    have hf : LocallyLipschitz (fun r : Unit → ℝ ↦
        1 - Saturation.ratio (max (r ()) 0)) := (LocallyLipschitz.const 1).sub
      (ratio_extension.comp (LipschitzWith.eval ()).locallyLipschitz)
    apply balls_of_extension
      (L.lipschitzWith.locallyLipschitz.comp (localLipschitz_real_mul hf hf))
    intro r hr
    rw [presence_fderiv true r hr]
    dsimp [L]
    rw [max_eq_left (show 0 ≤ r () from hr ())]
    congr 1
    unfold Saturation.ratio
    have hd : 1 + r () ≠ 0 := by have := hr (); change 0 ≤ r () at this; linarith
    field_simp [hd]
    ring

/-- Each presence grows no faster than the trace maximum norm. -/
theorem presence_growth (saturated : Bool) : PrimitiveGrowth (presence saturated) {r | 0 ≤ r} := by
  refine ⟨1, by norm_num, fun r hr ↦ ?_⟩
  have h := (presence_lipschitz saturated).dist_le_mul r hr 0 (by simp)
  rw [(presence_order saturated).2.2, dist_zero_right, dist_zero_right] at h
  simp only [NNReal.coe_one, one_mul] at h ⊢
  linarith

/-- Increasing the first signed value strictly increases either read, at every state. -/
theorem score_first_strict {a : ℝ} (ha : 0 < a) (x : ℝ) (v : Values) :
    StrictMono (fun t : ℝ ↦ score a (x, Function.update v 0 (fun _ ↦ t))) := by
  intro r s hrs
  have h := Saturation.tanh_strictMono hrs
  simp [score]
  nlinarith

/-- Increasing the second signed value strictly decreases either read, at every state. -/
theorem score_second_strict {a : ℝ} (ha : 0 < a) (x : ℝ) (v : Values) :
    StrictAnti (fun t : ℝ ↦ score a (x, Function.update v 1 (fun _ ↦ t))) := by
  intro r s hrs
  have h := Saturation.tanh_strictMono hrs
  simp [score]
  nlinarith

/-- Both value coordinates have a fixed read direction, uniformly in activity and other values. -/
theorem score_value_monotone {a : ℝ} (ha : 0 < a) :
    ReadValueMonotone (fun z : NativeReadState 2 Unit ↦ score a z.val) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    have h := (score_first_strict ha x v).monotone hrs
    simpa [score] using h
  · right
    intro x v r s hrs
    have h := (score_second_strict ha x v).antitone hrs
    simpa [score] using h

/-- The score's physical read has at most linear growth, uniformly in both values. -/
theorem score_growth {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit, |score a z.val| ≤ K * (1 + ‖z.val‖) := by
  refine ⟨1 + 2 * a, by positivity, fun z ↦ ?_⟩
  have he := (score_error ha z.val).le
  have hx : |z.val.1| ≤ ‖z.val‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le z.val
  have hs := (abs_add_le (score a z.val - z.val.1) z.val.1)
  rw [sub_add_cancel] at hs
  nlinarith [norm_nonneg z.val]

/-- The physical score has bounded-set Lipschitz constants on the actual read domain. -/
theorem score_bounded_regular (a : ℝ) (R : ℝ) (hR : 0 ≤ R) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun z : NativeReadState 2 Unit ↦ score a z.val)
      {z | ‖z.val‖ ≤ R} := by
  obtain ⟨K, hK⟩ := lipschitzOnBalls_of_locallyLipschitz (score_regular a) univ
    (R + 1) (by linarith)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  change ‖x.val‖ ≤ R at hx
  change ‖y.val‖ ≤ R at hy
  exact hK.dist_le_mul x.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩ y.val ⟨mem_univ _, by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩

end
end MindFormal.PageFamily
