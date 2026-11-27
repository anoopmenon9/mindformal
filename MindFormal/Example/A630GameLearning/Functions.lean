import MindFormal.Example.A640SharedReports.Functions

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set
open scoped NNReal
abbrev Values := Fin 2 → Unit → ℝ

def drive (epsilon u q : ℝ) (v : Values) : ℝ :=
  u + epsilon*q + epsilon*Saturation.ratio u *
    (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))
def driveExtension (epsilon : ℝ) (z : ℝ×ℝ×Values) : ℝ :=
  z.1 + epsilon*z.2.1 + epsilon*Saturation.ratio (max z.1 0) *
    (Saturation.magnitude (z.2.2 0 ()) + Saturation.magnitude (z.2.2 1 ()))
def gain (epsilon : ℝ) (z : Unit → Fin 2 → ℝ) : ℝ :=
  epsilon*A595Trade.Exclusion.gain 1 z
def output (epsilon : ℝ) (z : ℝ×Values) : ℝ := epsilon*z.1+z.2 0 ()-z.2 1 ()
abbrev attention := A640SharedReports.Source.output

theorem drive_extension_local (epsilon : ℝ) : LocallyLipschitz (driveExtension epsilon) := by
  have hu : LocallyLipschitz (fun z : ℝ×ℝ×Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ×ℝ×Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ×ℝ×Values ↦ Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const epsilon)
        (A595Trade.Exclusion.ratio_extension.comp hu)) ((hv 0).add (hv 1)))

theorem drive_regular (epsilon : ℝ) : LipschitzOnBalls
    (fun z : ℝ×ℝ×Values ↦ drive epsilon z.1 z.2.1 z.2.2)
      {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1}:Set ℝ)} := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz (drive_extension_local epsilon) _ R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [drive,driveExtension,max_eq_left hx.1.1,max_eq_left hy.1.1] using hK.dist_le_mul x hx y hy

theorem drive_branch (epsilon q : ℝ) : LipschitzOnBalls
    (fun z : ℝ×Values ↦ drive epsilon z.1 q z.2) {z | 0 ≤ z.1} := by
  have hl := (drive_extension_local epsilon).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hl _ R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [Function.comp_def,drive,driveExtension,
    max_eq_left (show 0 ≤ x.1 from hx.1),max_eq_left (show 0 ≤ y.1 from hy.1)] using
    hK.dist_le_mul x hx y hy

theorem drive_bounds {epsilon u q : ℝ} (he : 0 ≤ epsilon) (hu : 0 ≤ u)
    (hq : q ∈ ({0,1}:Set ℝ)) (v : Values) :
    u ≤ drive epsilon u q v ∧ drive epsilon u q v ≤ u+3*epsilon := by
  have hr := Saturation.ratio_bounds hu
  have hv := PageFamily.value_bounds v
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | rfl <;> norm_num
  have hm := mul_le_mul hr.2.le hv.2.le hv.1 (by norm_num : (0:ℝ) ≤ 1)
  have hn := mul_nonneg hr.1 hv.1
  dsimp [drive]
  constructor <;> nlinarith [mul_nonneg he hn, mul_le_mul_of_nonneg_left hm he,
    mul_nonneg he hq'.1, mul_le_mul_of_nonneg_left hq'.2 he]

theorem drive_order {epsilon : ℝ} (he : 0 < epsilon) :
    (∀ q v, MonotoneOn (fun u ↦ drive epsilon u q v) (Ici 0)) ∧
    (∀ u v, drive epsilon u 0 v < drive epsilon u 1 v) ∧
    (∀ u, 0 ≤ u → ∀ q v w, (∀ b t, |v b t| ≤ |w b t|) →
      drive epsilon u q v ≤ drive epsilon u q w) := by
  refine ⟨?_,?_,?_⟩
  · intro q v u hu w hw huw
    have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
    have h := mul_le_mul_of_nonneg_right hr
      (mul_nonneg he.le (PageFamily.value_bounds v).1)
    dsimp [drive]
    nlinarith
  · intro u v
    dsimp [drive]
    linarith
  · intro u hu q v w h
    have hv := add_le_add
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ())) (abs_nonneg (w 0 ())) (h 0 ()))
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ())) (abs_nonneg (w 1 ())) (h 1 ()))
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg he.le (Saturation.ratio_bounds hu).1)
    dsimp [drive,Saturation.magnitude] at *
    linarith

theorem gain_regular (epsilon : ℝ) : LipschitzOnBalls (gain epsilon) {z | 0 ≤ z} := by
  intro R hR
  obtain ⟨K,hK⟩ := A595Trade.Exclusion.gain_regular 1 R hR
  refine ⟨‖epsilon‖₊*K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [gain,Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_eq_abs,mul_assoc] using
    mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (abs_nonneg epsilon)

theorem gain_bounds {epsilon : ℝ} (he : 0 ≤ epsilon) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    epsilon ≤ gain epsilon z ∧ gain epsilon z ≤ 3*epsilon := by
  have h := A595Trade.Exclusion.gain_bounds (by norm_num : (0:ℝ) ≤ 1) z hz
  dsimp [gain]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 he, mul_le_mul_of_nonneg_left h.2 he]

theorem output_lipschitz (epsilon : ℝ) : LipschitzWith (‖epsilon‖₊+2) (output epsilon) := by
  have hv (b : Fin 2) : LipschitzWith 1 (fun z : ℝ×Values ↦ z.2 b ()) := by
    have hi : LipschitzWith 1 (fun z : ℝ×Values ↦ z.2 b) := by
      simpa only [one_mul,Function.comp_def] using (LipschitzWith.eval b).comp LipschitzWith.prod_snd
    simpa only [one_mul,Function.comp_def] using (LipschitzWith.eval ()).comp hi
  have hu : LipschitzWith ‖epsilon‖₊ (fun z : ℝ×Values ↦ epsilon*z.1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := LipschitzWith.prod_fst.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    simpa only [Real.dist_eq,← mul_sub,abs_mul,coe_nnnorm,Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left h (abs_nonneg epsilon)
  have h := (hu.add (hv 0)).sub (hv 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [output,NNReal.coe_add,NNReal.coe_one,NNReal.coe_ofNat,add_assoc,one_add_one_eq_two]
    using h.dist_le_mul x y

theorem output_growth (epsilon : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit, |output epsilon z.val| ≤ K*(1+‖z.val‖) := by
  refine ⟨(‖epsilon‖₊+2:ℝ≥0),by positivity,fun z ↦ ?_⟩
  have h := (output_lipschitz epsilon).dist_le_mul z.val 0
  simp only [output,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,mul_zero,add_zero,sub_self,
    dist_zero_right,Real.norm_eq_abs] at h
  exact h.trans (by nlinarith [norm_nonneg z.val])

theorem output_value_mono (epsilon : ℝ) :
    ReadValueMonotone (fun z : NativeReadState 2 Unit ↦ output epsilon z.val) := by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    simpa [output] using sub_le_sub_right (add_le_add_left hrs (epsilon*x)) (v 1 ())
  · right
    intro x v r s hrs
    simpa [output] using sub_le_sub_left hrs (epsilon*x+v 0 ())

end
end MindFormal.A630GameLearning.Source
