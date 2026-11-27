import MindFormal.Example.A595Trade.Functions
import MindFormal.Tools.A640SharedReports.AcquisitionConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set
open scoped NNReal
abbrev Values:=Fin 2→Unit→ℝ

def drive (epsilon u q:ℝ) (v:Values):ℝ:=
  u*(1+epsilon*(Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())))+epsilon*q
def gain (epsilon:ℝ) (z:Unit→Fin 2→ℝ):ℝ:=
  teachingGain*A595Trade.Exclusion.gain epsilon z
def output (epsilon:ℝ) (z:ℝ×Values):ℝ:=z.1+epsilon*(z.2 0 ()-z.2 1 ())

theorem drive_local (epsilon:ℝ):LocallyLipschitz
    (fun z:ℝ×ℝ×Values ↦ drive epsilon z.1 z.2.1 z.2.2):=by
  have hu:LocallyLipschitz (fun z:ℝ×ℝ×Values ↦ z.1):=LipschitzWith.prod_fst.locallyLipschitz
  have hq:LocallyLipschitz (fun z:ℝ×ℝ×Values ↦ z.2.1):=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b:Fin 2):LocallyLipschitz (fun z:ℝ×ℝ×Values ↦ Saturation.magnitude (z.2.2 b ())):=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (localLipschitz_real_mul hu ((LocallyLipschitz.const 1).add
    (localLipschitz_real_mul (LocallyLipschitz.const epsilon) ((hv 0).add (hv 1))))).add
      (localLipschitz_real_mul (LocallyLipschitz.const epsilon) hq)

theorem drive_bounds {epsilon u q:ℝ} (he:0 ≤ epsilon) (hu:0 ≤ u)
    (hq:q∈({0,1}:Set ℝ)) (v:Values):
    u ≤ drive epsilon u q v ∧ drive epsilon u q v ≤ (1+2*epsilon)*u+epsilon:=by
  have hv:=PageFamily.value_bounds v
  have hq':0 ≤ q ∧ q ≤ 1:=by rcases hq with rfl | rfl <;> norm_num
  unfold drive
  constructor <;> nlinarith [mul_nonneg hu hv.1,
    mul_le_mul_of_nonneg_left hv.2.le (mul_nonneg he hu),
    mul_nonneg he hq'.1,mul_le_mul_of_nonneg_left hq'.2 he]

theorem drive_order {epsilon:ℝ} (he:0 < epsilon):
    (∀ q v,MonotoneOn (fun u ↦ drive epsilon u q v) (Ici 0)) ∧
    (∀ u v,drive epsilon u 0 v < drive epsilon u 1 v) ∧
    (∀ u,0 ≤ u → ∀ q v w,(∀ b t,|v b t| ≤ |w b t|) →
      drive epsilon u q v ≤ drive epsilon u q w):=by
  refine ⟨?_,?_,?_⟩
  · intro q v u _ w _ huw
    unfold drive
    apply add_le_add (mul_le_mul_of_nonneg_right huw ?_) le_rfl
    nlinarith [(PageFamily.value_bounds v).1]
  · intro u v
    unfold drive
    linarith
  · intro u hu q v w h
    have hv:=add_le_add
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ())) (abs_nonneg (w 0 ())) (h 0 ()))
      (Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ())) (abs_nonneg (w 1 ())) (h 1 ()))
    simp only [drive,Saturation.magnitude]
    have hh:=mul_le_mul_of_nonneg_left hv (mul_nonneg hu he.le)
    nlinarith only [hh]

theorem gain_regular (epsilon:ℝ):LipschitzOnBalls (gain epsilon) {z | 0 ≤ z}:=by
  intro R hR
  obtain ⟨K,hK⟩:=A595Trade.Exclusion.gain_regular epsilon R hR
  refine ⟨‖teachingGain‖₊*K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simpa only [gain,Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,coe_nnnorm,
    Real.norm_eq_abs,mul_assoc] using
    mul_le_mul_of_nonneg_left (hK.dist_le_mul x hx y hy) (abs_nonneg teachingGain)

theorem gain_bounds {epsilon:ℝ} (he:0 ≤ epsilon) (z:Unit→Fin 2→ℝ) (hz:0 ≤ z):
    teachingGain ≤ gain epsilon z ∧ gain epsilon z ≤ teachingGain*(1+2*epsilon):=by
  have hh:=A595Trade.Exclusion.gain_bounds he z hz
  exact ⟨by simpa [gain] using mul_le_mul_of_nonneg_left hh.1 teachingGain_positive.le,
    mul_le_mul_of_nonneg_left hh.2 teachingGain_positive.le⟩

theorem output_lipschitz (epsilon:ℝ):
    LipschitzWith (1+2*‖epsilon‖₊) (output epsilon):=by
  have hv (b:Fin 2):LipschitzWith 1 (fun z:ℝ×Values ↦ z.2 b ()):=
    by
      have hi:LipschitzWith 1 (fun z:ℝ×Values ↦ z.2 b):=by
        simpa only [one_mul,Function.comp_def] using (LipschitzWith.eval b).comp LipschitzWith.prod_snd
      simpa only [one_mul,Function.comp_def] using (LipschitzWith.eval ()).comp hi
  have hs:=(hv 0).sub (hv 1)
  have he:LipschitzWith (2*‖epsilon‖₊)
      (fun z:ℝ×Values ↦ epsilon*(z.2 0 ()-z.2 1 ())):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh:=hs.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_one] at hh
    simp only [Real.dist_eq,← mul_sub,abs_mul,NNReal.coe_mul,NNReal.coe_ofNat,
      coe_nnnorm,Real.norm_eq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg epsilon)]
  have hf:LipschitzWith 1 (fun z:ℝ×Values ↦ z.1):=LipschitzWith.prod_fst
  exact hf.add he

theorem output_growth (epsilon:ℝ):
    ∃ K:ℝ,0 ≤ K ∧ ∀ z:NativeReadState 2 Unit,|output epsilon z.val| ≤ K*(1+‖z.val‖):=by
  refine ⟨(1+2*‖epsilon‖₊:ℝ≥0),by positivity,fun z ↦ ?_⟩
  have hb:|output epsilon z.val| ≤ (1+2*‖epsilon‖₊:ℝ≥0)*‖z.val‖:=by
    simpa only [Real.dist_eq,output,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,
      sub_self,mul_zero,add_zero,sub_zero,dist_zero_right,Real.norm_eq_abs] using
      (output_lipschitz epsilon).dist_le_mul z.val 0
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg z.val]) (by positivity))

theorem output_value_mono {epsilon:ℝ} (he:0 ≤ epsilon):
    ReadValueMonotone (fun z:NativeReadState 2 Unit ↦ output epsilon z.val):=by
  intro b t
  cases t
  fin_cases b
  · left
    intro x v r s hrs
    simpa [output] using add_le_add (le_refl (x:ℝ))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hrs (v 1 ())) he)
  · right
    intro x v r s hrs
    simpa [output] using add_le_add (le_refl (x:ℝ))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hrs (v 0 ())) he)

end
end MindFormal.A640SharedReports.Source
