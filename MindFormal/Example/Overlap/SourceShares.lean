import MindFormal.Example.Overlap.SourceDynamics
import MindFormal.Tools.ReflectedLinear.Signed
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The exact source-share identity and the strictly negative private
feedforward margin. All associate activities remain in the common pool. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def sourceDShare (A : ℝ) : ℝ := (11/10)/(A+11/10)

theorem source_d_share_bounds {A : ℝ} (hA : A ∈ Icc (19/20 : ℝ) (107/100)) :
    1/2 ≤ sourceDShare A ∧ sourceDShare A ≤ 22/41 := by
  have hp : 0 < A+11/10 := by linarith [hA.1]
  unfold sourceDShare
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [hA.2]
  · apply (div_le_iff₀ hp).mpr
    linarith [hA.1]

theorem source_competitor_identity (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t (d.castLE (by decide : 4 ≤ 9)) =
      sourceDShare A*sourceS d A t+(3/50)*(2*sourceDShare A-1)*(1-Real.exp (-t)) := by
  let F := fun s ↦ nineFlow (nineCue d A) s (d.castLE (by decide : 4 ≤ 9))-
    sourceDShare A*sourceS d A s
  let c := (3/50)*(2*sourceDShare A-1)
  have hc : ContinuousOn F (Icc 0 H) := by
    unfold F sourceS
    have hh := nine_flow_continuous (nineCue d A)
    fun_prop
  have hder (s : ℝ) (hs : s ∈ Ico (0 : ℝ) H) :
      HasDerivWithinAt F (c-F s) (Ici s) s := by
    have hD := nine_flow_derivative (nineCue d A) (d.castLE (by decide : 4 ≤ 9)) hs
    have hD' := source_target_active d hA ⟨hs.1,hs.2.le⟩
      (i := d.castLE (by decide : 4 ≤ 9)) d.isLt (by rw [nine_cue_competitor d hd]; norm_num)
    rw [hD',nine_cue_competitor d hd] at hD
    have hS := source_s_derivative d hd hA hs
    convert hD.sub (hS.const_mul (sourceDShare A)) using 1
    dsimp only [F,c]
    have ha : A+11/10 ≠ 0 := by linarith [hA.1]
    have hcanc : sourceDShare A*(A+11/10) = 11/10 := div_mul_cancel₀ _ ha
    have hcan : sourceDShare A*((A+11/10)/sourcePool d A s) = (11/10)/sourcePool d A s := by
      rw [← mul_div_assoc,hcanc]
    nlinarith [hcan]
  have hi := ReflectedLinear.signed_constant_response F hc hder ht
  have hzero : F 0 = 0 := by norm_num [F,sourceS,nine_flow_initial]
  rw [hzero] at hi
  simp only [zero_sub,sub_zero] at hi
  dsimp only [F,c] at hi
  nlinarith

theorem source_activity_upper (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t 0 ≤ (22/41)*sourceS d A t+(3/50)*(44/41-1) ∧
    nineFlow (nineCue d A) t (d.castLE (by decide : 4 ≤ 9)) ≤
      (22/41)*sourceS d A t+(3/50)*(44/41-1) := by
  have hi := source_competitor_identity d hd hA ht
  have hs := source_d_share_bounds hA
  have hS : 0 ≤ sourceS d A t := add_nonneg (nine_flow_nonnegative _ _ _) (nine_flow_nonnegative _ _ _)
  have hpS := mul_le_mul_of_nonneg_right hs.2 hS
  have hqS : (1-sourceDShare A)*sourceS d A t ≤ (22/41)*sourceS d A t :=
    mul_le_mul_of_nonneg_right (by linarith [hs.1]) hS
  have he0 := (Real.exp_pos (-t)).le
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hc : 0 ≤ (3/50)*(2*sourceDShare A-1) := by nlinarith [hs.1]
  have hce := mul_nonneg hc he0
  have hcd := mul_nonneg hc (sub_nonneg.mpr he1)
  have hsplit : sourceS d A t = nineFlow (nineCue d A) t 0+
      nineFlow (nineCue d A) t (d.castLE (by decide : 4 ≤ 9)) := rfl
  constructor <;> nlinarith [hs.2]

theorem private_feedforward_gap (d : Fin 4) (hd : 0 < d.val) {A t : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (ht : t ∈ Icc (0 : ℝ) H) :
    nineFlow (nineCue d A) t 0+1/1000 < (3/50)*sourcePool d A t ∧
    nineFlow (nineCue d A) t (d.castLE (by decide : 4 ≤ 9))+1/1000 < (3/50)*sourcePool d A t := by
  have hu := source_activity_upper d hd hA ht
  have hS := source_s_bound d hd hA ht
  have hP := pool_ge_source_s d hd hA (t := t)
  constructor <;> nlinarith [hA.1]

end
end MindFormal.OverlapSource
