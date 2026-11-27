import MindFormal.Example.A695LearningValue.LearningRecallEstimate
import MindFormal.Example.A695LearningValue.LearningLimit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory Filter Topology A595Carried.Omission

def recallStep (n : ℕ) : ℝ := (n : ℝ)+1
def recallM (n : ℕ) : ℝ := Real.exp (-recallStep n)

def recallParameters (n : ℕ) : Parameters where
  m := recallM n
  β := 1/2
  α := recallM n
  m_pos := Real.exp_pos _
  m_lt_one := Real.exp_lt_one_iff.mpr (by
    have hh : 0 < recallStep n := by unfold recallStep; positivity
    linarith)
  β_pos := by norm_num
  β_lt_one := by norm_num
  α_nonneg := (Real.exp_pos _).le

def recallH (a L : ℝ) (n : ℕ) : ℝ := a+4*recallStep n+L
def recallRadius (a L : ℝ) (n : ℕ) : ℝ := recallH a L n+2*recallStep n
def recallK (a L : ℝ) (n : ℕ) : ℝ :=
  16*recallM n*recallH a L n+2*(recallM n)^3*recallRadius a L n

theorem recallStep_tendsto : Tendsto recallStep atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem recallM_tendsto : Tendsto recallM atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp recallStep_tendsto)

theorem recall_exp_mul (n k : ℕ) :
    Real.exp (-((k : ℝ)*recallStep n))=(recallM n)^k := by
  rw [recallM,← Real.exp_nat_mul]
  congr 1
  ring

theorem recall_half_exp_tendsto :
    Tendsto (fun n ↦ Real.exp (-recallStep n/2)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (1/2)
    (by norm_num)).comp recallStep_tendsto
  simpa only [Function.comp_def,Real.rpow_zero,one_mul,
    show ∀ x : ℝ,-(1/2)*x= -x/2 by intro x; ring]
    using hh

theorem recall_half_exp_linear (a L : ℝ) :
    Tendsto (fun n ↦ Real.exp (-recallStep n/2)*recallH a L n) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1/2)
    (by norm_num)).comp recallStep_tendsto
  simp only [Function.comp_def,Real.rpow_one] at hh
  convert (recall_half_exp_tendsto.mul_const (a+L)).add (hh.const_mul 4) using 1
  · funext n
    unfold recallH
    ring_nf
  · norm_num

/-- An explicit growing blank and original-noise corridor have a
vanishing error after division by the retained activity scale. The raw
relation cap is sufficient; no fixed-horizon estimate is used at infinity. -/
theorem recall_error_tendsto (a L γ C : ℝ) :
    Tendsto (fun n ↦
      (probeTargetBill (recallParameters n) C (recallK a L n)
        (γ*recallM n*recallRadius a L n) ((recallM n)^3*recallRadius a L n)
        (4*recallStep n) L (recallH a L n)+
        (2*recallK a L n+Real.exp (-(2*recallStep n)))*
          (2*Real.exp (-recallStep n)+16*(γ*recallM n*recallRadius a L n)))/
          recallM n) atTop (𝓝 0) := by
  let f := fun n ↦ Real.exp (-recallStep n/2)
  let m := recallM
  let h := recallH a L
  let r := recallRadius a L
  let k := fun n ↦ 16*h n+2*(m n)^2*r n
  let e := fun n ↦ 8*k n+m n+2*γ*r n+(m n)^3
  have hf : Tendsto f atTop (𝓝 0) := recall_half_exp_tendsto
  have hm : Tendsto m atTop (𝓝 0) := recallM_tendsto
  have hfh : Tendsto (fun n ↦ f n*h n) atTop (𝓝 0) := recall_half_exp_linear a L
  have hfr : Tendsto (fun n ↦ f n*r n) atTop (𝓝 0) := by
    have hh := recall_half_exp_linear 0 0
    convert hfh.add (hh.const_mul (1/2)) using 1
    · funext n
      unfold f h r recallRadius recallH
      ring
    · norm_num
  have hfk : Tendsto (fun n ↦ f n*k n) atTop (𝓝 0) := by
    convert (hfh.const_mul 16).add (((hm.pow 2).mul hfr).const_mul 2) using 1
    · funext n; dsimp only [k]; ring
    · norm_num
  have hfe : Tendsto (fun n ↦ f n*e n) atTop (𝓝 0) := by
    convert (((hfk.const_mul 8).add (hf.mul hm)).add (hfr.const_mul (2*γ))).add
      (hf.mul (hm.pow 3)) using 1
    · funext n; dsimp only [e]; ring
    · norm_num
  have hfm : ∀ n, m n=f n*f n := by
    intro n
    dsimp only [m,f,recallM]
    rw [← Real.exp_add]
    congr 1
    ring_nf
  have ht := (((((hfk.const_mul 34).add ((hf.mul hm).const_mul 3)).add
      (hfr.const_mul (6*γ))).mul hfh).add
      ((hm.mul (hf.mul hfr)).add
        (((((recall_half_exp_linear 0 0).const_mul 1).add (hf.const_mul 2)).mul
          (hf.mul (hm.pow 7))).add ((hm.pow 4).const_mul L)))).const_mul 2
  have hu := (((ht.add ((hf.mul hfe).const_mul C)).add
      ((hfk.mul hfe).const_mul 2)).add ((hf.mul hfk).const_mul (4*C))).add hm
  have hv := ((hfk.const_mul 2).add (hf.mul hm)).mul
    ((hf.const_mul 2).add (hfr.const_mul (16*γ)))
  convert hu.add hv using 1
  · funext n
    dsimp only [probeTargetBill,probeLinkBill,probeStateBill,recallParameters]
    have h4 := recall_exp_mul n 4
    have h8 := recall_exp_mul n 8
    have h2 := recall_exp_mul n 2
    norm_num only [Nat.cast_ofNat] at h4 h8 h2
    rw [h4,show -2*(4*recallStep n)= -(8*recallStep n) by ring,h8,h2]
    dsimp only [k,e,f,m,h,r,recallK,recallRadius,recallH,recallM]
    field_simp [ne_of_gt (Real.exp_pos (-recallStep n))]
    rw [show Real.exp (-recallStep n)=
      Real.exp (-recallStep n/2)*Real.exp (-recallStep n/2) from hfm n]
    ring_nf
  · norm_num

end
end MindFormal.A695LearningValue.LearningLeading
