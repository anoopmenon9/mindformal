import MindFormal.Tools.A630GameLearning.Comparison
import MindFormal.Tools.A617Judgment.SupportWriterBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A630GameLearning
noncomputable section
open Set A617Judgment.SupportLearning A617Judgment.Episodes
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem presence_bounds {z : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) (i : Fin 4) :
    Comparison.presence z i ∈ Icc (1/10:ℝ) (3/10) := by
  fin_cases i <;> norm_num [Comparison.presence] <;> constructor <;> linarith [hz.1,hz.2]

theorem presence_sum (z : ℝ) : ∑ i, Comparison.presence z i = (3/5:ℝ) := by
  norm_num [Comparison.presence,Fin.sum_univ_succ]
  ring

def heldInput (z : ℝ) : Fin 4→ℝ :=
  ![Comparison.presence z 0+1/40,Comparison.presence z 1+1/40,1/8,1/8]

theorem heldInput_bounds {z : ℝ} (hz : z ∈ Icc (-(1/10):ℝ) (1/10)) (i : Fin 4) :
    heldInput z i ∈ Icc (1/8:ℝ) (13/40) := by
  have h0 := presence_bounds hz 0
  have h1 := presence_bounds hz 1
  fin_cases i <;> norm_num [heldInput] <;> constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem relation_growth {epsilon m w : ℝ} (he : epsilon ∈ Icc (0:ℝ) (1/10000000))
    (hm : m ∈ Icc epsilon (3*epsilon)) (hw : 0 ≤ w)
    (u x r : Fin 4→ℝ) (W : Fin 4→Fin 4→ℝ)
    (hu : ∀ i, |u i| ≤ 13/40+3*epsilon)
    (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, |r i| ≤ 1)
    (hW : ∀ i j, |W i j| ≤ w) (i j : Fin 4) :
    |relationWriter (1/2) m u x r W i j| ≤ 2*epsilon+8*epsilon*w := by
  have hm0 : 0 ≤ m := he.1.trans hm.1
  have hh := relationWriter_distance (β:=1/2) (X:=1) (A:=0) (δ:=1)
    (dw:=w) (du:=13/40+3*epsilon) (Ub:=0) (K:=0)
    (by norm_num) (by norm_num) hm0 (by norm_num) (by norm_num) hw
    (by linarith [he.1]) (by norm_num) (by norm_num)
    u 0 x r 0 0 W 0 hx hr (by simp) (by simpa using hx) (by simpa using hr)
    (by simpa using hW) (by simp) (by simpa using hu) (by simp) i j
  have hzero : relationWriter (1/2) m 0 0 0 0 i j = 0 := by
    simp [relationWriter,instantForce,instantMatrix]
  rw [hzero,sub_zero] at hh
  norm_num only [Fintype.card_fin,Nat.cast_ofNat,one_pow,mul_one,one_mul,zero_mul,
    add_zero,zero_add,sub_zero] at hh
  have hfac : 0 ≤ (1-(1/2:ℝ))*(13/40+3*epsilon)+(4*(1-(1/2:ℝ))+1/2)*w+1/2 := by
    nlinarith [he.1]
  have hmul := mul_le_mul_of_nonneg_right hm.2 hfac
  have he2 := mul_le_mul_of_nonneg_left he.2 he.1
  have hew := mul_nonneg he.1 hw
  nlinarith [he.1]

end
end MindFormal.A630GameLearning
