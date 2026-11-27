import MindFormal.Tools.A617Judgment.SupportAffineIdentity

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set A617Judgment.SupportLearning A617Judgment.Episodes
open scoped BigOperators

theorem retained_relation_growth {epsilon m w : ℝ} (he : 0 ≤ epsilon)
    (hm : m ∈ Icc epsilon (3 * epsilon)) (hw : 0 ≤ w)
    (u x r : Fin 7 → ℝ) (W : Fin 7 → Fin 7 → ℝ)
    (hu : ∀ i, |u i| ≤ 131) (hx : ∀ i, |x i| ≤ 2) (hr : ∀ i, |r i| ≤ 2)
    (hW : ∀ i j, |W i j| ≤ 80 + w) (i j : Fin 7) :
    |relationWriter (1/2) m u x r W i j| ≤ 50*epsilon*w+4000*epsilon := by
  have hm0 : 0 ≤ m := he.trans hm.1
  have h := relationWriter_distance (β := 1/2) (X := 2) (A := 0) (δ := 2)
    (dw := 80+w) (du := 131) (Ub := 0) (K := 0)
    (by norm_num) (by norm_num) hm0 (by norm_num) (by norm_num) (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
    u 0 x r 0 0 W 0 hx hr (by simp) (by simpa using hx) (by simpa using hr)
    (by simpa using hW) (by simp) (by simpa using hu) (by simp) i j
  have hz : relationWriter (1/2) m 0 0 0 0 i j=0 := by
    simp [relationWriter,instantForce,instantMatrix]
  rw [hz,sub_zero] at h
  norm_num only [Fintype.card_fin,Nat.cast_ofNat,one_pow,mul_one,one_mul,
    zero_mul,add_zero,zero_add,sub_zero] at h
  have hm' := mul_le_mul_of_nonneg_right hm.2 (by positivity : 0 ≤
    (1-(1/2:ℝ))*2*131+(7*(1-(1/2:ℝ))*2^2+(1/2)*2)*(80+w)+(1/2)*2*2)
  nlinarith [mul_nonneg he hw]

end
end MindFormal.A695GamesRoles
