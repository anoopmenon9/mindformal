import MindFormal.Example.A617Choice.TrainingAcquisitionPath
import MindFormal.Example.A617Choice.TrainingNoise

set_option linter.style.header false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set A617Judgment.Episodes
open scoped NNReal
variable {d : ℕ}

/-- Numerical RT1.12--13 tests on the computed zero-start reference.
There is no native state, acquired bank, winner or successful event in
these data. Nonemptiness is a separate construction obligation. -/
structure TrainingCertificate (P : Parameters d) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (T : ℝ) where
  U : ℝ
  D : ℝ
  εA : ℝ
  X : ℝ
  K : ℝ
  V : ℝ
  bx : ℝ
  bw : ℝ
  bv : ℝ
  Kbar : ℝ
  Vbar : ℝ
  z : Training.Block.Atom d → ℝ
  U_pos : 0 < U
  D_nonneg : 0 ≤ D
  εA_pos : 0 < εA
  X_nonneg : 0 ≤ X
  K_pos : 0 < K
  V_pos : 0 < V
  bx_pos : 0 < bx
  bw_pos : 0 < bw
  bv_pos : 0 < bv
  Kbar_nonneg : 0 ≤ Kbar
  Vbar_nonneg : 0 ≤ Vbar
  z_pos : ∀ h, 0 < z h
  reward_bounds : ∀ b i, 0 ≤ reward b i ∧ reward b i ≤ D
  activity_cap : 1 - P.base.activity.g + 2 * bx ≤ X
  saturation : (d + 3 : ℝ) * K * X < U * P.ε₀
  relation_reference : ∀ t ∈ Icc 0 T, ∀ i j,
    |(block P U).reference reward Q π P.base.activity.ν (1 - P.base.activity.g) t (.inl (i,
      j))| ≤ Kbar
  value_reference : ∀ t ∈ Icc 0 T, ∀ i b,
    |(block P U).reference reward Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr (i,
      b))| ≤ Vbar
  affine_branch : ∀ t ∈ Icc 0 T, ∀ i,
    0 ≤ (block P U).reference reward Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr (i, 0)) ∧
    (block P U).reference reward Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr (i, 0)) ≤ P.L
  relation_close : Kbar + acquisitionError P reward Q π
    ((block P U).prefixAllowance reward Q π P.base.activity.ν (1 - P.base.activity.g) z)
      T U D εA (εA / P.dp) X K V bx bw bv < K
  value_close : Vbar + acquisitionError P reward Q π
    ((block P U).prefixAllowance reward Q π P.base.activity.ν (1 - P.base.activity.g) z)
      T U D εA (εA / P.dp) X K V bx bw bv < V

namespace TrainingCertificate
variable {P : Parameters d} {reward : Fin 2 → Fin d → ℝ} {Q : Generator (Fin d)}
  {π : Fin d → ℝ} {T : ℝ} (C : TrainingCertificate P reward Q π T)

def allowance : Training.Block.Atom d → ℝ :=
  (block P C.U).prefixAllowance reward Q π P.base.activity.ν (1 - P.base.activity.g) C.z

theorem allowance_nonneg (h : Training.Block.Atom d) : 0 ≤ C.allowance h := by
  have hA : 0 ≤ 1 - P.base.activity.g := sub_nonneg.mpr P.base.activity.g_lt_one.le
  exact add_nonneg (mul_nonneg (by norm_num)
    (Quadratic.bound_nonneg _ hA)) (C.z_pos h).le

def error : ℝ := acquisitionError P reward Q π C.allowance
  T C.U C.D C.εA (C.εA / P.dp) C.X C.K C.V C.bx C.bw C.bv

def price (q : ℝ≥0) : ℝ :=
  min 1 ((block P C.U).occupationFailure reward Q π P.base.activity.ν
    (1 - P.base.activity.g) T q C.z + trainingNoisePrice P T C.bx C.bw C.bv)

end TrainingCertificate
end
end MindFormal.A617Choice.TrainingFamily
