import MindFormal.Example.A617Judgment.SupportAcquisitionPath
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory Episodes Matrix SlowParameters
open scoped BigOperators
variable {d : ℕ} [NeZero d]

omit [NeZero d]

/-- The strict finite S16--S17 tests. Every bank appearing in these tests
is the computed zero-start averaged block; no actual run is a field. -/
structure AcquisitionCertificate (P : Parameters d) (D : Curriculum P)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (T : ℝ) where
  K : ℝ
  V : ℝ
  X : ℝ
  bx : ℝ
  bw : ℝ
  bv : ℝ
  Kbar : ℝ
  Vbar : ℝ
  z : Atom d → ℝ
  K_pos : 0 < K
  V_pos : 0 < V
  X_nonneg : 0 ≤ X
  bx_pos : 0 < bx
  bw_pos : 0 < bw
  bv_pos : 0 < bv
  Kbar_nonneg : 0 ≤ Kbar
  Vbar_nonneg : 0 ≤ Vbar
  z_pos : ∀ h,0 < z h
  activity_cap : 1-P.activity.g+2*bx ≤ X
  focus_cap : X < P.attention
  saturation : (d+3)*K*X < D.U*P.ε
  relation_reference : ∀ t ∈ Icc 0 T,∀ i j,
    |(P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t (.inl (i,j))| ≤
        Kbar
  value_reference : ∀ t ∈ Icc 0 T,∀ i b,
    |(P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t (.inr (i,b))| ≤
        Vbar
  affine_branch : ∀ t ∈ Icc 0 T,∀ i,
    0 ≤ (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t (.inr (i,0)) ∧
    (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t (.inr (i,0)) ≤ P.Ls
  relation_close : Kbar+P.acquisitionError D Q π
    ((P.slowParameters D).prefixAllowance D.reward Q π P.activity.ν (1-P.activity.g) z)
      T K V X bx bw bv < K
  value_close : Vbar+P.acquisitionError D Q π
    ((P.slowParameters D).prefixAllowance D.reward Q π P.activity.ν (1-P.activity.g) z)
      T K V X bx bw bv < V

namespace AcquisitionCertificate
variable {P : Parameters d} {D : Curriculum P} {Q : Generator (Fin d)} {π : Fin d → ℝ}
    {T : ℝ} (C : AcquisitionCertificate P D Q π T)

def allowance : Atom d → ℝ :=
  (P.slowParameters D).prefixAllowance D.reward Q π P.activity.ν (1-P.activity.g) C.z

theorem allowance_nonneg (h : Atom d) : 0 ≤ C.allowance h := by
  have hA : 0 ≤ 1-P.activity.g := sub_nonneg.mpr P.activity.g_lt_one.le
  exact add_nonneg (mul_nonneg (by norm_num)
    (Quadratic.bound_nonneg _ hA)) (C.z_pos h).le

def error : ℝ := P.acquisitionError D Q π C.allowance T C.K C.V C.X C.bx C.bw C.bv

end AcquisitionCertificate
end
end MindFormal.A617Judgment.SupportLearning
