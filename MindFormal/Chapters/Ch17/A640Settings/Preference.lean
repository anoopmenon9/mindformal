import MindFormal.Chapters.Ch17.A640Settings.HeldValues
import MindFormal.Run.A641Practice.Writers
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- MS1.5's opposite early opponent reads at held presence and equal
constant delivery, with every other primitive fixed. Positive rates
cancel only from the compatible instantaneous point equations. -/
@[clause "19.64" 6]
theorem result_19_64_6_L646 {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (η' : Fin n → ℝ)
    (A' : InstanceAdmission {I with η := η'}) {a : T}
    (lo : ValueComparison I a) (hi : ValueComparison {I with η := η'} a)
    (hk : ∀ z, I.response z = z) (F : Fin N → ℝ) (hF : ∀ j, 0 ≤ F j)
    (i : Fin N) (bp bm : Fin n) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 < K)
    (hFH : 0 < F i*H) (hΩ : 0 < ∑ j, F j^2)
    (hClo : ∀ w ∈ Icc 0 H, ∀ j, I.presence (mindTrace (lo.path w) j) = F j)
    (hChi : ∀ w ∈ Icc 0 H, ∀ j, I.presence (mindTrace (hi.path w) j) = F j)
    (hDlo : ∀ w ∈ Icc 0 H, ∀ j, assembledPresenceRate I.drift (lo.path w) j = 0)
    (hDhi : ∀ w ∈ Icc 0 H, ∀ j, assembledPresenceRate I.drift (hi.path w) j = 0)
    (hzeroLo : ∀ j b, mindValue (lo.path 0) j b a = 0)
    (hzeroHi : ∀ j b, mindValue (hi.path 0) j b a = 0)
    (hdeliveryLo : ∀ w ∈ Icc 0 H, ∀ b, I.drift.reward (lo.input w) b = K)
    (hdeliveryHi : ∀ w ∈ Icc 0 H, ∀ b, I.drift.reward (hi.input w) b = K)
    (hlow : I.η bp < I.η bm) (hhigh : I.η bm < η' bp) (hminus : η' bm = I.η bm) :
    mindValue (lo.path H) i bp a-mindValue (lo.path H) i bm a < 0 ∧
    0 < mindValue (hi.path H) i bp a-mindValue (hi.path H) i bm a ∧
    (∀ u q s, assembledDrift ({I with η := η'} : EquationInstance N n T Λ J).drift u q s = 0 ↔
      assembledDrift I.drift u q s = 0) := by
  have hHp : 0 < H := by nlinarith [hF i]
  have hFi : 0 < F i := by nlinarith
  have hscale : 0 < (∑ j, F j^2)/I.τ a*H := by
    exact mul_pos (div_pos hΩ (A.horizon_positive a)) hHp
  have hcoef : 0 < I.τ a*F i*K/(∑ j, F j^2) :=
    div_pos (mul_pos (mul_pos (A.horizon_positive a) hFi) hK) hΩ
  have hlo (b : Fin n) := held_value_curve A lo hk F b hH hClo hDlo hΩ
    (fun j ↦ hzeroLo j b) (fun w hw ↦ hdeliveryLo w hw b) i
  have hhi (b : Fin n) := held_value_curve A' hi hk F b hH hChi hDhi hΩ
    (fun j ↦ hzeroHi j b) (fun w hw ↦ hdeliveryHi w hw b) i
  have hel : Real.exp (-(I.η bm*(∑ j, F j^2)/I.τ a)*H) <
      Real.exp (-(I.η bp*(∑ j, F j^2)/I.τ a)*H) := by
    apply Real.exp_lt_exp.mpr
    have hh := mul_lt_mul_of_pos_right hlow hscale
    simpa only [div_eq_mul_inv, mul_assoc, neg_mul] using neg_lt_neg hh
  have heh : Real.exp (-(η' bp*(∑ j, F j^2)/I.τ a)*H) <
      Real.exp (-(I.η bm*(∑ j, F j^2)/I.τ a)*H) := by
    apply Real.exp_lt_exp.mpr
    have hh := mul_lt_mul_of_pos_right hhigh hscale
    simpa only [div_eq_mul_inv, mul_assoc, neg_mul] using neg_lt_neg hh
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo bp, hlo bm]
    nlinarith only [mul_pos hcoef (sub_pos.mpr hel)]
  · rw [hhi bp, hhi bm]
    dsimp only
    rw [hminus]
    nlinarith only [mul_pos hcoef (sub_pos.mpr heh)]
  · intro u q s
    exact A641Practice.learning_rate_point_balance I.drift u q s η'
      A.learning_positive A'.learning_positive

end
end MindFormal.A640Settings
