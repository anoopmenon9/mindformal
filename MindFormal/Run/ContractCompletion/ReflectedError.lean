import MindFormal.Run.RestartedActivity
import MindFormal.Run.SupportHistory

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Equation (1.5), on the original minimally reflected complete history.
The target is the actual full-pool target, including both writers, returned
inputs and pulses. The only frozen quantities belong to the reference. -/
namespace MindFormal.ContractCompletion
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem reflected_error (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t c x₀ d_in d_T b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hc : 0 ≤ c) (hdin : 0 ≤ d_in) (hdT : 0 ≤ d_T) (hb : 0 ≤ b)
    (initial : |mindActivity (R.state a) i-x₀| ≤ d_in)
    (target : ∀ s ∈ Ioc a t, |R.target i s-c| ≤ d_T)
    (innovation : ∀ s ∈ Icc a t,
      |R.driver s.toNNReal (.inr (.inl i))-R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (R.state t) i-referenceActivity R.data.activity.ν c x₀ (t-a)| ≤
      d_in+d_T+4*b := by
  have low : c-d_T ≤ max (c-d_T) 0 := le_max_left _ _
  have lowle : max (c-d_T) 0 ≤ c := max_le (by linarith) hc
  have enc := R.activity_from_bounds i ha hat (le_max_right (c-d_T) 0)
    (show 0 ≤ c+d_T by linarith) (by linarith) hb
    (fun s hs ↦ ⟨max_le (by linarith [(abs_le.mp (target s hs)).1])
      (R.target_bounds i s).1,by linarith [(abs_le.mp (target s hs)).2]⟩) innovation
  have hq0 : 0 ≤ Real.exp (-R.data.activity.ν*(t-a)) := (Real.exp_pos _).le
  have hq1 : Real.exp (-R.data.activity.ν*(t-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [R.data.activity.ν_pos])
  have hi := abs_le.mp initial
  dsimp only [referenceActivity] at enc ⊢
  apply abs_le.mpr
  constructor <;> nlinarith [enc.1,enc.2,
    mul_nonneg (show 0 ≤ 1-Real.exp (-R.data.activity.ν*(t-a)) by linarith) hdT,
    mul_nonneg (show 0 ≤ 1-Real.exp (-R.data.activity.ν*(t-a)) by linarith) hdin]

/-- Unit activity calibration and a matched affine endpoint value contrast
give the source's 2 E_x + d_v bill. No value is held in the actual history. -/
theorem contrast_error (xa xd ra rd va vd vbar Eₓ dᵥ : ℝ)
    (ha : |xa-ra| ≤ Eₓ) (hd : |xd-rd| ≤ Eₓ)
    (hv : |(va-vd)-vbar| ≤ dᵥ) :
    |((xa+va)-(xd+vd))-((ra-rd)+vbar)| ≤ 2*Eₓ+dᵥ := by
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

end
end MindFormal.ContractCompletion
