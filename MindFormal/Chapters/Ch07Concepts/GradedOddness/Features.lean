import MindFormal.Chapters.Ch07Concepts.GradedOddness.Support
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Concepts.GradedOddness
noncomputable section
open Set
open scoped NNReal BigOperators

/-- The common physical-to-feature map and measured attribute counts.
The residual is charged explicitly; frequency alone is not a learned weight. -/
theorem familiar_input_order {A F : Type*} [Fintype F]
    (feature : A → F → Bool) (count : F → ℕ) (input residual : A → ℝ)
    (base weight : ℝ)
    (mapping : ∀ a,input a=base+weight*(∑ j,if feature a j then (count j:ℝ) else 0)+residual a)
    (a b : A)
    (margin : residual a-residual b < weight*((∑ j,if feature b j then (count j:ℝ) else 0)-
      (∑ j,if feature a j then (count j:ℝ) else 0))) : input a < input b := by
  rw [mapping a,mapping b]
  nlinarith

/-- Complete signed support and pool, evaluated on a verified full-drift
reference, imply the exact target order. No target or actual path is supplied. -/
theorem familiar_reference_support {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R0 R1 : LearningReference d H) (i : Fin N) (t : ℝ) :
    let J0 := assembledInputs d (R0.input t) (R0.mode t) (R0.path.IccExtend H.coe_nonneg t)
    let J1 := assembledInputs d (R1.input t) (R1.mode t) (R1.path.IccExtend H.coe_nonneg t)
    let P0 := pool d.activity.σ J0
    let P1 := pool d.activity.σ J1
    d.activity.g ≤ J0 i/P0 → d.activity.g ≤ J1 i/P1 →
    0<P0*(J1 i-J0 i)-J0 i*(P1-P0) → R0.target i t<R1.target i t := by
  intro J0 J1 P0 P1 h0 h1 signed
  have hp0 : 0<P0 := pool_pos _ _ d.activity.σ_pos (fun j ↦ d.transform.nonneg _)
  have hp1 : 0<P1 := pool_pos _ _ d.activity.σ_pos (fun j ↦ d.transform.nonneg _)
  exact (signed_support d.activity.σ d.activity.g J0 J1 i hp0 hp1 h0 h1).2.mpr signed

/-- Sustained complete targets and carried entering activities order the
category input to the learned scale after the stated duration. This derives
the activity envelopes from I, rather than assuming an ordered evocation. -/
theorem durable_reference_gap {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R0 R1 : LearningReference d H) (i : Fin N) {t0 t low high b gap : ℝ}
    (h0 : 0≤t0) (ht : t0≤t) (hH : t≤H)
    (enter : b ≤ R1.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))-
      R0.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
    (lower : ∀ s ∈ Ioc t0 t,low≤R1.target i s)
    (upper : ∀ s ∈ Ioc t0 t,R0.target i s≤high)
    (target_gap : gap≤low-high) :
    b*Real.exp (-d.activity.ν*(t-t0))+gap*(1-Real.exp (-d.activity.ν*(t-t0))) ≤
      R1.path.IccExtend H.coe_nonneg t (.inr (.inl i))-
      R0.path.IccExtend H.coe_nonneg t (.inr (.inl i)) := by
  have hl := (learningReference_activity_bounds R1 i h0 ht hH).1 lower
  have hu := (learningReference_activity_bounds R0 i h0 ht hH).2 upper
  have he := (Real.exp_pos (-d.activity.ν*(t-t0))).le
  have he1 : Real.exp (-d.activity.ν*(t-t0))≤1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg d.activity.ν_pos.le (sub_nonneg.mpr ht)
    nlinarith)
  have hb := mul_le_mul_of_nonneg_right enter he
  have hd := mul_le_mul_of_nonneg_right target_gap (sub_nonneg.mpr he1)
  simp only [referenceActivity] at hl hu
  nlinarith

end
end MindFormal.Concepts.GradedOddness
