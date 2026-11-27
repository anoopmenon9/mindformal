import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- VN1.6's systematic-motion bill is derived from the complete target,
entering activity and whole-bank affine offset. The reference is a verified
solution of every drift; it is not identified with a stochastic mean. -/
theorem reference_score_error {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {t target start dx dT do_ : ℝ}
    (ht : t ∈ Icc (0:ℝ) H)
    (hx : |R.path.IccExtend H.coe_nonneg 0 (.inr (.inl i))-start| ≤ dx)
    (hT : ∀ s ∈ Ioc (0:ℝ) t, |R.target i s-target| ≤ dT)
    (offset : ℝ) (hoffset : |offset| ≤ do_) :
    |R.path.IccExtend H.coe_nonneg t (.inr (.inl i))+offset-
      referenceActivity d.activity.ν target start t| ≤
        Real.exp (-d.activity.ν*t)*dx+(1-Real.exp (-d.activity.ν*t))*dT+do_ ∧
    |R.path.IccExtend H.coe_nonneg t (.inr (.inl i))+offset-
      referenceActivity d.activity.ν target start t| ≤ max dx dT+do_ := by
  have he0 := (Real.exp_pos (-d.activity.ν*t)).le
  have he1 : Real.exp (-d.activity.ν*t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.activity.ν_pos.le) ht.1
  have hlo := (learningReference_activity_bounds R i (c:=target-dT)
    (by norm_num) ht.1 ht.2).1 (fun s hs ↦ by
      have := (abs_le.mp (hT s hs)).1; linarith)
  have hhi := (learningReference_activity_bounds R i (c:=target+dT)
    (by norm_num) ht.1 ht.2).2 (fun s hs ↦ by
      have := (abs_le.mp (hT s hs)).2; linarith)
  simp only [sub_zero,referenceActivity] at hlo hhi ⊢
  obtain ⟨hxlo,hxhi⟩ := abs_le.mp hx
  obtain ⟨holo,hohi⟩ := abs_le.mp hoffset
  have hmullo := mul_le_mul_of_nonneg_right hxlo he0
  have hmulhi := mul_le_mul_of_nonneg_right hxhi he0
  have hb : |R.path.IccExtend H.coe_nonneg t (.inr (.inl i))+offset-
      (target+(start-target)*Real.exp (-d.activity.ν*t))| ≤
      Real.exp (-d.activity.ν*t)*dx+(1-Real.exp (-d.activity.ν*t))*dT+do_ := by
    apply abs_le.mpr
    constructor <;> nlinarith
  refine ⟨hb,hb.trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_max_left dx dT) he0
  have h2 := mul_le_mul_of_nonneg_left (le_max_right dx dT) (sub_nonneg.mpr he1)
  nlinarith

/-- Time normalization leaves the activity rate arbitrary and positive. -/
theorem referenceActivity_rescale (ν target start t : ℝ) :
    referenceActivity ν target start t=referenceActivity 1 target start (ν*t) := by
  simp [referenceActivity]

end
end MindFormal.Logic.Reasoning
