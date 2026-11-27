import MindFormal.Run.RestartedActivity
import MindFormal.Chapters.Ch10.ResponseAlgebra
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- FR7 on the original run, at an arbitrary attained phase start. The
target is the full normalized target, and the innovation is its original
increment. Reflection introduces the factor two, including at zero. -/
theorem PhysicalGlobalData.phase_activity_error (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) {a t z target d0 dT b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (_hz : 0 ≤ z) (hT : 0 ≤ target) (_hd0 : 0 ≤ d0) (hdT : 0 ≤ dT) (hb : 0 ≤ b)
    (hstart : |mindActivity (G.state a) i-z| ≤ d0)
    (htarget : ∀ r ∈ Ioc a t, |G.target i r-target| ≤ dT)
    (hnoise : ∀ r ∈ Icc a t, |G.driver r.toNNReal (.inr (.inl i))-
      G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state t) i-referenceActivity G.data.activity.ν target z (t-a)| ≤
      d0*Real.exp (-G.data.activity.ν*(t-a))+
      dT*(1-Real.exp (-G.data.activity.ν*(t-a)))+2*b := by
  have he0 := (Real.exp_pos (-G.data.activity.ν*(t-a))).le
  have he1 : Real.exp (-G.data.activity.ν*(t-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos])
  have hen : 0 ≤ 1-Real.exp (-G.data.activity.ν*(t-a)) := sub_nonneg.mpr he1
  have ht0 : ∀ r, 0 ≤ G.target i r := fun r ↦ (G.target_bounds i r).1
  have hc := G.activity_from_bounds i (lo := max (target-dT) 0) (hi := target+dT)
    ha hat (le_max_right _ _) (by linarith)
    (max_le (by linarith) (by linarith)) hb (by
      intro r hr
      exact ⟨max_le (by linarith [(abs_le.mp (htarget r hr)).1]) (ht0 r),
        by linarith [(abs_le.mp (htarget r hr)).2]⟩) hnoise
  have hl := mul_le_mul_of_nonneg_right (le_max_left (target-dT) 0) hen
  have hsL := mul_le_mul_of_nonneg_right (abs_le.mp hstart).1 he0
  have hsU := mul_le_mul_of_nonneg_right (abs_le.mp hstart).2 he0
  rw [abs_le]
  dsimp only [referenceActivity] at hc ⊢
  constructor <;> nlinarith [hc.1, hc.2]

/-- A whole-experiment innovation allowance b gives a phase allowance 2b,
so the exact FR7 reflected charge becomes 4b. -/
theorem phase_increment_of_absolute {M : ℝ → ℝ} {a t b : ℝ}
    (hM : ∀ r ∈ Icc a t, |M r| ≤ b) (hat : a ≤ t) :
    ∀ r ∈ Icc a t, |M r-M a| ≤ 2*b := by
  intro r hr
  exact (abs_sub _ _).trans (by linarith [hM r hr, hM a ⟨le_rfl, hat⟩])

/-- Constant-zero targets during the rating bridge decay the attained
answer activity; no state coordinate is reset at either endpoint. -/
theorem PhysicalGlobalData.rating_bridge_error (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) {a t z d0 dT b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (_hz : 0 ≤ z) (_hd0 : 0 ≤ d0) (hdT : 0 ≤ dT) (hb : 0 ≤ b)
    (hstart : |mindActivity (G.state a) i-z| ≤ d0)
    (htarget : ∀ r ∈ Ioc a t, |G.target i r| ≤ dT)
    (hnoise : ∀ r ∈ Icc a t, |G.driver r.toNNReal (.inr (.inl i))-
      G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state t) i-z*Real.exp (-G.data.activity.ν*(t-a))| ≤
      d0*Real.exp (-G.data.activity.ν*(t-a))+
      dT*(1-Real.exp (-G.data.activity.ν*(t-a)))+2*b := by
  simpa only [referenceActivity, zero_add, sub_zero] using
    G.phase_activity_error i ha hat _hz (le_refl 0) _hd0 hdT hb hstart
      (by simpa only [sub_zero] using htarget) hnoise

/-- Moving a nonnegative target or start upward moves the entire
comparison upward at each nonnegative elapsed time. This justifies FR9's
compact-support endpoint checks, without optimizing over future runs. -/
theorem referenceActivity_mono_parameters {ν t a a' z z' : ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (ha : a ≤ a') (_hz : z ≤ z') :
    referenceActivity ν a z t ≤ referenceActivity ν a' z' t := by
  have he : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr he)
  have h2 := mul_le_mul_of_nonneg_right _hz (Real.exp_pos (-ν*t)).le
  dsimp only [referenceActivity]
  nlinarith

end
end MindFormal
