import MindFormal.Run.RestartedActivity
import MindFormal.Tools.A695LogicPaper.TC7StrictBarrier

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A constant-target comparison pays the entering discrepancy and the
actual original innovation. The physical trajectory is never reset. -/
theorem native_activity_constant_tube (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t c x0 δ δ0 b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hδ : 0 ≤ δ) (hδ0 : 0 ≤ δ0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hstart : |mindActivity (G.state a) i-x0| ≤ δ0)
    (hT : ∀ s∈Ioc a (a+t),|G.target i s-c| ≤ δ)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+t),
      |G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state (a+t)) i-referenceActivity G.data.activity.ν c x0 t| ≤
      δ0+δ+4*b := by
  have hξ : ∀ s∈Icc a (a+t),
      |G.driver s.toNNReal (.inr (.inl i))-
        G.driver a.toNNReal (.inr (.inl i))| ≤ 2*b := by
    intro s hs
    exact (abs_sub _ _).trans (by
      linarith [hnoise s ⟨ha.trans hs.1,hs.2⟩,
        hnoise a ⟨ha,le_add_of_nonneg_right ht⟩])
  have hl := G.activity_from_bounds i ha (le_add_of_nonneg_right ht)
    (lo:=max (c-δ) 0) (hi:=c+δ) (le_max_right _ _) (by linarith)
    (max_le (by linarith) (by linarith))
    (by positivity) (fun s hs ↦ by
      have h := abs_le.mp (hT s hs)
      exact ⟨max_le (by linarith) (G.target_bounds i s).1,by linarith⟩) hξ
  have he0 : 0 ≤ Real.exp (-G.data.activity.ν*t) := (Real.exp_pos _).le
  have he1 : Real.exp (-G.data.activity.ν*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos])
  have hslo := mul_le_mul_of_nonneg_right (abs_le.mp hstart).1 he0
  have hshi := mul_le_mul_of_nonneg_right (abs_le.mp hstart).2 he0
  have hδb := mul_nonneg hδ he0
  have hδ0b := mul_le_mul_of_nonneg_left he1 hδ0
  simp only [referenceActivity,add_sub_cancel_left] at hl ⊢
  have hlow : c-δ+(mindActivity (G.state a) i-(c-δ))*
      Real.exp (-G.data.activity.ν*t) ≤
      max (c-δ) 0+(mindActivity (G.state a) i-max (c-δ) 0)*
        Real.exp (-G.data.activity.ν*t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left (c-δ) 0))
      (sub_nonneg.mpr he1)]
  rw [abs_le]
  constructor <;> nlinarith [hl.1,hl.2]

/-- A quantitative feedback estimate closes its own finite native tube.
The closure is obtained by continuity and a strict first-exit argument. -/
theorem native_activity_feedback_tube {K : Type*} [Finite K]
    (G : PhysicalGlobalData N n T Λ) (index : K → Fin N) (c x0 : K → ℝ)
    {a H δ δ0 b R : ℝ} (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hδ0 : 0 ≤ δ0) (hb : 0 ≤ b)
    (hc : ∀ k,0 ≤ c k) (hbudget : δ0+δ+4*b<R)
    (hstart : ∀ k,|mindActivity (G.state a) (index k)-x0 k| ≤ δ0)
    (hnoise : ∀ s∈Icc (0 : ℝ) (a+H),∀ k,
      |G.driver s.toNNReal (.inr (.inl (index k)))| ≤ b)
    (hfeedback : ∀ t∈Icc (0 : ℝ) H,
      (∀ s∈Icc (0 : ℝ) t,∀ k,
        |mindActivity (G.state (a+s)) (index k)-
          referenceActivity G.data.activity.ν (c k) (x0 k) s| ≤ R) →
      ∀ s∈Ioc a (a+t),∀ k,|G.target (index k) s-c k| ≤ δ) :
    ∀ t∈Icc (0 : ℝ) H,∀ k,
      |mindActivity (G.state (a+t)) (index k)-
        referenceActivity G.data.activity.ν (c k) (x0 k) t|<R := by
  apply finite_strict_barrier
  · intro k
    unfold mindActivity referenceActivity
    fun_prop
  · intro k
    have hz : referenceActivity G.data.activity.ν (c k) (x0 k) 0=x0 k := by
      simp only [referenceActivity,mul_zero,Real.exp_zero,mul_one]
      ring
    simpa only [add_zero,hz] using (hstart k).trans_lt (by linarith : δ0<R)
  · intro t ht hprefix k
    have h := native_activity_constant_tube G (index k) ha ht.1 hδ hδ0 hb
      (hc k) (hstart k) (fun s hs ↦ hfeedback t ht hprefix s hs k)
      (fun s hs ↦ hnoise s ⟨hs.1,hs.2.trans (by linarith [ht.2])⟩ k)
    exact h.trans_lt hbudget

end
end MindFormal.A695LogicPaper.TC7
