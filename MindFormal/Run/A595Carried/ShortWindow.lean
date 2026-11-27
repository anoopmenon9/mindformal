import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A short-run bound keeps the zero-floor regulator. It comes from the
two reflected scalar comparisons, not an absolute bound on an unreflected
activity derivative. -/
theorem activity_short_change (G : PhysicalGlobalData N n T Λ)
    (hν : G.data.activity.ν=1) (i : Fin N) {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hx0 : mindActivity (G.state 0) i ≤ 1)
    (hξ : ∀ s ∈ Icc 0 t,|G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    |mindActivity (G.state t) i-mindActivity (G.state 0) i| ≤ t+2*b := by
  have h := G.activity_from_bounds i (a := 0) le_rfl ht (lo := 0) (hi := 1)
    (by norm_num) (by norm_num) (by norm_num) hb
    (fun s _ ↦ ⟨(G.target_bounds i s).1,
      (G.target_bounds i s).2.le.trans (by linarith [G.data.activity.g_pos])⟩)
    (by
      intro s hs
      simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using hξ s hs)
  rw [hν] at h
  simp only [referenceActivity,sub_zero,zero_add,one_mul,neg_mul] at h
  have he := Real.add_one_le_exp (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hx := (G.realPath 0).property.1 i
  change 0 ≤ mindActivity (G.state 0) i at hx
  have hl := mul_le_mul_of_nonneg_left (by linarith : 1-Real.exp (-t) ≤ t) hx
  have hh := mul_le_mul_of_nonneg_left hx0 (by linarith : 0 ≤ 1-Real.exp (-t))
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu) hx,
    mul_le_mul_of_nonneg_left hx0 ht]

end
end MindFormal.A595Carried
