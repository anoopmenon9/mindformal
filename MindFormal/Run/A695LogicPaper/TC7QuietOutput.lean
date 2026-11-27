import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section
open Set

/-- A quiet native target cannot increase activity by more than its
original driver allowance. The zero-floor correction is already part
of the physical comparison. -/
theorem native_quiet_output_bound (G : PhysicalGlobalData 6 1 Unit Unit)
    (i : Fin 6) {a H b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquiet : ∀ s∈Ioc a H,G.target i s=0)
    (hnoise : ∀ s∈Icc (0 : ℝ) H,
      |G.driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s∈Icc a H,G.x s i ≤ G.x a i+4*b := by
  intro s hs
  have hn (z : ℝ) (hz : z∈Icc a s) :
      |G.driver z.toNNReal (.inr (.inl i))-
        G.driver a.toNNReal (.inr (.inl i))| ≤ 2*b := (abs_sub _ _).trans (by
    linarith [hnoise z ⟨ha.trans hz.1,hz.2.trans hs.2⟩,
      hnoise a ⟨ha,hs.1.trans hs.2⟩])
  have h := (G.activity_from_bounds i ha hs.1 (lo:=0) (hi:=0)
    le_rfl le_rfl le_rfl (by positivity)
    (fun z hz ↦ by rw [hquiet z ⟨hz.1,hz.2.trans hs.2⟩]; exact ⟨le_rfl,le_rfl⟩)
    (fun z hz ↦ hn z hz)).2
  have hx0 : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
  have he1 : Real.exp (-G.data.activity.ν*(s-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos,hs.1])
  have hmul := mul_le_mul_of_nonneg_left he1 hx0
  simp only [referenceActivity,sub_zero,zero_add] at h
  change mindActivity (G.state s) i ≤ mindActivity (G.state a) i+4*b
  linarith

end
end MindFormal.A695LogicPaper.TC7
