import MindFormal.Run.RestartedActivity
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

/-- A target interval before a release encloses its continuous state at the
release. Only original innovations on that same path enter the restarted bill. -/
theorem activity_interval_endpoint {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (R : PhysicalGlobalData N n T Λ) (i : Fin N) {a H lo hi b : ℝ}
    (ha : 0 ≤ a) (haH : a < H) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi)
    (hb0 : 0 ≤ b) (hstart : mindActivity (R.state a) i ∈ Icc lo hi)
    (hb : ∀ u ∈ Icc 0 H, |R.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ u ∈ Ico a H, R.target i u ∈ Icc lo hi) :
    lo-4*b ≤ mindActivity (R.state H) i ∧ mindActivity (R.state H) i ≤ hi+4*b := by
  have hp (t : ℝ) (ht : t ∈ Ioo a H) :
      lo-4*b ≤ mindActivity (R.state t) i ∧ mindActivity (R.state t) i ≤ hi+4*b := by
    have hh := R.activity_from_bounds i ha ht.1.le hlo hhi hlh (b:=2*b) (by positivity)
      (fun u hu ↦ hT u ⟨hu.1.le,hu.2.trans_lt ht.2⟩) (by
        intro u hu
        exact (abs_sub _ _).trans (by
          linarith [hb u ⟨ha.trans hu.1,hu.2.trans ht.2.le⟩,hb a ⟨ha,haH.le⟩]))
    have hlow := mul_nonneg (sub_nonneg.mpr hstart.1) (Real.exp_pos (-R.data.activity.ν*(t-a))).le
    have hhigh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hstart.2)
      (Real.exp_pos (-R.data.activity.ν*(t-a))).le
    unfold referenceActivity at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hxc : Continuous (fun t ↦ mindActivity (R.state t) i) := by unfold mindActivity; fun_prop
  have hl := closure_minimal
    (show Ioo a H ⊆ {t | lo-4*b ≤ mindActivity (R.state t) i} from fun t ht ↦ (hp t ht).1)
    (isClosed_le continuous_const hxc)
  have hu := closure_minimal
    (show Ioo a H ⊆ {t | mindActivity (R.state t) i ≤ hi+4*b} from fun t ht ↦ (hp t ht).2)
    (isClosed_le hxc continuous_const)
  rw [closure_Ioo haH.ne] at hl hu
  exact ⟨hl ⟨haH.le,le_rfl⟩,hu ⟨haH.le,le_rfl⟩⟩

end
end MindFormal.RetellingSeparation
