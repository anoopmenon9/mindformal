import MindFormal.Example.AstraCarried.HeldBank
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology AstraCarried
variable {N : ℕ}

/-- A positive common final experience dose preserves any prescribed
strict bank neighborhood for a finite family of seeded entrances. The
complete II writer acts throughout the dose. -/
theorem finite_seed_dose {I : Type*} [Finite I] (P : Parameters)
    (W : I → RelationBank N) (a : I → Fin N → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hA : ∀ k, 0 < ∑ i, a k i ^ 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ k, ‖AstraCarried.heldBank P (a k) (W k) η-W k‖ < ρ := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k,
      ‖AstraCarried.heldBank P (a k) (W k) t-W k‖ < ρ := by
    apply Filter.eventually_all.mpr
    intro k
    have ht : Tendsto (AstraCarried.heldBank P (a k) (W k)) (𝓝 0) (𝓝 (W k)) := by
      simpa only [ContinuousAt,heldBank_zero] using
        (heldBank_continuous P (a k) (ha k) (hA k) (W k)).continuousAt (x := 0)
    simpa only [Metric.mem_ball,dist_eq_norm] using ht.eventually (Metric.ball_mem_nhds (W k) hρ)
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨s/2,by positivity,?_⟩
  apply hball
  simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < s/2)]
  linarith

end
end MindFormal.A699Shared
