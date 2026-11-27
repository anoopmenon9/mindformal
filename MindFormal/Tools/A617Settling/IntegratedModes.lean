import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option linter.style.header false

/-! Bounded mode discrepancies vanish in integral when their switch
times converge. Only a finite physical interval is used. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter MeasureTheory Topology

theorem integrated_modes_tendsto_zero {C : Type*} [Fintype C] {H U : ℝ}
    (hH : 0 ≤ H)
    (u q : ℕ → ℝ → C → ℝ) (v r : ℝ → C → ℝ)
    (hu : ∀ n, Measurable (u n)) (hq : ∀ n, Measurable (q n))
    (hv : Measurable v) (hr : Measurable r)
    (hub : ∀ n, ∀ t ∈ Icc 0 H, ‖u n t‖ ≤ U)
    (hvb : ∀ t ∈ Icc 0 H, ‖v t‖ ≤ U)
    (hqb : ∀ n, ∀ t ∈ Icc 0 H, ‖q n t‖ ≤ 1)
    (hrb : ∀ t ∈ Icc 0 H, ‖r t‖ ≤ 1)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 H),
      ∀ᶠ n in atTop, u n t = v t ∧ q n t = r t) :
    (∀ n, IntervalIntegrable (fun t ↦ ‖u n t-v t‖+‖q n t-r t‖) volume 0 H) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..H, (‖u n t-v t‖+‖q n t-r t‖))
      atTop (𝓝 0) := by
  let F := fun n t ↦ ‖u n t-v t‖+‖q n t-r t‖
  have hm n : Measurable (F n) := ((hu n).sub hv).norm.add (((hq n).sub hr).norm)
  have hb n : ∀ᵐ t ∂volume.restrict (Ioc 0 H), ‖F n t‖ ≤ 2*U+2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (‖u n t‖+‖v t‖)+(‖q n t‖+‖r t‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (U+U)+(1+1) := add_le_add
        (add_le_add (hub n t ⟨ht.1.le,ht.2⟩) (hvb t ⟨ht.1.le,ht.2⟩))
        (add_le_add (hqb n t ⟨ht.1.le,ht.2⟩) (hrb t ⟨ht.1.le,ht.2⟩))
      _ = _ := by ring
  have hbi : Integrable (fun _ : ℝ ↦ 2*U+2) (volume.restrict (Ioc 0 H)) := integrable_const _
  have hi n : IntervalIntegrable (F n) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hH]
    exact hbi.mono' (hm n).aestronglyMeasurable (hb n)
  refine ⟨hi,?_⟩
  have hl : ∀ᵐ t ∂volume.restrict (Ioc 0 H),
      Tendsto (fun n ↦ F n t) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [he] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ht] with n hn
    simp only [F,hn.1,hn.2,sub_self,norm_zero,add_zero]
  have hd := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ 2*U+2)
    (fun n ↦ (hm n).aestronglyMeasurable) hbi hb hl
  simpa only [intervalIntegral.integral_of_le hH,integral_zero] using hd

end
end MindFormal.A617Settling
