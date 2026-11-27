import MindFormal.Example.A617Judgment.EpisodeQueryRest
import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

/-! The finite frozen query approaches its constructed fixed point at the
printed rate. The settling cost is derived from the Volterra equation. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped NNReal BigOperators
variable {N : ℕ}

theorem frozen_settling {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hga : g < 1 / 2) (hM : 0 ≤ M) (H : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N σ M < 1)
    (x : C(ℝ, Fin N → ℝ))
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      x t i = expConv ν 0 (fun s ↦ field σ g G e (x s) i) t) :
    ∃ z : Fin N → ℝ, field σ g G e z=z ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ 1-g) ∧
      (∀ y, field σ g G e y=y → y=z) ∧
      (∀ t ∈ Icc (0 : ℝ) H,
        ‖x t-z‖ ≤ (1-g)*Real.exp (-ν*(1-rate N σ M)*t)) := by
  obtain ⟨z,hz,hb,hu,_⟩ := frozen_rest_enclosure hσ hg hga hM G e hrow hL
  refine ⟨z,hz,hb,hu,?_⟩
  let L := rate N σ M
  have hL0 : 0 ≤ L := by unfold L rate; positivity
  let φ := fun r ↦ ‖x r-z‖
  have hφ : Continuous φ := by fun_prop
  have hF := (contract hσ hM g G e hrow hL).2.continuous
  have he : ∀ t ∈ Icc (0 : ℝ) H,
      φ t ≤ expConv ν (1-g) (fun r ↦ 0+L*φ r) t+2*0 := by
    intro t ht
    have hfc : Continuous (fun r ↦ L*φ r) := by fun_prop
    have hi (i : Fin N) : |x t i-z i| ≤ expConv ν (1-g) (fun r ↦ L*φ r) t := by
      rw [hx t ht i]
      apply convolution_enclosure hν ht.1 _ _
        (((continuous_apply i).comp (hF.comp x.continuous)).intervalIntegrable _ _)
        (hfc.intervalIntegrable _ _)
      · simpa only [zero_sub,abs_neg,abs_of_nonneg (hb i).1] using (hb i).2
      · exact Filter.Eventually.of_forall fun r _ ↦ by
          have hc := field_lipschitz hσ hM g G e hrow (x r) z
          have hn := norm_le_pi_norm (field σ g G e (x r)-field σ g G e z) i
          simpa only [Real.norm_eq_abs,Pi.sub_apply,hz,Function.comp_def,L,φ] using hn.trans hc
    have hnon : 0 ≤ expConv ν (1-g) (fun r ↦ L*φ r) t := (abs_nonneg _).trans (hi e)
    simp only [zero_add,mul_zero,add_zero]
    apply (pi_norm_le_iff_of_nonneg hnon).mpr
    intro i
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using hi i
  have hc := convolution_contract hν hL0 (le_rfl : (0 : ℝ) ≤ 0) hL
    (le_rfl : (0 : ℝ) ≤ 0) H.coe_nonneg φ hφ he
  intro t ht
  simpa only [mul_zero,zero_add,zero_div,add_zero] using hc t ht

end
end MindFormal.A617Judgment.EpisodeFamily
