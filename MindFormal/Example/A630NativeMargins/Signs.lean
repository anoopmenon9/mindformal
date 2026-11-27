import MindFormal.Example.A630NativeMargins.MeanLimit

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_learning_interval {γ : ℝ} (hγ : 0 < γ) (negative : Bool) :
    ∃ H : ℝ≥0, 0 < H ∧ ∀ t ∈ Icc 0 (H : ℝ),
      0 < referenceActivity hγ negative t ∧
        1 / 3 < raw negative ((reference hγ negative).state t) := by
  obtain ⟨H,hH,hb⟩ := reference_interior hγ negative
  refine ⟨⟨H,hH.le⟩,hH,fun t ht ↦ ?_⟩
  obtain ⟨hx,hr⟩ := hb t ht
  exact ⟨by change 0 < mindActivity ((reference hγ negative).state t) 0; linarith,
    by linarith⟩

theorem reference_strict_sign {γ H t : ℝ} (hγ : 0 < γ) (negative : Bool)
    (hH : 0 < H)
    (branch : ∀ s ∈ Icc 0 H, 0 < referenceActivity hγ negative s ∧
      1 / 3 < raw negative ((reference hγ negative).state s))
    (ht : t ∈ Ioc 0 H)
    (small : thirdDerivativeBound hγ negative H * t < 3 * γ / 512) :
    if negative then referenceActivity hγ negative t < 1/4
    else 1/4 < referenceActivity hγ negative t := by
  have hb := (reference_taylor hγ negative hH branch).2.2 t ⟨ht.1.le,ht.2⟩
  have hs := mul_lt_mul_of_pos_right small (sq_pos_of_pos ht.1)
  have hrem : thirdDerivativeBound hγ negative H * t^3/6 < γ*t^2/1024 := by
    nlinarith [hs]
  have hg : 0 < γ*t^2 := mul_pos hγ (sq_pos_of_pos ht.1)
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  cases negative <;> norm_num [taylorCoefficient] at * <;> linarith

/-- At each fixed sufficiently short positive time, the strict sign of
the native learning continuation persists in all sufficiently small
positive-noise means. The two Boolean choices give opposite signs. -/
theorem learning_strict_mean_sign {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0) (hH : 0 < H)
    (branch : ∀ s ∈ Icc 0 (H : ℝ), 0 < referenceActivity hγ negative s ∧
      1 / 3 < raw negative ((reference hγ negative).state s))
    (t : HorizonTime (H : ℝ)) (ht : 0 < (t : ℝ))
    (small : thirdDerivativeBound hγ negative H * t < 3 * γ / 512) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      if negative then (∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ) < 1/4
      else 1/4 < ∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ := by
  have hs := reference_strict_sign hγ negative hH branch ⟨ht,t.property.2⟩ small
  have hm := learning_mean_tendsto hγ G hG negative H branch t
  cases negative
  · exact hm.eventually (lt_mem_nhds hs)
  · exact hm.eventually (gt_mem_nhds hs)

theorem exists_strict_learning_means {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        if negative then (∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ) < 1/4
        else 1/4 < ∫ ω, scaledActivity hγ G hG negative t ε ω ∂G.μ := by
  obtain ⟨H,hH,branch⟩ := exists_learning_interval hγ negative
  let K := thirdDerivativeBound hγ negative H
  have hK := (reference_taylor hγ negative hH branch).1
  let δ := min (H : ℝ) (3*γ/(1024*(K+1)))
  have hδ : 0 < δ := lt_min hH (by dsimp only [K] at *; positivity)
  refine ⟨δ,hδ,fun t ht ↦ ?_⟩
  have htH : t ≤ (H : ℝ) := ht.2.trans (min_le_left _ _)
  have hb := ht.2.trans (min_le_right (H : ℝ) _)
  have hp : 0 < 1024*(K+1) := by positivity
  have hm := (le_div_iff₀ hp).mp hb
  have hsmall : K*t < 3 * γ / 512 := by nlinarith [ht.1]
  exact learning_strict_mean_sign hγ G hG negative H hH branch
    ⟨t,ht.1.le,htH⟩ ht.1 hsmall

end
end MindFormal.A630NativeMargins.Learning
