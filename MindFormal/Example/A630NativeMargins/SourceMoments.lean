import MindFormal.Example.A630NativeMargins.SampleScale
import MindFormal.Tools.A617Settling.BlockMaximum
import MindFormal.Tools.LoadedBrownian

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

theorem source_martingale (G : EquationGround Ω (Fin 3)) (j : Fin 3) :
    Martingale (G.brownian j) G.filtration G.μ := by
  let := G.probability
  have hB : BrownianFiltration G.μ G.filtration G.brownian :=
    ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩
  refine ⟨G.adapted j, fun s t hst ↦ ?_⟩
  let Δ := fun ω ↦ G.brownian j t ω - G.brownian j s ω
  have hΔm : Measurable Δ := (hB.measurable j t).sub (hB.measurable j s)
  have hi : Indep (MeasurableSpace.comap Δ inferInstance) (G.filtration s) G.μ := by
    apply indep_of_indep_of_le_left (G.future_independent s).symm
    have he : Δ = (fun f : Fin 3 × ℝ≥0 → ℝ ↦ f (j,t-s)) ∘
        (fun ω ↦ fun p : Fin 3 × ℝ≥0 ↦
          G.brownian p.1 (s+p.2) ω-G.brownian p.1 s ω) := by
      funext ω
      simp only [Function.comp_apply, add_tsub_cancel_of_le hst, Δ]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  have hc := condExp_indep_eq hΔm.comap_le (G.filtration.le s)
    (comap_measurable Δ).stronglyMeasurable hi
  have ht := (brownian_memLp_two (G.isBrownian j) t).integrable (by norm_num)
  have hs := (brownian_memLp_two (G.isBrownian j) s).integrable (by norm_num)
  have hmean : (∫ ω, Δ ω ∂G.μ) = 0 := hB.integral_increment j s t
  rw [hmean] at hc
  have he := condExp_sub ht hs (G.filtration s)
  have hknown := condExp_of_stronglyMeasurable (G.filtration.le s) (G.adapted j s) hs
  filter_upwards [hc, he] with ω hc he
  rw [hknown] at he
  change _ = G.μ[G.brownian j t | G.filtration s] ω - G.brownian j s ω at he
  change G.μ[G.brownian j t - G.brownian j s | G.filtration s] ω = 0 at hc
  linarith

def sourceMaximum (G : EquationGround Ω (Fin 3)) (H : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j : Fin 3, A617Settling.noiseMaximum (G.brownian j) H ω

/-- All three original sources have an L2 maximum, uniformly before
the later choice of positive loading. This supplies the domination used
for the learning mean limit. -/
theorem source_maximum_memLp (G : EquationGround Ω (Fin 3)) (H : ℝ≥0) :
    MemLp (sourceMaximum G H) 2 G.μ ∧
      ∀ᵐ ω ∂G.μ, ∀ j, ∀ t ≤ H, |G.brownian j t ω| ≤ sourceMaximum G H ω := by
  let := G.probability
  have h j := A617Settling.martingale_maximum (G.brownian j) (source_martingale G j)
    (G.isBrownian j).cont H (brownian_memLp_two (G.isBrownian j) H)
  refine ⟨memLp_finsetSum _ (fun j _ ↦ (h j).1), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun j ↦ (h j).2.2)] with ω hω j t ht
  have hs : A617Settling.noiseMaximum (G.brownian j) H ω ≤ sourceMaximum G H ω := by
    unfold sourceMaximum
    exact Finset.single_le_sum (fun k _ ↦
      A617Settling.noiseMaximum_nonneg (G.brownian k) H ω) (Finset.mem_univ j)
  exact (hω j t ht).trans hs

end
end MindFormal.A630NativeMargins.Learning
