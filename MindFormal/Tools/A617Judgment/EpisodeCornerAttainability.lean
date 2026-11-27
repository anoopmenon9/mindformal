import MindFormal.Tools.A617Judgment.EpisodeFiniteCorner
import MindFormal.Tools.A617Judgment.EpisodeCornerError
set_option linter.style.header false

/-! The finite bank approximation and the N3 population error can be
made small at the same positive corner point and common finite dose. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Matrix Set Filter
open scoped BigOperators Topology NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

theorem finite_corner_with_population (G : Generator I) (hir : G.Irreducible)
    (d : I → ℝ) (hd : d ᵥ* G.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    {rate g : ℝ} (hrate : 0 < rate) (hg0 : 0 < g) (hg : g < 1) (σ : ℝ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ G.Q i i)
    {ε δ rmax : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hrmax : 0 < rmax)
    (N : ℕ) (Kw X : ℝ) :
    ∃ dose t : ℝ, 0 < dose ∧ 0 < t ∧ t < 1 ∧ t < rmax ∧
      (1-g)/2 < cornerAmplitude σ g t ∧ cornerCeiling G d rate σ g t < 2 ∧
      cornerPopulationError G d N rate σ g dose Kw X t < δ ∧
      (∀ i j, |matrixLearningCoordinates (cornerMatrix G d rate σ g t i) 1
        (cornerForce G d rate σ g t i) dose j-
          bindingRow G d (cornerAmplitude σ g t) rate i j| < ε) := by
  obtain ⟨D,hD,hgood⟩ := finite_corner_bank G hir d hd hds hdpos hrate hg σ q hq hcap
    (show 0 < ε/2 by positivity)
  have hbank := hgood D le_rfl
  have hA := cornerAmplitude_continuousAt σ g
  have hcur : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      |bindingRow G d (cornerAmplitude σ g t) rate i j-bindingRow G d (1-g) rate i j| < ε/2 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt
        (fun t ↦ |bindingRow G d (cornerAmplitude σ g t) rate i j-
          bindingRow G d (1-g) rate i j|) 0 := by
      dsimp only [bindingRow]
      fun_prop (disch := exact ne_of_gt (hdpos i))
    apply (hc.eventually (Iio_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simp only [cornerAmplitude_zero,sub_self,abs_zero]
    positivity
  have hceil : ∀ᶠ t in 𝓝[>] (0 : ℝ), cornerCeiling G d rate σ g t < 2 := by
    apply ((cornerCeiling_continuousAt G d hdpos rate σ hg).eventually
      (Iio_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    exact (cornerCeiling_zero_bound G d hd hdpos hrate hg σ).trans_lt (by linarith)
  have hamp : ∀ᶠ t in 𝓝[>] (0 : ℝ), (1-g)/2 < cornerAmplitude σ g t :=
    ((cornerAmplitude_continuousAt σ g).eventually
      (Ioi_mem_nhds (by simp only [cornerAmplitude_zero]; linarith))).filter_mono nhdsWithin_le_nhds
  have hpop : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      cornerPopulationError G d N rate σ g D Kw X t < δ :=
    ((tendsto_cornerPopulationError G d hdpos N rate σ D Kw X hg).eventually
      (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  have hsmall0 : ∀ᶠ t in 𝓝 (0 : ℝ), t < min 1 rmax :=
    Iio_mem_nhds (show (0 : ℝ) < min 1 rmax by positivity)
  have hsmall := hsmall0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmall,hamp,hceil,hpop,hbank,hcur⟩ :=
    (hpos.and (hsmall.and (hamp.and (hceil.and (hpop.and (hbank.and hcur)))))).exists
  refine ⟨D,t,hD,ht,(lt_min_iff.mp hsmall).1,(lt_min_iff.mp hsmall).2,hamp,hceil,hpop,?_⟩
  intro i j
  have htri := abs_sub_le
    (matrixLearningCoordinates (cornerMatrix G d rate σ g t i) 1
      (cornerForce G d rate σ g t i) D j)
    (bindingRow G d (1-g) rate i j) (bindingRow G d (cornerAmplitude σ g t) rate i j)
  have hc := hcur i j
  rw [abs_sub_comm] at hc
  linarith [hbank i j]

end
end MindFormal.A617Judgment.Episodes
