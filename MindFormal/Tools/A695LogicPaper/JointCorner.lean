import MindFormal.Tools.A617Judgment.EpisodeCornerAttainability

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Matrix Set Filter A617Judgment A617Judgment.Episodes
open scoped BigOperators Topology NNReal

variable {K I : Type*} [Finite K] [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [TopologicalSpace I]
  [DiscreteTopology I] [Nonempty I]

/-- A finite collection of received statistics shares one finite dose,
activity rate and binding weight. Only the generator and occupancy vary. -/
theorem joint_corner (Q : K → Generator I) (hir : ∀ k, (Q k).Irreducible)
    (d : K → I → ℝ) (hd : ∀ k, d k ᵥ* (Q k).Q = 0)
    (hds : ∀ k, ∑ i, d k i = 1) (hdpos : ∀ k i, 0 < d k i)
    {rate g : ℝ} (hrate : 0 < rate) (hg0 : 0 < g) (hg : g < 1) (σ : ℝ)
    (q : K → ℝ≥0) (hq : ∀ k, 0 < (q k : ℝ))
    (hcap : ∀ k i, -(q k : ℝ) ≤ (Q k).Q i i)
    {ε δ rmax : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hrmax : 0 < rmax)
    (N : ℕ) (Kw X : ℝ) :
    ∃ dose t : ℝ,0 < dose ∧ 0 < t ∧ t < 1 ∧ t < rmax ∧
      (1-g)/2 < cornerAmplitude σ g t ∧
      ∀ k,cornerCeiling (Q k) (d k) rate σ g t < 2 ∧
        cornerPopulationError (Q k) (d k) N rate σ g dose Kw X t < δ ∧
        ∀ i j,|matrixLearningCoordinates (cornerMatrix (Q k) (d k) rate σ g t i) 1
          (cornerForce (Q k) (d k) rate σ g t i) dose j-
          bindingRow (Q k) (d k) (cornerAmplitude σ g t) rate i j| < ε := by
  classical
  let := Fintype.ofFinite K
  choose D hD hgood using fun k ↦
    finite_corner_bank (Q k) (hir k) (d k) (hd k) (hds k) (hdpos k)
      hrate hg σ (q k) (hq k) (hcap k) (show 0 < ε/2 by positivity)
  let dose := 1+∑ k,|D k|
  have hdose : 0 < dose := by dsimp [dose]; positivity
  have hle (k : K) : D k ≤ dose := by
    have hs := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset K)) ↦ abs_nonneg (D j))
      (Finset.mem_univ k)
    have ha := le_abs_self (D k)
    dsimp [dose]
    linarith
  have hbank := Filter.eventually_all.mpr (fun k ↦ hgood k dose (hle k))
  have hA := cornerAmplitude_continuousAt σ g
  have hcur : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k i j,
      |bindingRow (Q k) (d k) (cornerAmplitude σ g t) rate i j-
        bindingRow (Q k) (d k) (1-g) rate i j| < ε/2 := by
    apply Filter.eventually_all.mpr
    intro k
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousAt (fun t ↦
        |bindingRow (Q k) (d k) (cornerAmplitude σ g t) rate i j-
          bindingRow (Q k) (d k) (1-g) rate i j|) 0 := by
      dsimp only [bindingRow]
      fun_prop (disch := exact ne_of_gt (hdpos k i))
    apply (hc.eventually (Iio_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simp only [cornerAmplitude_zero,sub_self,abs_zero]
    positivity
  have hceil : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k,cornerCeiling (Q k) (d k) rate σ g t < 2 := by
    apply Filter.eventually_all.mpr
    intro k
    apply ((cornerCeiling_continuousAt (Q k) (d k) (hdpos k) rate σ hg).eventually
      (Iio_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    exact (cornerCeiling_zero_bound (Q k) (d k) (hd k) (hdpos k) hrate hg σ).trans_lt
      (by linarith)
  have hamp : ∀ᶠ t in 𝓝[>] (0:ℝ),(1-g)/2 < cornerAmplitude σ g t :=
    ((cornerAmplitude_continuousAt σ g).eventually
      (Ioi_mem_nhds (by simp only [cornerAmplitude_zero]; linarith))).filter_mono nhdsWithin_le_nhds
  have hpop : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ k,
      cornerPopulationError (Q k) (d k) N rate σ g dose Kw X t < δ := by
    apply Filter.eventually_all.mpr
    intro k
    exact ((tendsto_cornerPopulationError (Q k) (d k) (hdpos k) N rate σ dose Kw X hg).eventually
      (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds
  have hsmall0 : ∀ᶠ t in 𝓝 (0:ℝ),t < min 1 rmax :=
    Iio_mem_nhds (show (0:ℝ) < min 1 rmax by positivity)
  have hsmall := hsmall0.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs,ha,hc,hp,hb,hu⟩ :=
    (hpos.and (hsmall.and (hamp.and (hceil.and (hpop.and (hbank.and hcur)))))).exists
  refine ⟨dose,t,hdose,ht,(lt_min_iff.mp hs).1,(lt_min_iff.mp hs).2,ha,?_⟩
  intro k
  refine ⟨hc k,hp k,fun i j ↦ ?_⟩
  have htri := abs_sub_le
    (matrixLearningCoordinates (cornerMatrix (Q k) (d k) rate σ g t i) 1
      (cornerForce (Q k) (d k) rate σ g t i) dose j)
    (bindingRow (Q k) (d k) (1-g) rate i j)
    (bindingRow (Q k) (d k) (cornerAmplitude σ g t) rate i j)
  have hh := hu k i j
  rw [abs_sub_comm] at hh
  linarith [hb k i j]

end
end MindFormal.A695LogicPaper
