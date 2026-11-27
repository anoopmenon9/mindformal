import MindFormal.Tools.BrownianOccupation.Blocks
import MindFormal.Tools.BrownianTubeSupport
import Mathlib.Probability.BorelCantelli
set_option linter.style.header false

/-! Almost-sure recurrence of fixed finite tubes for the rescaled
within-block increments. These are increments relative to the entering
value: carrying that value into a sign statement about the original
Brownian path is a separate obligation. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every fixed positive-width translated tube occurs infinitely often
among the rescaled disjoint Brownian blocks. Path laws give a common
positive mass and whole-block independence gives second Borel-Cantelli.
No recurrence or conditional-success probability is assumed. -/
theorem ae_frequently_scaledBlock_tube {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    {s : ℕ → ℝ≥0} (hs : StrictMono s)
    (y : ℝ≥0 → ℝ) (hy : Continuous y) (hy0 : y 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ∀ t ≤ (1 : ℝ≥0), |scaledBlock B s n t ω - y t| < ε := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hmC (n : ℕ) (t : ℝ≥0) : Measurable (scaledBlock B s n t) :=
    measurable_const.mul ((hm _).sub (hm _))
  have hcC (n : ℕ) (ω : Ω) : Continuous (fun t ↦ scaledBlock B s n t ω) := by
    unfold scaledBlock
    fun_prop
  let X := fun n ↦ BrownianTube.horizonPath (scaledBlock B s n) (hcC n) 1
  let X₀ := BrownianTube.horizonPath B hc 1
  let Y : C(Icc (0 : ℝ≥0) 1, ℝ) := ⟨fun t ↦ y t, hy.comp continuous_subtype_val⟩
  let S : Set C(Icc (0 : ℝ≥0) 1, ℝ) := {f | ‖f - Y‖ < ε}
  have hS : MeasurableSet S :=
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet
  have hmX (n : ℕ) : Measurable (X n) := BrownianTube.measurable_horizonPath (hmC n) (hcC n) 1
  have hm₀ : Measurable X₀ := BrownianTube.measurable_horizonPath hm hc 1
  have hiX : iIndepFun X μ := by
    rw [iIndepFun_iff_iIndep]
    apply iIndep_of_iIndep_of_le (independent_scaledBlocks hB hs).iIndep
    intro n
    let : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ scaledBlock B s n t ω) inferInstance
    apply Measurable.comap_le
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (measurable_pi_apply t).comp
      (show Measurable (fun ω (t : Icc (0 : ℝ≥0) 1) ↦ scaledBlock B s n t ω)
        from Measurable.of_comap_le le_rfl)
  have hlaw (n : ℕ) : μ.map (X n) = μ.map X₀ := by
    apply BrownianTube.map_horizonPath_eq (hmC n) hm (hcC n) hc
    rw [(scaledBlock_brownian hB hs n).toIsPreBrownianReal.hasLaw_gaussianLimit
      (Measurable.of_eval (hmC n)).aemeasurable |>.map_eq,
      hB.toIsPreBrownianReal.hasLaw_gaussianLimit (Measurable.of_eval hm).aemeasurable |>.map_eq]
  let A : ℕ → Set Ω := fun n ↦ X n ⁻¹' S
  have hA (n) : MeasurableSet (A n) := hS.preimage (hmX n)
  have hiA : iIndepSet A μ := by
    rw [iIndepSet_iff_iIndep]
    apply iIndep_of_iIndep_of_le hiX.iIndep
    intro n
    apply MeasurableSpace.generateFrom_le
    intro D hD
    obtain rfl := mem_singleton_iff.mp hD
    exact hS.preimage (Measurable.of_comap_le le_rfl)
  have hmass (n) : μ (A n) = μ (X₀ ⁻¹' S) := by
    change μ (X n ⁻¹' S) = μ (X₀ ⁻¹' S)
    rw [← Measure.map_apply (hmX n) hS, hlaw n, Measure.map_apply hm₀ hS]
  have hp : 0 < μ (X₀ ⁻¹' S) := by
    apply (BrownianTube.brownian_translatedTube hB y hy hy0 1 hε).trans_le (measure_mono ?_)
    intro ω hω
    change ‖X₀ ω - Y‖ < ε
    rw [ContinuousMap.norm_lt_iff _ hε]
    intro t
    exact hω t t.property.2
  have hsum : (∑' n : ℕ, μ (A n)) = ∞ := by
    simp only [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hlim := measure_limsup_eq_one hA hiA hsum
  have hmeas : MeasurableSet (limsup A atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hA m
  have hae : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one hmeas).mpr hlim
  filter_upwards [hae] with ω hω
  have hf : ∃ᶠ n in atTop, ω ∈ A n := mem_limsup_iff_frequently_mem.mp hω
  apply hf.mono
  intro n hn t ht
  have hnorm : ‖X n ω - Y‖ < ε := hn
  rw [ContinuousMap.norm_lt_iff _ hε] at hnorm
  exact hnorm ⟨t, bot_le, ht⟩

end
end MindFormal.BrownianOccupation
