import MindFormal.Tools.A617Settling.BlockEvent
import MindFormal.Tools.BrownianOccupation.Blocks
import Mathlib.Probability.BorelCantelli
set_option linter.style.header false

/-! Fixed four-unit original Brownian tubes recur infinitely often.
The events use only their own block, so shared endpoints are subtracted
before independence is applied. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal

def blockStart (n : ℕ) : ℝ≥0 := 4 * n

theorem blockStart_next (n : ℕ) : blockStart (n + 1) = blockStart n + 4 := by
  simp [blockStart, mul_add]

theorem ae_frequently_blockTube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop,
      (fun t ↦ B (blockStart n + t) ω - B (blockStart n) ω) ∈ blockTubeSet ε := by
  classical
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let X := fun n ω (t : Icc (0 : ℝ≥0) 4) ↦ B (blockStart n + t) ω - B (blockStart n) ω
  have hind := BrownianOccupation.independent_blocks hB blockStart (fun n ↦ blockStart (n + 1))
    (fun n ↦ by rw [blockStart_next]; exact le_self_add)
    (fun n m hnm ↦ by
      unfold blockStart
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hnm) (by norm_num))
  let g (n : ℕ) (t : Icc (0 : ℝ≥0) 4) : Icc (blockStart n) (blockStart (n + 1)) :=
    ⟨blockStart n + t, le_self_add, by rw [blockStart_next]; gcongr; exact t.property.2⟩
  have hiX : iIndepFun X μ := hind.comp
    (fun n f (t : Icc (0 : ℝ≥0) 4) ↦ f (g n t))
    (fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  let S : Set (Icc (0 : ℝ≥0) 4 → ℝ) :=
    {w | ∀ k : ℕ, |ε * w (denseSeq (Icc (0 : ℝ≥0) 4) k) -
      4 * (blockSample k : ℝ)| ≤ 1 / 4}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    have hm' : Measurable (fun w : Icc (0 : ℝ≥0) 4 → ℝ ↦
        |ε * w (denseSeq (Icc (0 : ℝ≥0) 4) k) - 4 * (blockSample k : ℝ)|) :=
      by
      have he : Measurable (fun w : Icc (0 : ℝ≥0) 4 → ℝ ↦
          w (denseSeq (Icc (0 : ℝ≥0) 4) k)) := measurable_pi_apply _
      exact ((he.const_mul ε).sub_const (4 * (blockSample k : ℝ))).abs
    exact measurableSet_le hm' measurable_const
  let E := fun n ↦ X n ⁻¹' S
  have hmX (n) : Measurable (X n) :=
    Measurable.of_eval fun t ↦ (hm _).sub (hm _)
  have hE (n) : MeasurableSet (E n) := hS.preimage (hmX n)
  have hiE : iIndepSet E μ := by
    rw [iIndepSet_iff_iIndep]
    apply iIndep_of_iIndep_of_le hiX.iIndep
    intro n
    apply MeasurableSpace.generateFrom_le
    rintro D ⟨rfl⟩
    exact hS.preimage (Measurable.of_comap_le le_rfl)
  have hmass (n) : μ (E n) = gaussianLimit (blockTubeSet ε) :=
    blockTubeSet_common_mass hB hm ε (blockStart n)
  have hp : 0 < gaussianLimit (blockTubeSet ε) := by
    rw [← hmass 0]
    exact blockTubeSet_positive (hB.shift (blockStart 0)) hε
  have hsum : (∑' n : ℕ, μ (E n)) = ∞ := by
    simp only [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hlim := measure_limsup_eq_one hE hiE hsum
  have hmeas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ hE m
  filter_upwards [(mem_ae_iff_prob_eq_one hmeas).mpr hlim] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

end
end MindFormal.A617Settling
