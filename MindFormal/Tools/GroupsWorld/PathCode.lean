import MindFormal.Tools.PredictableVersion
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
set_option linter.style.header false

/-! Compact-open continuous paths and the joint measurability of progressive
raw streams. The latter concerns every point value, without a time quotient. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {ℱ : Filtration ℝ≥0 mΩ}

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuousPath_standardBorel : StandardBorelSpace C(ℝ≥0, E) := by
  infer_instance

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
theorem measurable_progressive_joint {u : ℝ≥0 → Ω → E}
    (hu : Progressive ℱ u) : Measurable fun p : ℝ≥0 × Ω ↦ u p.1 p.2 := by
  have hm : ∀ n : ℕ, Measurable fun p : ℝ≥0 × Ω ↦ u (min p.1 n) p.2 := by
    intro n
    have hc : Measurable fun t : ℝ≥0 ↦
        (⟨min t n, min_le_right t (n : ℝ≥0)⟩ : Iic (n : ℝ≥0)) :=
      (measurable_id.min measurable_const).subtype_mk
    exact ((hu n).measurable.mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (ℱ.le _))) le_rfl).comp
      ((hc.comp measurable_fst).prodMk measurable_snd)
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨N, hN⟩ := exists_nat_ge p.1
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [min_eq_left (hN.trans (by exact_mod_cast hn))]

def pathCode (X : ℝ≥0 → Ω → E) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (ω : Ω) : C(ℝ≥0, E) := ⟨fun t ↦ X t ω, hc ω⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem measurable_pathCode {X : ℝ≥0 → Ω → E}
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous fun t ↦ X t ω) :
    Measurable (pathCode X hc) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ (ha t).measurable.mono (ℱ.le _) le_rfl

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem measurable_path_eval : Measurable fun p : ℝ≥0 × C(ℝ≥0, E) ↦ p.2 p.1 :=
  (by fun_prop : Continuous fun p : ℝ≥0 × C(ℝ≥0, E) ↦ p.2 p.1).measurable

end
end MindFormal.GroupsWorld
