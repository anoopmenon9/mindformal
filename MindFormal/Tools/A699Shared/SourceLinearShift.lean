import MindFormal.Tools.A699Shared.ChangePrice
import Mathlib.Analysis.Real.Cardinality
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

def compactLinearPath (H : ℝ≥0) (c : ℝ) : C(Icc (0 : ℝ≥0) H, ℝ) :=
  ⟨fun t ↦ c * (t : ℝ≥0), by fun_prop⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- A linear translation of the original compact Brownian source has
its original path law under a constructed equivalent probability measure.
The translation uses the original ground and common source version. -/
theorem source_linear_shift_law (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (c : ℝ) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      IdentDistrib (fun ω ↦ sourcePaths hB H ω () + compactLinearPath H c)
        (fun ω ↦ sourcePaths hB H ω ()) Q μ := by
  let u : ℝ≥0 → Ω → Unit → ℝ := fun _ _ _ ↦ -c
  let U : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  have hu : Progressive ℱ u := fun _ ↦ stronglyMeasurable_const
  have hU (t : ℝ≥0) (ω : Ω) : ‖u t ω‖ ≤ U := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg c)).mpr
    intro _
    simpa only [u, Real.norm_eq_abs, abs_neg] using (le_refl |c|)
  obtain ⟨Q, hQ, heq, _, W, hW, hw⟩ := progressive_change_with_price hB hu U hU H
  refine ⟨Q, hQ, heq, ?_⟩
  have hm : Measurable (fun ω ↦ sourcePaths hB H ω () + compactLinearPath H c) :=
    ((measurable_pi_apply ()).comp (sourcePaths_measurable hB H)).add_const _
  have he : (fun ω ↦ sourcePaths hB H ω () + compactLinearPath H c) =ᵐ[μ]
      fun ω ↦ W ω () := by
    filter_upwards [hw, common_source_version hB] with ω hω hv
    ext t
    rw [hω () t, setIntegral_Ioc_timeMeasure]
    change continuousSource hB () t ω + c * (t : ℝ≥0) =
      B () t ω - ∫ _ in (0 : ℝ)..(t : ℝ≥0), -c
    rw [hv () _, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  exact (IdentDistrib.of_ae_eq hm.aemeasurable (heq.1.ae_le he)).trans
    (hW.comp (measurable_pi_apply ()))

/-- A measurable Brownian-path functional has no atom at a level whose
fibres under linear translations are pairwise disjoint. Equivalence of
the translated source distributions and countability of positive-mass
disjoint measurable sets prove this without assuming a density. -/
theorem source_functional_atom_null (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (Φ : C(Icc (0 : ℝ≥0) H, ℝ) → ℝ) (hΦ : Measurable Φ) (a : ℝ)
    (hsep : ∀ w r s, r < s → Φ (w + compactLinearPath H r) = a →
      Φ (w + compactLinearPath H s) ≠ a) :
    μ {ω | Φ (sourcePaths hB H ω ()) = a} = 0 := by
  by_contra hne
  let A (c : ℝ) := {ω | Φ (sourcePaths hB H ω () + compactLinearPath H c) = a}
  have hm (c : ℝ) : MeasurableSet (A c) :=
    (hΦ.comp (((measurable_pi_apply ()).comp (sourcePaths_measurable hB H)).add_const _))
      (measurableSet_singleton a)
  have hp (c : ℝ) : 0 < μ (A c) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    obtain ⟨Q, _, heq, hd⟩ := source_linear_shift_law hB H c
    have hl := (hd.comp hΦ).measure_mem_eq (measurableSet_singleton a)
    exact hne (hl.symm.trans (heq.1 hz))
  have hd : Pairwise (fun r s ↦ Disjoint (A r) (A s)) := by
    intro r s hrs
    apply disjoint_left.mpr
    intro ω hr hs
    rcases lt_or_gt_of_ne hrs with h | h
    · exact hsep (sourcePaths hB H ω ()) r s h hr hs
    · exact hsep (sourcePaths hB H ω ()) s r h hs hr
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hm hd
  have he : {c : ℝ | 0 < μ (A c)} = univ := eq_univ_of_forall hp
  rw [he] at hc
  exact not_countable_univ hc

end
end MindFormal.A699Shared
