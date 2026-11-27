import MindFormal.Tools.ItoMultiplication
import MindFormal.Tools.JointDeterministicGaussian
set_option linter.style.header false

/-! Constant loadings in the existing joint integral, on the original filtration. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  [Fintype J] [IsProbabilityMeasure μ]

/-- Constant predictable loading on the horizon. -/
def constRow (T : ℝ≥0) (a : ℝ) : Lp ℝ 2 (predMeasure ℱ μ T) :=
  (memLp_const a).toLp (fun _ ↦ a)

theorem coeFn_constRow (T : ℝ≥0) (a : ℝ) :
    ⇑(constRow (ℱ := ℱ) (μ := μ) T a) =ᵐ[predMeasure ℱ μ T] fun _ ↦ a :=
  (memLp_const a).coeFn_toLp

theorem constRow_eq_elementary (T : ℝ≥0) (a : ℝ) :
    constRow (ℱ := ℱ) (μ := μ) T a =
      emb μ T (elementary (show 0 ≤ T from bot_le) le_rfl (fun _ ↦ a)
        measurable_const (C := |a|) (fun _ ↦ le_rfl)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  apply Lp.ext
  filter_upwards [coeFn_constRow T a,
    coeFn_emb T (elementary (show 0 ≤ T from bot_le) le_rfl (fun _ ↦ a)
      measurable_const (C := |a|) (fun _ ↦ le_rfl)),
    (predictable_fst_preserving (μ := μ) (ℱ := ℱ) T).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioc)] with z h1 h2 hz
  rw [h1, h2, uncurry_elementary]
  exact (Set.indicator_of_mem (show z.1 ∈ Ioc 0 T from hz) (fun _ ↦ a)).symm

/-- The continuous integral of a constant row is the actual linear combination of
the ground's source increments, simultaneously at all times on one full event. -/
theorem itoVecCont_constRow (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (a : J → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T (fun j ↦ constRow (ℱ := ℱ) (μ := μ) T (a j)) t ω =
      ∑ j, a j * (B j (min t T) ω - B j 0 ω) := by
  apply ae_forall_eq_of_continuous (itoVecCont_spec hB T _).1
  · filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).cont] with ω hω
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((hω j |>.comp (continuous_id.min continuous_const)).sub continuous_const)
  · intro t
    have he (j) := itoAt_elementary hB j (show 0 ≤ T from bot_le) le_rfl
      (fun _ ↦ a j) measurable_const (C := |a j|) (fun _ ↦ le_rfl) (min t T)
    filter_upwards [(itoVecCont_spec hB T (fun j ↦ constRow (ℱ := ℱ) (μ := μ) T (a j))).2.2.2 t,
      ae_all_iff.mpr he] with ω h1 h2
    rw [h1]
    apply Finset.sum_congr rfl
    intro j _
    rw [constRow_eq_elementary]
    simpa only [min_eq_right (min_le_right t T), min_eq_left (show (0 : ℝ≥0) ≤ min t T from bot_le)]
      using h2 j

end ItoFiltration
end
end MindFormal
