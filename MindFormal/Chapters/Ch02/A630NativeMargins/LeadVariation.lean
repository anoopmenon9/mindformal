import MindFormal.Chapters.Ch02.A630NativeMargins.Counts
import MindFormal.Tools.FiniteVariationQuadraticVariation

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld CountableScopeRepair
open MathFin.QuadraticVariationL2
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- RP13's qualification on uninterrupted growth. For any actual linear
lead (in particular the difference of two activity coordinates), positive
quadratic variation of its relative original innovation excludes monotonicity.
The complete writers and actual normal pushes form the proved finite-
variation part; neither is discarded or assumed to be zero. -/
@[clause "02.20" 5]
theorem result_02_20_5_nonmonotone_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ q : ℝ, 0 < q →
      Tendsto (fun m ↦ ∑ k ∈ Finset.range m,
        (CompleteProjection.innovation E a b (unifPart H m (k+1)) ω -
          CompleteProjection.innovation E a b (unifPart H m k) ω)^2) atTop (𝓝 q) →
      ¬ (MonotoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc 0 H) ∨
        AntitoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc 0 H)) := by
  let w := CompleteProjection.window E a b H
  filter_upwards [CompleteProjection.finitePart_variation E a b H,
    CompleteProjection.window_covers E a b H,
    ae_all_iff.mpr (fun k ↦ (w k).path_native),
    ae_all_iff.mpr (fun k ↦ rowCont_continuous hB H (w k).row)]
    with ω hv ⟨K, hK⟩ hn hc q hq hlim hmono
  have hread : Continuous (fun t ↦ CompleteProjection.read E a b t ω) := by
    unfold CompleteProjection.read
    exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      ((continuous_apply c).comp (E.observed.continuous a ω))
  have hi : ContinuousOn (fun t ↦ CompleteProjection.innovation E a b t ω) (Icc 0 H) := by
    apply (hc K).continuousOn.congr
    intro t ht
    dsimp only
    rw [hn K t ht.2, hK, min_eq_left ht.2]
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hread.continuousOn
  have hr : BoundedVariationOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc 0 H) := by
    rcases hmono with hm | hm
    · exact hm.boundedVariationOn (fun t ht ↦ by simpa [Real.norm_eq_abs] using hR t ht)
    · have hm' : MonotoneOn (fun t ↦ -CompleteProjection.read E a b t ω) (Icc 0 H) :=
        fun _ hs _ ht hst ↦ neg_le_neg (hm hs ht hst)
      have hb := hm'.boundedVariationOn
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hR t ht)
      simpa only [neg_neg] using CompleteProjection.bv_neg hb
  have hb := boundedVariationOn_add_real
    (boundedVariationOn_add_real hr
      (CompleteProjection.bv_const (-CompleteProjection.read E a b 0 ω) (Icc 0 H)))
    (CompleteProjection.bv_neg hv)
  have he : EqOn (fun t ↦ CompleteProjection.innovation E a b t ω)
      (fun t ↦ CompleteProjection.read E a b t ω + -CompleteProjection.read E a b 0 ω +
        -CompleteProjection.finitePart E a b H t ω) (Icc 0 H) := by
    intro t ht
    have hh := CompleteProjection.accounting E a b H ω ht.2
    linarith only [hh]
  have hb' : BoundedVariationOn (fun t ↦ CompleteProjection.innovation E a b t ω)
      (Icc 0 H) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hb
  have hz := tendsto_qv_zero_of_continuous_bv H _ hi hb'
  exact (ne_of_gt hq) (tendsto_nhds_unique hlim hz)

end
end MindFormal.A630NativeMargins
