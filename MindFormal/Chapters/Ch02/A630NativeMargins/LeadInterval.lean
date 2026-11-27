import MindFormal.Chapters.Ch02.A630NativeMargins.LeadVariation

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

/-- RP13 on any declared read interval, including a later interval in
the same complete continuation. Positive quadratic variation of the
relative original innovation excludes both directions of monotonicity
of the actual lead there. Translation preserves the derived finite
variation of the full writers and physical push. No independence,
floor exclusion or positive derivative of a noisy path is assumed. -/
@[clause "02.20" 5]
theorem result_02_20_5_interval_nonmonotone_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ) (L H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ q : ℝ, 0 < q →
      Tendsto (fun m ↦ ∑ k ∈ Finset.range m,
        (CompleteProjection.innovation E a b (L + unifPart H m (k+1)) ω -
          CompleteProjection.innovation E a b (L + unifPart H m k) ω)^2) atTop (𝓝 q) →
      ¬ (MonotoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc L (L+H)) ∨
        AntitoneOn (fun t ↦ CompleteProjection.read E a b t ω) (Icc L (L+H))) := by
  let T := L + H
  let w := CompleteProjection.window E a b T
  filter_upwards [CompleteProjection.finitePart_variation E a b T,
    CompleteProjection.window_covers E a b T,
    ae_all_iff.mpr (fun k ↦ (w k).path_native),
    ae_all_iff.mpr (fun k ↦ rowCont_continuous hB T (w k).row)]
    with ω hv ⟨K,hK⟩ hn hc q hq hlim hmono
  have hmap : MapsTo (fun t : ℝ≥0 ↦ L+t) (Icc 0 H) (Icc 0 T) := by
    intro t ht
    exact ⟨bot_le,add_le_add le_rfl ht.2⟩
  have hread : Continuous (fun t ↦ CompleteProjection.read E a b t ω) := by
    unfold CompleteProjection.read
    exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul
      ((continuous_apply c).comp (E.observed.continuous a ω))
  have hi : ContinuousOn (fun t ↦ CompleteProjection.innovation E a b t ω) (Icc 0 T) := by
    apply (hc K).continuousOn.congr
    intro t ht
    dsimp only
    rw [hn K t ht.2,hK,min_eq_left ht.2]
  have his : ContinuousOn (fun t ↦ CompleteProjection.innovation E a b (L+t) ω)
      (Icc 0 H) := hi.comp (by fun_prop) hmap
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hread.comp (continuous_const.add continuous_id)).continuousOn (s := Icc 0 H))
  have hm : MonotoneOn (fun t ↦ L+t) (Icc (0 : ℝ≥0) H) :=
    fun _ _ _ _ ht ↦ add_le_add le_rfl ht
  have hs {t : ℝ≥0} (ht : t ∈ Icc 0 H) : L+t ∈ Icc L (L+H) :=
    ⟨le_add_of_nonneg_right ht.1,add_le_add le_rfl ht.2⟩
  have hr : BoundedVariationOn (fun t ↦ CompleteProjection.read E a b (L+t) ω)
      (Icc 0 H) := by
    rcases hmono with hmono | hmono
    · have hms : MonotoneOn (fun t ↦ CompleteProjection.read E a b (L+t) ω) (Icc 0 H) :=
        fun _ hx _ hy hxy ↦ hmono (hs hx) (hs hy) (hm hx hy hxy)
      exact hms.boundedVariationOn (fun t ht ↦ by simpa [Real.norm_eq_abs] using hR t ht)
    · have hn : MonotoneOn (fun t ↦ -CompleteProjection.read E a b (L+t) ω)
          (Icc 0 H) := fun _ hx _ hy hxy ↦ neg_le_neg (hmono (hs hx) (hs hy) (hm hx hy hxy))
      have hb := hn.boundedVariationOn
        (fun t ht ↦ by simpa [Real.norm_eq_abs] using hR t ht)
      simpa only [neg_neg] using CompleteProjection.bv_neg hb
  have hv' : BoundedVariationOn (fun t ↦ CompleteProjection.finitePart E a b T (L+t) ω)
      (Icc 0 H) := by
    unfold BoundedVariationOn at hv ⊢
    exact ne_top_of_le_ne_top hv (eVariationOn.comp_le_of_monotoneOn
      (fun t ↦ CompleteProjection.finitePart E a b T t ω) _ hm hmap)
  have hb := boundedVariationOn_add_real
    (boundedVariationOn_add_real hr
      (CompleteProjection.bv_const (-CompleteProjection.read E a b 0 ω) (Icc 0 H)))
    (CompleteProjection.bv_neg hv')
  have he : EqOn (fun t ↦ CompleteProjection.innovation E a b (L+t) ω)
      (fun t ↦ CompleteProjection.read E a b (L+t) ω + -CompleteProjection.read E a b 0 ω +
        -CompleteProjection.finitePart E a b T (L+t) ω) (Icc 0 H) := by
    intro t ht
    have hh := CompleteProjection.accounting E a b T ω (hmap ht).2
    linarith only [hh]
  have hb' : BoundedVariationOn (fun t ↦ CompleteProjection.innovation E a b (L+t) ω)
      (Icc 0 H) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hb
  have hz := tendsto_qv_zero_of_continuous_bv H _ his hb'
  exact (ne_of_gt hq) (tendsto_nhds_unique hlim hz)

end
end MindFormal.A630NativeMargins
