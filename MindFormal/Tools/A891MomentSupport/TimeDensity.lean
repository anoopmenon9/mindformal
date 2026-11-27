import MindFormal.Tools.A891MomentSupport.NegativeGronwall
import MindFormal.Tools.PredictableVersion

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory Filter
open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open scoped NNReal Topology

theorem timeMeasure_map_interval (H : ℝ≥0) :
    (timeMeasure.restrict (Ioc 0 H)).map NNReal.toReal = volume.restrict (Ioc (0:ℝ) H) := by
  have he := measurableEmbedding_nnrealCoe
  have himg : NNReal.toReal '' Ioc 0 H = Ioc (0:ℝ) H := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
    · intro hx
      exact ⟨⟨x,hx.1.le⟩,⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩,rfl⟩
  rw [timeMeasure,he.restrict_comap,himg,he.map_comap,
    Measure.restrict_restrict he.measurableSet_range]
  congr 1
  exact inter_eq_right.mpr fun x hx ↦ ⟨⟨x,hx.1.le⟩,rfl⟩

/-- The finite-horizon negative-drift estimate in the native time domain. -/
theorem negative_gronwall_nnreal (H : ℝ≥0) {ν C : ℝ} (hν : 0 < ν)
    (m q : ℝ≥0 → ℝ) (hq : IntegrableOn q (Ioc 0 H) timeMeasure)
    (hm : ∀ t ≤ H, m t = m 0 + ∫ s in Ioc 0 t, q s ∂timeMeasure)
    (hd : ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), q t ≤ C-ν*m t) :
    m H ≤ Real.exp (-ν*H)*m 0 + C/ν*(1-Real.exp (-ν*H)) := by
  have he := measurableEmbedding_nnrealCoe
  have hqr : IntervalIntegrable (fun x : ℝ ↦ q x.toNNReal) volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg]
    change Integrable _ (volume.restrict _)
    rw [← timeMeasure_map_interval H,he.integrable_map_iff]
    simpa only [IntegrableOn,Function.comp_def,Real.toNNReal_coe] using hq
  have hdr : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) H),
      q t.toNNReal ≤ C-ν*m t.toNNReal := by
    rw [← timeMeasure_map_interval H,he.ae_map_iff]
    simpa only [Real.toNNReal_coe] using hd
  have hmr : ∀ t ∈ Icc (0:ℝ) H,
      m t.toNNReal = m (0:ℝ).toNNReal + ∫ s in (0:ℝ)..t, q s.toNNReal := by
    intro t ht
    have hh := hm t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [setIntegral_Ioc_timeMeasure] at hh
    simpa only [Real.toNNReal_zero,Real.toNNReal_of_nonneg ht.1,NNReal.coe_mk] using hh
  have hdi : ∀ᵐ t, t ∈ Icc (0:ℝ) H → q t.toNNReal ≤ C-ν*m t.toNNReal := by
    have hd' := (ae_restrict_iff' measurableSet_Ioc).mp hdr
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hd',hn] with t ht h0 htH
    exact ht ⟨lt_of_le_of_ne htH.1 (Ne.symm h0),htH.2⟩
  simpa only [Real.toNNReal_coe,Real.toNNReal_zero] using
    negative_gronwall H.coe_nonneg hν (fun t ↦ m t.toNNReal) (fun t ↦ q t.toNNReal) hqr hmr hdi

end
end MindFormal.A891MomentSupport
