import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set Filter Topology MeasureTheory

theorem right_positive_of_derivative {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivWithinAt f d (Ici 0) 0) (hd : 0<d) (hz : f 0=0) :
    ∃ δ : ℝ,0<δ ∧ ∀ t ∈ Ioo 0 δ,0<f t := by
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp h.Ioi_of_Ici
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ),0<f t := by
    filter_upwards [hl.eventually (eventually_gt_nhds hd),self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field,hz,sub_zero,sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp he

theorem positive_mass_at_small_time {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℝ → Ω → ℝ)
    (h : ∀ᵐ ω ∂μ,∃ δ : ℝ,0<δ ∧ ∀ t ∈ Ioo 0 δ,0<f t ω) :
    ∃ n : ℕ,0<μ {ω | 0<f (1/((n:ℝ)+1)) ω} := by
  let S : ℕ → Set Ω := fun n ↦ {ω | 0<f (1/((n:ℝ)+1)) ω}
  have hcover : μ (⋃ n,S n)=1 := by
    calc
      _=μ univ := measure_congr (by
        filter_upwards [h] with ω hω
        obtain ⟨δ,hδ,hpos⟩ := hω
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
        have hm : ω ∈ ⋃ n,S n := mem_iUnion.mpr ⟨n,hpos _ ⟨by positivity,hn⟩⟩
        exact propext (iff_true_intro hm))
      _=1 := measure_univ
  by_contra hn
  have hz (n : ℕ) : μ (S n)=0 := le_antisymm
    (le_of_not_gt (fun hp ↦ hn ⟨n,hp⟩)) bot_le
  have hh := measure_iUnion_null hz
  rw [hcover] at hh
  exact one_ne_zero hh

end
end MindFormal.A641Awareness
