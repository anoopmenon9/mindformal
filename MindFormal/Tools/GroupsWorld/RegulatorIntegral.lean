import MindFormal.Tools.OwnNoiseToolkit.FVParts
import MindFormal.Tools.Skorokhod
set_option linter.style.header false

/-! A continuous increasing regulator supported on zero contacts has
zero Stieltjes integral against the reflected coordinate. No time density
is imposed on the regulator. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Filter Set
open scoped NNReal Topology
open MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian

theorem monotone_stieltjes_zero (T : ℝ≥0) (L X : ℝ≥0 → ℝ)
    (hL : MonotoneOn L (Icc 0 T))
    (hLc : ContinuousOn L (Icc 0 T)) (hXc : ContinuousOn X (Icc 0 T))
    (hX : ∀ s ∈ Icc 0 T, 0 ≤ X s)
    (hflat : ∀ a b : ℝ≥0, a ≤ b → b ≤ T →
      (∀ s ∈ Icc a b, 0 < X s) → L a = L b) :
    StieltjesParts.localIntegral T L X = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  have hLv : BoundedVariationOn L (Icc 0 T) := hL.boundedVariationOn
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hC s hs)
  have hlim := OwnNoiseToolkit.tendsto_left_sums_integral_local T L X hLv hLc hXc
  have hzero : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X (unifPart T n k) *
      (L (unifPart T n (k + 1)) - L (unifPart T n k))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set η := ε / (|L T - L 0| + 1)
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hXc) η hη
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually_lt_const hδ]
      with n hn hmesh
    have hmem {k : ℕ} (hk : k ≤ n) : unifPart T n k ∈ Icc 0 T :=
      ⟨bot_le, unifPart_le_T hk⟩
    have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
        |X (unifPart T n k) * (L (unifPart T n (k + 1)) - L (unifPart T n k))|
          ≤ η * (L (unifPart T n (k + 1)) - L (unifPart T n k)) := by
      have hk' := Finset.mem_range.mp hk
      set a := unifPart T n k
      set b := unifPart T n (k + 1)
      have hab : a ≤ b := unifPart_mono T n (Nat.le_succ k)
      have haT := hmem hk'.le
      have hbT := hmem hk'
      have hd : 0 ≤ L b - L a := sub_nonneg.mpr (hL haT hbT hab)
      by_cases he : L a = L b
      · simp only [he, sub_self, mul_zero, abs_zero, le_refl]
      · have hz : ∃ s ∈ Icc a b, X s = 0 := by
          by_contra hz
          apply he
          apply hflat a b hab hbT.2
          intro s hs
          have hsT : s ∈ Icc 0 T := ⟨bot_le, hs.2.trans hbT.2⟩
          exact lt_of_le_of_ne (hX s hsT) (Ne.symm fun hx ↦ hz ⟨s, hs, hx⟩)
        obtain ⟨s, hs, hXs⟩ := hz
        have hsT : s ∈ Icc 0 T := ⟨bot_le, hs.2.trans hbT.2⟩
        have hdist : dist a s < δ := by
          calc
            dist a s = (s : ℝ) - a := by
              rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hs.1))]
              ring
            _ ≤ (b : ℝ) - a := sub_le_sub_right (by exact_mod_cast hs.2) _
            _ = (T : ℝ) / n := by
              dsimp [a, b, unifPart]
              push_cast
              ring
            _ < δ := hmesh
        have hx : |X a| ≤ η := by
          have hh := hmod a haT s hsT hdist
          simpa only [hXs, dist_zero_right, Real.norm_eq_abs] using hh.le
        rw [abs_mul, abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right hx hd
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ ∑ k ∈ Finset.range n, η *
          (L (unifPart T n (k + 1)) - L (unifPart T n k)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
      _ = η * (L T - L 0) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ L (unifPart T n k)) n]
        simp [unifPart, ne_of_gt hn]
      _ ≤ η * |L T - L 0| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
      _ < ε := by
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (L T - L 0)]
  exact tendsto_nhds_unique hlim hzero

end
end MindFormal.GroupsWorld
