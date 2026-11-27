import MindFormal.Tools.A617Transaction.Gaussian
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set A617Market
open scoped BigOperators

def affineMoneyCutoff (dx good intercept slope : ℝ) : ℝ := (dx+good-intercept)/slope
def moneyQuantile (cutoff spread slope u : ℝ) : ℝ := cutoff-spread/slope*normalQuantile u

/-- The complete affine bank read fixes the mean and every interpolated
cutoff. Finite bracketing is a property of the tested grid, not a claim of
additional represented prices or of an actual unique median. -/
theorem affine_money_cutoffs {χ s : ℝ} (hχ : 0 < χ) (hs : 0 < s)
    (dx good intercept : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∀ p,dx+good-(intercept+χ*p)=χ*(affineMoneyCutoff dx good intercept χ-p)) ∧
    normalCDF (χ*(affineMoneyCutoff dx good intercept χ-affineMoneyCutoff dx good intercept χ)/s)=1/2 ∧
    normalCDF (χ*(affineMoneyCutoff dx good intercept χ-
      moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u)/s)=u ∧
    (∀ lo hi,lo ≤ moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u →
      moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u ≤ hi →
      normalCDF (χ*(affineMoneyCutoff dx good intercept χ-hi)/s) ≤ u ∧
      u ≤ normalCDF (χ*(affineMoneyCutoff dx good intercept χ-lo)/s)) := by
  have hq : χ*(affineMoneyCutoff dx good intercept χ-
      moneyQuantile (affineMoneyCutoff dx good intercept χ) s χ u)/s=normalQuantile u := by
    unfold moneyQuantile
    field_simp
    ring
  refine ⟨?_,?_,by rw [hq,normalCDF_quantile hu],?_⟩
  · intro p
    unfold affineMoneyCutoff
    field_simp
    ring
  · simpa using normalCDF_zero
  · intro lo hi hlo hhi
    rw [← normalCDF_quantile hu]
    constructor
    · apply normalCDF_strictMono.monotone
      rw [← hq]
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_left (by linarith) hχ.le
    · apply normalCDF_strictMono.monotone
      rw [← hq]
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_left (by linarith) hχ.le

/-- Signed read weights and every value kind/horizon remain in the
acquired affine bank contraction. -/
theorem affine_bank_contrast {I : Type*} [Fintype I]
    (ell good intercept slope : I → ℝ) (dx p : ℝ) :
    dx+∑ i,ell i*(good i-(intercept i+slope i*p))=
      dx+(∑ i,ell i*(good i-intercept i))-(∑ i,ell i*slope i)*p := by
  simp only [mul_sub,Finset.sum_sub_distrib,mul_add,Finset.sum_add_distrib,
    ←mul_assoc,←Finset.sum_mul]
  ring

theorem finite_price_bracket (grid : Finset ℝ) (root : ℝ)
    (hlo : ∃ p ∈ grid,p ≤ root) (hhi : ∃ p ∈ grid,root ≤ p) :
    ∃ lo ∈ grid,∃ hi ∈ grid,lo ≤ root ∧ root ≤ hi ∧
      (∀ p ∈ grid,p ≤ root → p ≤ lo) ∧ (∀ p ∈ grid,root ≤ p → hi ≤ p) := by
  classical
  have hl : (grid.filter (fun p ↦ p ≤ root)).Nonempty := by
    obtain ⟨p,hp,hpr⟩ := hlo
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpr⟩⟩
  have hh : (grid.filter (fun p ↦ root ≤ p)).Nonempty := by
    obtain ⟨p,hp,hpr⟩ := hhi
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpr⟩⟩
  obtain ⟨lo,hlo,hmax⟩ := Finset.exists_max_image _ id hl
  obtain ⟨hi,hhi,hmin⟩ := Finset.exists_min_image _ id hh
  refine ⟨lo,(Finset.mem_filter.mp hlo).1,hi,(Finset.mem_filter.mp hhi).1,
    (Finset.mem_filter.mp hlo).2,(Finset.mem_filter.mp hhi).2,?_,?_⟩
  · intro p hp hpr
    exact hmax p (Finset.mem_filter.mpr ⟨hp,hpr⟩)
  · intro p hp hpr
    exact hmin p (Finset.mem_filter.mpr ⟨hp,hpr⟩)

end
end MindFormal.A617Transaction
