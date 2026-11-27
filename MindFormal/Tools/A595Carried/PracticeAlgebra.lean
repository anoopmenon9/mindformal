import MindFormal.Tools.A595Carried.OmissionFilters

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried
noncomputable section

theorem product_error (a b A B : ℝ) :
    |a*b-A*B| ≤ |a| * |b-B|+|B| * |a-A| := by
  have he : a*b-A*B=a*(b-B)+B*(a-A) := by ring
  rw [he]
  simpa only [abs_mul] using abs_add_le (a*(b-B)) (B*(a-A))

theorem omission_filter_bounds {t : ℝ} (ht : 0 ≤ t) :
    OmissionLeading.Z0 t ∈ Set.Icc (0:ℝ) 1 ∧
      OmissionLeading.Z1 t ∈ Set.Icc (0:ℝ) 1 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    norm_num [OmissionLeading.Z0,OmissionLeading.Z1]
  · have hh := OmissionLeading.filters_positive h
    exact ⟨⟨hh.1.le.trans hh.2.1.le,hh.2.2.le⟩,
      ⟨hh.1.le,hh.2.1.le.trans hh.2.2.le⟩⟩

theorem neutral_leading_error {m β r x W p r₀ x₀ p₀ Ep Ex Er K Y : ℝ}
    (hm : 0 ≤ m) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hr : |r| ≤ 1) (hx : |x| ≤ Y) (hw : |W| ≤ K)
    (hp₀ : |p₀| ≤ K) (hx₀ : |x₀| ≤ K)
    (heP : |p - p₀| ≤ Ep) (heX : |x - x₀| ≤ Ex) (heR : |r - r₀| ≤ Er)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hEp : 0 ≤ Ep) (hEx : 0 ≤ Ex) (hEr : 0 ≤ Er) :
    |m*((1-β)*r*(-p)+β*x*(r-W))-m*((1-β)*r₀*(-p₀)+β*x₀*r₀)| ≤
      m*(Ep+Ex+2*K*Er+K*Y) := by
  have hp : |r*p-r₀*p₀| ≤ Ep+K*Er := by
    have hh := product_error r p r₀ p₀
    have h1 := mul_le_mul hr heP (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := mul_le_mul hp₀ heR (abs_nonneg _) hK
    nlinarith
  have hxr : |x*r-x₀*r₀| ≤ Ex+K*Er := by
    have hh := product_error r x r₀ x₀
    have h1 := mul_le_mul hr heX (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := mul_le_mul hx₀ heR (abs_nonneg _) hK
    simpa only [mul_comm x r,mul_comm x₀ r₀] using (hh.trans (by nlinarith))
  have hl : |x*W| ≤ K*Y := by rw [abs_mul]; nlinarith [mul_le_mul hx hw (abs_nonneg _) hY]
  have he : m*((1-β)*r*(-p)+β*x*(r-W))-m*((1-β)*r₀*(-p₀)+β*x₀*r₀)=
      m*(-(1-β)*(r*p-r₀*p₀)+β*(x*r-x₀*r₀)-β*(x*W)) := by ring
  have hβ0 := hβ.1
  have hβ1 := hβ.2
  rw [he,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_left _ hm
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hβ1),
    abs_of_nonneg hβ0]
  have hp' := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hβ1)
  have hx' := mul_le_mul_of_nonneg_left hxr hβ0
  have hl' := mul_le_mul_of_nonneg_left hl hβ0
  have h1 : (1-β)*(Ep+K*Er) ≤ Ep+K*Er := by
    nlinarith [mul_nonneg hβ0 (show 0 ≤ Ep+K*Er by positivity)]
  have h2 : β*(Ex+K*Er) ≤ Ex+K*Er := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) (show 0 ≤ Ex+K*Er by positivity)]
  have h3 : β*(K*Y) ≤ K*Y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ1) (mul_nonneg hK hY)]
  nlinarith

end
end MindFormal.A595Carried
