import MindFormal.Tools.A640Standards.FirstExit

set_option linter.style.header false

namespace MindFormal.A640Standards.FirstExit
noncomputable section
open Set
open scoped NNReal ENNReal

/-- A solved whole-line cutoff gives an evaluated first exit. The value
at the boundary itself retains the original weak convention. -/
theorem cutoff (passes : ℝ≥0 → Prop) (c : ℝ≥0)
    (test : ∀ l, 0 < l → (passes l ↔ l ≤ c)) : outward passes=(c : ℝ≥0∞) := by
  apply le_antisymm
  · by_contra hn
    obtain ⟨b,hcb,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hn)
    have hcb' : c < b := by exact_mod_cast hcb
    have hpos : 0 < b := lt_of_le_of_lt (show 0 ≤ c from c.property) hcb'
    have he : outward passes ≤ (b : ℝ≥0∞) := sInf_le ⟨b,hpos,fun h ↦
      (not_le.mpr hcb') ((test _ hpos).mp h),rfl⟩
    exact (not_lt_of_ge he) hb
  · apply le_sInf
    rintro x ⟨l,hl,hn,rfl⟩
    exact_mod_cast (le_of_lt (lt_of_not_ge (fun h ↦ hn ((test l hl).mpr h))))

theorem affine_root {a b z : ℝ} (hb : b ≠ 0) : a+b*z=0 ↔ z= -a/b := by
  rw [eq_div_iff hb]
  constructor <;> intro h <;> nlinarith

theorem cutoff_strict (passes : ℝ≥0 → Prop) (c : ℝ≥0)
    (test : ∀ l, 0 < l → (passes l ↔ l < c)) : outward passes=(c : ℝ≥0∞) := by
  apply le_antisymm
  · by_contra hn
    obtain ⟨b,hcb,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hn)
    have hcb' : c < b := by exact_mod_cast hcb
    have hpos : 0 < b := lt_of_le_of_lt c.property hcb'
    have he : outward passes ≤ (b : ℝ≥0∞) := sInf_le ⟨b,hpos,
      fun h ↦ (not_lt_of_ge hcb'.le) ((test b hpos).mp h),rfl⟩
    exact (not_lt_of_ge he) hb
  · apply le_sInf
    rintro x ⟨l,hl,hn,rfl⟩
    exact_mod_cast (le_of_not_gt (fun h ↦ hn ((test l hl).mpr h)))

end
end MindFormal.A640Standards.FirstExit
