import MindFormal.Tools.A640Standards.FirstExit
import MindFormal.Tools.A640Standards.AffineExit

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set A640Standards
open scoped NNReal ENNReal

/-- Exact necessary and sufficient whole-path condition. Outward failure
may accumulate at a passing weak endpoint. No endpoint failure is inferred
from equality with an infimum. The empty-exit convention is retained. -/
theorem exit_iff (passes : ℝ≥0 → Prop) (c : ℝ≥0) :
    FirstExit.outward passes = (c : ℝ≥0∞) ↔
      (∀ l, 0 < l → l < c → passes l) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ l, 0 < l ∧ c ≤ l ∧ l < c+δ ∧ ¬ passes l := by
  constructor
  · intro he
    have hi : ∀ l, 0 < l → l < c → passes l := by
      intro l hl hlc
      by_contra hf
      have hb : FirstExit.outward passes ≤ (l : ℝ≥0∞) := sInf_le ⟨l,hl,hf,rfl⟩
      rw [he] at hb
      exact (not_le_of_gt hlc) (by exact_mod_cast hb)
    refine ⟨hi,?_⟩
    intro δ hδ
    have hlt : FirstExit.outward passes < ((c+δ : ℝ≥0) : ℝ≥0∞) := by
      rw [he]
      exact_mod_cast lt_add_of_pos_right c hδ
    obtain ⟨x,⟨l,hl,hfail,rfl⟩,hx⟩ := sInf_lt_iff.mp hlt
    exact ⟨l,hl,le_of_not_gt (fun h ↦ hfail (hi l hl h)),by exact_mod_cast hx,hfail⟩
  · rintro ⟨hi,ho⟩
    apply le_antisymm
    · by_contra hn
      obtain ⟨b,hcb,hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_of_not_ge hn)
      have hcb' : c < b := by exact_mod_cast hcb
      obtain ⟨l,hl,_,hlb,hfail⟩ := ho (b-c) (tsub_pos_iff_lt.mpr hcb')
      have hlb' : l < b := by simpa only [add_tsub_cancel_of_le hcb'.le] using hlb
      have hx : FirstExit.outward passes ≤ (l : ℝ≥0∞) := sInf_le ⟨l,hl,hfail,rfl⟩
      exact (not_lt_of_ge hx) ((by exact_mod_cast hlb' : (l : ℝ≥0∞)<b).trans hb)
    · apply le_sInf
      rintro x ⟨l,hl,hfail,rfl⟩
      exact_mod_cast le_of_not_gt (fun h ↦ hfail (hi l hl h))

/-- A coefficient branch suffices only while it is valid. A root strictly
inside that branch transfers the actual exit; nothing is inferred at the
branch's exhaustion. -/
theorem exit_local {passes other : ℝ≥0 → Prop} {c R : ℝ≥0} (hcR : c < R)
    (same : ∀ l, 0 < l → l < R → (passes l ↔ other l))
    (he : FirstExit.outward passes = (c : ℝ≥0∞)) :
    FirstExit.outward other = (c : ℝ≥0∞) := by
  obtain ⟨hi,ho⟩ := (exit_iff passes c).mp he
  apply (exit_iff other c).mpr
  refine ⟨fun l hl hlc ↦ (same l hl (hlc.trans hcR)).mp (hi l hl hlc),?_⟩
  intro δ hδ
  have hsmall : 0 < min δ (R-c) := lt_min hδ (tsub_pos_iff_lt.mpr hcR)
  obtain ⟨l,hl,hcl,hlt,hfail⟩ := ho _ hsmall
  have hlR : l < R := hlt.trans_le (by
    calc
      c+min δ (R-c) ≤ c+(R-c) := add_le_add le_rfl (min_le_right _ _)
      _ = R := add_tsub_cancel_of_le hcR.le)
  exact ⟨l,hl,hcl,hlt.trans_le (add_le_add le_rfl (min_le_left _ _)),
    fun h ↦ hfail ((same l hl hlR).mpr h)⟩

/-- A passing weak endpoint can still be the exact first-exit infimum. -/
theorem passing_endpoint (c : ℝ≥0) :
    FirstExit.outward (fun l ↦ l ≤ c)=(c : ℝ≥0∞) ∧ c ≤ c := by
  exact ⟨FirstExit.cutoff _ _ (fun _ _ ↦ Iff.rfl),le_rfl⟩

end
end MindFormal.A654StandardsWhole
