import MindFormal.Tools.ContinuousLevelHit
set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.ScalarExit
noncomputable section
open Set
open scoped NNReal

/-- Before the first closed level the strict reverse inequality holds. -/
theorem before_level {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {L : ℝ} {s t : ℝ≥0}
    (hit : levelHit X L ω = t) (hst : s < t) : X s ω < L := by
  apply lt_of_not_ge
  intro h
  have hh := (levelHit_le_iff hc L s).mpr ⟨s,le_rfl,h⟩
  rw [hit] at hh
  exact (not_le_of_gt hst) (WithTop.coe_le_coe.mp hh)

/-- The first absolute boundary supplies the whole closed pre-exit enclosure,
its strict interior and contact, with no path bound assumed. -/
theorem absolute_hit_geometry {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {L : ℝ} {t : ℝ≥0}
    (h0 : |X 0 ω| ≤ L) (hit : levelHit (fun t ω ↦ |X t ω|) L ω = t) :
    (∀ s ≤ t, |X s ω| ≤ L) ∧ (∀ s < t, |X s ω| < L) ∧ |X t ω| = L := by
  have contact := levelHit_contact hc.abs h0 hit
  have before : ∀ s < t, |X s ω| < L := fun s hs ↦ before_level (fun t ω ↦ |X t ω|) hc.abs hit hs
  refine ⟨fun s hs ↦ ?_,before,contact⟩
  rcases hs.lt_or_eq with h | h
  · exact (before s h).le
  · simpa only [h] using contact.le

/-- Each asymmetric interval is contained in the outer symmetric interval,
so its first exit occurs no later. -/
theorem inner_exit_le {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous fun t ↦ X t ω) {a b L : ℝ}
    (ha : -L ≤ a) (hb : b ≤ L) :
    levelHit (fun t ω ↦ |X t ω - (a + b) / 2|) ((b - a) / 2) ω ≤
      levelHit (fun t ω ↦ |X t ω|) L ω := by
  by_cases htop : levelHit (fun t ω ↦ |X t ω|) L ω=⊤
  · rw [htop]; exact le_top
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← ht]
  obtain ⟨s,hst,hs⟩ := (levelHit_le_iff hc.abs L t).mp ht.symm.le
  apply (levelHit_le_iff (hc.sub continuous_const).abs _ t).mpr
  refine ⟨s,hst,?_⟩
  rcases le_abs.mp hs with h | h
  · exact (show (b-a)/2 ≤ X s ω - (a + b) / 2 by linarith).trans (le_abs_self _)
  · exact (show (b-a)/2 ≤ -(X s ω - (a + b) / 2) by linarith).trans (neg_le_abs _)

/-- The centered absolute hit is the first exit of an arbitrary interval. -/
theorem asymmetric_hit_geometry {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {a b : ℝ} {t : ℝ≥0}
    (hab : a < b) (h0 : X 0 ω ∈ Icc a b)
    (hit : levelHit (fun t ω ↦ |X t ω - (a + b) / 2|) ((b - a) / 2) ω = t) :
    (∀ s < t, X s ω ∈ Ioo a b) ∧ (X t ω = a ∨ X t ω = b) := by
  have hh := absolute_hit_geometry (fun s ω ↦ X s ω - (a + b) / 2)
    (hc.sub continuous_const)
    (abs_le.mpr ⟨by linarith [h0.1],by linarith [h0.2]⟩) hit
  constructor
  · intro s hs
    have he := abs_lt.mp (hh.2.1 s hs)
    exact ⟨by linarith [he.1],by linarith [he.2]⟩
  · rcases (abs_eq (by linarith : 0≤(b-a)/2)).mp hh.2.2 with he | he
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

end
end MindFormal.ScalarExit
