import MindFormal.Equations.A881CalibratedScan.HeldCrossing
import MindFormal.Tools.A699Shared.PassageTime

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A881CalibratedScan
noncomputable section
open Set CompanionAttention A699Shared
open scoped NNReal ENNReal

/-- Continuity turns the uniform native error into the first raw crossing,
including all earlier times. This is an event statement, not just a hit at a
chosen endpoint. Strict clearance is required on both sides. -/
theorem first_read_bracket (H : ℝ≥0) (f : C(HorizonTime (H : ℝ), ℝ))
    {ν K z b e : ℝ} (hν : 0 < ν) (he : 0 ≤ e)
    (hz : z < b - e) (ha : b + e < K)
    (hH : referenceLatency ν K z (b + e) ≤ H)
    (herr : ∀ t, |f t - referenceActivity ν K z t| ≤ e) :
    ∃ t : HorizonTime (H : ℝ),
      (t : ℝ) ∈ Icc (referenceLatency ν K z (b - e)) (referenceLatency ν K z (b + e)) ∧
      b ≤ f t ∧ (∀ s : HorizonTime (H : ℝ), s < t → f s < b) ∧
      compactFirstHit H.coe_nonneg b f = (t.val.toNNReal : ℝ≥0∞) := by
  have hzhi : z < b + e := by linarith
  let hi : HorizonTime (H : ℝ) :=
    ⟨referenceLatency ν K z (b + e), (reference_hit_pos hν hzhi ha).le, hH⟩
  have hh : b ≤ f hi := by
    have hx := (abs_le.mp (herr hi)).1
    have hr := reference_hit_level hν hzhi ha
    change referenceActivity ν K z hi = b + e at hr
    rw [hr] at hx
    linarith
  have hle := compactFirstHit_le_of_hit H.coe_nonneg b f hi hh
  obtain ⟨t, ht, hhit, hbefore⟩ := compactFirstHit_attained H b f
    (hle.trans (horizonClock_le_horizon H hi))
  have hthi : (t : ℝ) ≤ hi := by
    have hnn : t.val.toNNReal ≤ hi.val.toNNReal := ENNReal.coe_le_coe.mp (by rwa [← ht])
    have hrr : (t.val.toNNReal : ℝ) ≤ hi.val.toNNReal := by exact_mod_cast hnn
    simpa only [Real.coe_toNNReal _ t.property.1, Real.coe_toNNReal _ hi.property.1] using hrr
  refine ⟨t, ⟨?_, hthi⟩, hhit, hbefore, ht⟩
  by_contra! hlt
  have hx := (abs_le.mp (herr t)).2
  have hr := reference_before_hit hν hz (show b - e < K by linarith) hlt
  linarith

end
end MindFormal.A881CalibratedScan
