import MindFormal.Equations.NativeRecursion
import MindFormal.Tools.A699Shared.PassageTime
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport
noncomputable section
open Set A699Shared
open scoped NNReal ENNReal

/-- A recorded first native winner has exactly the closed first-hit time
of its own continuous qualifying score. Other candidates and their ranking
remain part of the native schedule. -/
theorem native_first_hit {N : ℕ} {g v : ℝ → Fin N → ℝ} (H : ℝ≥0) {p : ℝ}
    (S : NativeSchedule g v H p) {t : ℝ} {i : Fin N}
    (he : (S.search 0).event = some (t, i))
    (f : C(HorizonTime (H : ℝ), ℝ)) (α : ℝ)
    (hg : ∀ s : HorizonTime (H : ℝ), g s i = f s-α) :
    compactFirstHit H.coe_nonneg α f = (t.toNNReal : ℝ≥0∞) := by
  have ha := (S.search 0).attained t i he
  rw [S.initial_release] at ha
  let u : HorizonTime (H : ℝ) := ⟨t,ha.1,ha.2.1⟩
  have hu : α ≤ f u := by
    have hh := ha.2.2
    rw [show g t i = f u-α from hg u] at hh
    linarith
  have hle := compactFirstHit_le_of_hit H.coe_nonneg α f u hu
  change compactFirstHit H.coe_nonneg α f = horizonClock u
  apply le_antisymm hle
  by_contra hn
  obtain ⟨s,hs,hq,_⟩ := compactFirstHit_attained H α f
    (hle.trans (horizonClock_le_horizon H u))
  change compactFirstHit H.coe_nonneg α f = horizonClock s at hs
  have hsu : s < u := horizonClock_strictMono.lt_iff_lt.mp
    (show horizonClock s < horizonClock u by rw [← hs]; exact lt_of_not_ge hn)
  have hneg := (S.search 0).earliest t i he s
    (by rw [S.initial_release]; exact s.property.1) hsu i
  rw [hg] at hneg
  linarith

end
end MindFormal.CompanionNativeSupport
