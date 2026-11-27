import MindFormal.Example.A617Choice.TrainingQueryBounds
import MindFormal.Tools.A617Choice.TrainingSharedInnovation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {d : ℕ} (G : PhysicalGlobalData (d + 3) 2 Unit Unit)

def queryHorizon {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) : ℝ≥0 :=
  ⟨a + h, add_nonneg ha hh⟩

def queryCut {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    HorizonTime ((queryHorizon ha hh : ℝ≥0) : ℝ) :=
  ⟨a, ha, le_add_of_nonneg_right hh⟩

def queryInnovation {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (i : Fin (d + 3)) :=
  shiftPath (queryCut ha hh)
    (pathCoordinate (G.toFinite (queryHorizon ha hh)).driver (.inr (.inl i)))

/-- The held reference uses the actual query interval's original innovation.
Its initial activity alone is zero; the native state is carried across the cut. -/
def noisyQuery {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (target : Fin (d + 3) → ℝ) (i : Fin (d + 3)) :=
  scalarOU (sub_nonneg.mpr (queryCut ha hh).property.2)
    ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ (target i) 0
    (queryInnovation G ha hh i)

set_option maxHeartbeats 800000 in
-- Elaborating the full finite native records requires this budget.
/-- RT1.15: same-innovation reflected comparison on the actual carried
query. This bound does not charge the retained offered activity innovation
as a small perturbation. The target condition is on the open-left interval,
so the old input at the cut is retained. -/
theorem noisy_query_enclosure {a h d0 e : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hd : 0 ≤ d0) (he : 0 ≤ e) (target : Fin (d + 3) → ℝ)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ d0)
    (htarget : ∀ s ∈ Ioc a (a + h), ∀ i, |G.target i s - target i| ≤ e) :
    ∀ t : HorizonTime ((queryHorizon ha hh : ℝ) - (queryCut ha hh : ℝ)), ∀ i,
      |mindActivity (G.state (a + t)) i - noisyQuery G ha hh target i t| ≤ d0 + e := by
  intro t i
  let H := queryHorizon ha hh
  let c := queryCut ha hh
  let hc : 0 ≤ (H : ℝ) - c := sub_nonneg.mpr c.property.2
  let D := G.toFinite H
  let x := shiftPath c (pathCoordinate (D.response D.coupledHistory) (.inr (.inl i)))
  let w := queryInnovation G ha hh i
  let y := noisyQuery G ha hh target i
  let q : ℝ → ℝ := fun r ↦ if r = 0 then target i else G.target i (a + r)
  have hx : ScalarDynamics hc x w
      (fun r ↦ G.data.activity.ν * (q r - x.IccExtend hc r)) := by
    apply (G.activity_window_dynamics H c i).congr_forcing
    intro r hr
    change G.data.activity.ν * (G.target i (a + r) - x.IccExtend hc r) = _
    simp only [q, ite_eq_right (ne_of_gt hr.1)]
  have hy := scalarOU_dynamics hc
    (⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩ : ℝ≥0) (target i) (le_rfl : (0 : ℝ) ≤ 0) w
  have hzero : y ⟨0, le_rfl, hc⟩ = 0 := scalarOU_initial hc _ _ le_rfl w
  have hx0 : x ⟨0, le_rfl, hc⟩ = mindActivity (G.state a) i := by
    rw [G.shift_activity]
    simp [c, queryCut]
  have enc := Training.same_innovation_error hc G.data.activity.ν_pos.le x y w
    _ _ q (fun _ ↦ target i) hx hy
    (by
      intro s
      rw [show x.IccExtend hc s = x s from Set.IccExtend_val hc x s])
    (by
      intro s
      change G.data.activity.ν * (target i - y.IccExtend hc s) = _
      rw [show y.IccExtend hc s = y s from Set.IccExtend_val hc y s]
      )
    hd he (by
      rw [hzero, hx0, sub_zero]
      have hphys : PhysicalMindState (G.state a) := (G.realPath a).property
      rw [abs_of_nonneg (hphys.1 i)]
      exact hstart i) t (by
        intro s hs
        dsimp only [q]
        split_ifs with h0
        · simpa using he
        · apply htarget (a + s) ?_ i
          have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm h0)
          have hsu : (s : ℝ) ≤ h := by
            have hs' := s.property.2
            change (s : ℝ) ≤ a + h - a at hs'
            linarith
          exact ⟨by linarith, by linarith⟩)
  rw [G.shift_activity] at enc
  exact enc

end
end MindFormal.A617Choice.TrainingFamily
