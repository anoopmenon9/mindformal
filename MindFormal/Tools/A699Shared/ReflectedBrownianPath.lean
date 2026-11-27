import MindFormal.Tools.A699Shared.GlobalScalar
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- Reflection of the original continuous driver at zero, from an
arbitrary nonnegative entering position. The compact floor solver and its
proved prefix uniqueness construct one path on the full time axis. -/
def reflectedBrownianPath (z : ℝ) (w : ℝ≥0 → ℝ) (hc : Continuous w) : ℝ≥0 → ℝ :=
  globalScalar 0 0 z w hc

def reflectedBrownianPush (z : ℝ) (w : ℝ≥0 → ℝ) (hc : Continuous w) (t : ℝ≥0) : ℝ :=
  reflectedBrownianPath z w hc t - z - (w t - w 0)

theorem reflectedBrownianPath_continuous {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : Continuous (reflectedBrownianPath z w hc) :=
  globalScalar_continuous 0 0 hz w hc

theorem reflectedBrownianPath_zero {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : reflectedBrownianPath z w hc 0 = z :=
  globalScalar_zero 0 0 hz w hc

theorem reflectedBrownianPath_nonneg {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (t : ℝ≥0) :
    0 ≤ reflectedBrownianPath z w hc t := globalScalar_nonneg 0 0 hz w hc t

theorem reflectedBrownianPush_continuous {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : Continuous (reflectedBrownianPush z w hc) :=
  ((reflectedBrownianPath_continuous hz w hc).sub continuous_const).sub
    (hc.sub continuous_const)

theorem reflectedBrownianPush_zero {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) : reflectedBrownianPush z w hc 0 = 0 := by
  simp [reflectedBrownianPush, reflectedBrownianPath_zero hz]

/-- The constructed push is increasing and acts only at the physical
floor, on every finite interval. These properties are inherited from the
proved scalar solver; no regulator law or passage law is supplied. -/
theorem reflectedBrownianPush_local {z : ℝ} (hz : 0 ≤ z)
    (w : ℝ≥0 → ℝ) (hc : Continuous w) (H : ℝ≥0) :
    MonotoneOn (reflectedBrownianPush z w hc) (Icc 0 H) ∧
    ∀ a b : ℝ≥0, a ≤ b → b ≤ H →
      (∀ s ∈ Icc a b, 0 < reflectedBrownianPath z w hc s) →
        reflectedBrownianPush z w hc a = reflectedBrownianPush z w hc b := by
  obtain ⟨K, _, hm, hf, he⟩ := (globalScalar_dynamics 0 0 hz w hc H).regulator
  have hval (t : ℝ≥0) (ht : t ≤ H) : reflectedBrownianPush z w hc t =
      K ⟨t, t.coe_nonneg, ht⟩ := by
    have h := he ⟨t, t.coe_nonneg, ht⟩
    simp only [restrictScalar, ContinuousMap.coe_mk, Real.toNNReal_coe,
      Real.toNNReal_zero, NNReal.coe_zero, zero_mul, intervalIntegral.integral_zero, add_zero,
      globalScalar_zero 0 0 hz w hc] at h
    unfold reflectedBrownianPush reflectedBrownianPath
    linarith
  constructor
  · intro a ha b hb hab
    rw [hval a ha.2, hval b hb.2]
    exact hm (show (⟨a, a.coe_nonneg, ha.2⟩ : HorizonTime (H : ℝ)) ≤
      ⟨b, b.coe_nonneg, hb.2⟩ from hab)
  · intro a b hab hb hp
    rw [hval a (hab.trans hb), hval b hb]
    apply hf _ _ (show (a : ℝ) ≤ b from hab)
    intro s hs
    have hs' : s.val.toNNReal ∈ Icc a b := by
      constructor
      · exact (Real.le_toNNReal_iff_coe_le (show 0 ≤ s.val from s.property.1)).2 hs.1
      · exact Real.toNNReal_le_iff_le_coe.2 hs.2
    exact hp _ hs'

theorem reflectedBrownianPath_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (z : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (fun t ω ↦ reflectedBrownianPath z (fun s ↦ W s ω) (hc ω) t) :=
  globalScalar_adapted ℱ 0 0 z W hc ha

theorem reflectedBrownianPush_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (z : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (ha : StronglyAdapted ℱ W) :
    StronglyAdapted ℱ (fun t ω ↦ reflectedBrownianPush z (fun s ↦ W s ω) (hc ω) t) := by
  intro t
  exact (((reflectedBrownianPath_adapted ℱ z W hc ha) t).sub stronglyMeasurable_const).sub
    ((ha t).sub ((ha 0).mono (ℱ.mono bot_le)))

end
end MindFormal.A699Shared
