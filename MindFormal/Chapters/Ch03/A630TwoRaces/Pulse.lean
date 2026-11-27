import MindFormal.Tools.A630TwoRaces.Pulse
import MindFormal.Run.A630TwoRaces.NativePaths
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 03.20.44. P: the direct signed response to a rectangular attention
increment, with all other event information held fixed. H: positive activity
rate, nonnegative pulse widths, and a time after onset. C: the exact positive
exponential weight, its duration order and finite-branch derivative. A signed
increment retains its sign; a negative increment becomes more negative as
the width increases. This asserts no order for the coupled later winner. -/
@[clause "03.20" 44]
theorem result_03_20_44_L633 {ν F ρ ρ' t : ℝ} (hν : 0 < ν)
    (hρ : 0 ≤ ρ) (hwidth : ρ ≤ ρ') (ht : F ≤ t) (d : ℝ) :
    (ν * (∫ s in F..min t (F+ρ), Real.exp (-ν*(t-s)) * d) =
      d * pulseWeight ν (t-F) ρ) ∧
    0 ≤ pulseWeight ν (t-F) ρ ∧
    (F < t → 0 < ρ → 0 < pulseWeight ν (t-F) ρ) ∧
    pulseWeight ν (t-F) ρ ≤ pulseWeight ν (t-F) ρ' ∧
    (0 ≤ d → d * pulseWeight ν (t-F) ρ ≤ d * pulseWeight ν (t-F) ρ') ∧
    (d ≤ 0 → d * pulseWeight ν (t-F) ρ' ≤ d * pulseWeight ν (t-F) ρ) ∧
    (F < t → ρ < t-F → HasDerivAt (fun r ↦ d * pulseWeight ν (t-F) r)
      (d * (ν * Real.exp (-ν*(t-F-ρ)))) ρ) := by
  have hm := pulseWeight_mono hν.le hρ hwidth (z := t-F)
  exact ⟨rectangular_contribution hν hρ ht d, pulseWeight_nonnegative hν.le hρ,
    fun htime hpos ↦ pulseWeight_positive hν (sub_pos.mpr htime) hpos, hm,
    fun hd ↦ mul_le_mul_of_nonneg_left hm hd,
    fun hd ↦ mul_le_mul_of_nonpos_left hm hd,
    fun htime hbranch ↦ (pulseWeight_derivative (ν := ν)
      (sub_pos.mpr htime) hbranch).const_mul d⟩

/-- 03.20.12. P: TR1.8's auxiliary fixed-target/value/feedback segment,
begun by its native focus at F. H: nonnegative starts and targets, a positive
rate and pulse width, continuous monotone fixed-value reads; the segment
targets are recalculated with the same complete normalization pool. C: the
minimum of the exact zero/finite/infinite passage times evaluates the action
search through pulse release, with its current score maximum and priority.
The actual next focus release is F+rho and IV is reapplied there. No pulse
ending is turned into an arbitrary ban on the next focus. -/
@[clause "03.20" 12]
theorem result_03_20_12_L633 {k : ℕ} {ν ρ F HY : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (σ g : ℝ) (J z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) (d : ℝ)
    (read : Fin k → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i))
    (bar : ℝ) (mask : Fin k → Bool) (i : Fin k)
    {gY fY : ℝ → Fin k → ℝ} (Y : NativeSchedule gY fY HY ρ)
    (focus : (Y.search 0).event = some (F, i))
    (O : NativeSearch
      (fun t j ↦ if mask j then read j (referenceActivity ν
        (normalizedTarget σ g (Function.update J i (J i + d)) j)
        (referenceActivity ν (normalizedTarget σ g J j) (z j) F) t).toNNReal - bar else -1)
      (fun t j ↦ read j (referenceActivity ν
        (normalizedTarget σ g (Function.update J i (J i + d)) j)
        (referenceActivity ν (normalizedTarget σ g J j) (z j) F) t).toNNReal) 0 ρ) :
    let target := normalizedTarget σ g (Function.update J i (J i+d))
    let start := fun j ↦ referenceActivity ν (normalizedTarget σ g J j) (z j) F
    let crossing := heldFirstTime ν target start
      (fun j ↦ readRequirement (read j) bar) (Finset.univ.filter fun j ↦ mask j = true)
    (∀ t ∈ Icc 0 ρ, firstTime O ≤ (t : WithTop ℝ) ↔ crossing ≤ (t : WithTop ℝ)) ∧
    (O.event = none ↔ (ρ : WithTop ℝ) < crossing) ∧
    (∀ t j, O.event = some (t, j) ↔ 0 ≤ t ∧ t ≤ ρ ∧
      mask j = true ∧ bar ≤ read j (referenceActivity ν (target j) (start j) t).toNNReal ∧
      (∀ s, 0 ≤ s → s < t → ∀ l, mask l = true →
        read l (referenceActivity ν (target l) (start l) s).toNNReal < bar) ∧
      (∀ l, mask l = true → bar ≤ read l (referenceActivity ν (target l) (start l) t).toNNReal →
        read l (referenceActivity ν (target l) (start l) t).toNNReal ≤
          read j (referenceActivity ν (target j) (start j) t).toNNReal) ∧
      (∀ l, mask l = true → bar ≤ read l (referenceActivity ν (target l) (start l) t).toNNReal →
        read l (referenceActivity ν (target l) (start l) t).toNNReal =
          read j (referenceActivity ν (target j) (start j) t).toNNReal → j ≤ l)) ∧
    Y.release 1 = F+ρ ∧
    (∀ t j, (Y.search 1).event = some (t, j) ↔ F+ρ ≤ t ∧ t ≤ HY ∧
      0 ≤ gY t j ∧ (∀ s, F+ρ ≤ s → s < t → ∀ l, gY s l < 0) ∧
      (∀ l, 0 ≤ gY t l → fY t l ≤ fY t j) ∧
      (∀ l, 0 ≤ gY t l → fY t l = fY t j → j ≤ l)) := by
  dsimp only
  have nonneg (K : Fin k → ℝ) (j) : 0 ≤ normalizedTarget σ g K j := le_max_right _ _
  have hs (j) : 0 ≤ referenceActivity ν (normalizedTarget σ g J j) (z j) F :=
    reference_nonnegative hν.le (nonneg J j) (hz j) hF
  obtain ⟨ht, hn, he⟩ := held_action_evaluation hν hρ.le _ _ (nonneg _) hs read hm bar mask O
  have hr := Y.next_release 0 F i focus
  refine ⟨ht, hn, he, hr, ?_⟩
  intro t j
  rw [native_event_iff (Y.search 1), hr]

end
end MindFormal.A630TwoRaces
