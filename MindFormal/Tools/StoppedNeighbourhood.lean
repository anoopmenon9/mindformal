import MindFormal.Tools.ReflectedLocality
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false

/-! Bounded exits of continuous adapted paths. The positivity and stopping
properties are conclusions, including for a common exit of two paths. -/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open ItoFiltration
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

theorem coe_stopTime (x : WithTop ℝ≥0) (H : ℝ≥0) :
    (stopTime x H : WithTop ℝ≥0) = min (H : WithTop ℝ≥0) x := by
  induction x using WithTop.recTopCoe with
  | top => rw [min_top_right, stopTime_of_le le_top]
  | coe r => rw [stopTime, ← WithTop.coe_min]; rfl

theorem isStoppingTime_stopTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (H : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (stopTime (τ ω) H : WithTop ℝ≥0)) := by
  simp_rw [coe_stopTime]
  exact (isStoppingTime_const ℱ H).min hτ

omit mΩ in
theorem exitTime_pos {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (h0 : ‖Z 0 ω‖ < R) :
    0 < exitTime Z R ω := by
  apply lt_of_not_ge
  intro hn
  obtain ⟨s, hs, hb⟩ := (exitTime_le_iff hc 0).mp hn
  have he : s = 0 := le_antisymm hs bot_le
  exact (not_le_of_gt h0) (he ▸ hb)

omit mΩ in
theorem boundedExit_pos {Z : ℝ≥0 → Ω → I → ℝ} {R H : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (h0 : ‖Z 0 ω‖ < R) (hH : 0 < H) :
    0 < stopTime (exitTime Z R ω) H := by
  have hp := lt_min (show (0 : WithTop ℝ≥0) < H by exact_mod_cast hH)
    (exitTime_pos hc h0)
  rw [← coe_stopTime] at hp
  exact_mod_cast hp

omit mΩ in
theorem norm_le_before_boundedExit {Z : ℝ≥0 → Ω → I → ℝ} {R H : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) (h0 : ‖Z 0 ω‖ ≤ R) {s : ℝ≥0}
    (hs : s ≤ stopTime (exitTime Z R ω) H) : ‖Z s ω‖ ≤ R := by
  by_cases h : s = 0
  · simpa [h] using h0
  · apply norm_le_of_le_exitTime hc (pos_iff_ne_zero.mpr h)
    have he : (s : WithTop ℝ≥0) ≤ stopTime (exitTime Z R ω) H :=
      WithTop.coe_le_coe.mpr hs
    rw [coe_stopTime] at he
    exact he.trans (min_le_right _ _)

/-- Any positive-probability event retains positive probability on some
deterministic initial interval below a pathwise positive random time. -/
theorem positive_event_before_positive_time {μ : Measure Ω} {A : Set Ω}
    (hA : 0 < μ A) (τ : Ω → ℝ) (hτ : ∀ ω, 0 < τ ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < μ (A ∩ {ω | δ < τ ω}) := by
  have hex : ∃ n : ℕ, 0 < μ (A ∩ {ω | 1 / (n + 1 : ℝ) < τ ω}) := by
    by_contra hn
    push Not at hn
    have hz (n : ℕ) : μ (A ∩ {ω | 1 / (n + 1 : ℝ) < τ ω}) = 0 :=
      le_antisymm (hn n) bot_le
    have he : A = ⋃ n : ℕ, A ∩ {ω | 1 / (n + 1 : ℝ) < τ ω} := by
      ext ω
      constructor
      · intro hω
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hτ ω)
        exact mem_iUnion.mpr ⟨n, hω, hn⟩
      · intro hω
        obtain ⟨n, hn⟩ := mem_iUnion.mp hω
        exact hn.1
    exact (ne_of_gt hA) (he ▸ measure_iUnion_null hz)
  obtain ⟨n, hn⟩ := hex
  refine ⟨1 / (n + 1 : ℝ), by positivity, ?_, hn⟩
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

end
end MindFormal
