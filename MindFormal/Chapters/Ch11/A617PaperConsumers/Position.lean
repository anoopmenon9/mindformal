import MindFormal.Tools.A617PaperConsumers.Position
import MindFormal.Chapters.Ch11.A617PaperConsumers.Obstructions

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped NNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

theorem native_trace_error (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {H r₀ Er Ex : ℝ} {x₀ : ℝ → ℝ} (hl : 0 < G.data.rate l) (hH : 0 ≤ H)
    (hx₀ : IntervalIntegrable x₀ volume 0 H)
    (hr : |mindTrace (G.state 0) i l - r₀| ≤ Er)
    (hpath : ∀ s ∈ Icc 0 H, |G.x s i - x₀ s| ≤ Ex) :
    |mindTrace (G.state H) i l - expConv (G.data.rate l) r₀ x₀ H| ≤
      Real.exp (-G.data.rate l * H) * Er + (1 - Real.exp (-G.data.rate l * H)) * Ex := by
  rw [actual_trace_convolution G i l hH, ← expConv_eq]
  exact filter_error hl hH
    (((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _) hx₀ hr hpath

theorem separated_trace_bounds {a b a₀ b₀ E : ℝ}
    (ha : |a - a₀| ≤ E) (hb : |b - b₀| ≤ E) (hgap : 2 * E < b₀ - a₀) : a < b := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  linarith

/-- 25.2.17. P: every actual native activity path, D4 rate and full
gain/value/focus/act history; a named first/last rectangular comparison of
height X and duration d. H: positive rate/duration for that comparison;
its actual input-to-activity and entering-trace error bounds when used.
C: CO1.23, the exact three-slot contrast, the sharp D4 error allowance,
and strict separation whenever the contrast exceeds twice that allowance.
Separately the same complete interactive experiment with opposite exclusive
role requests pays the two-error floor, even with distinct position traces.
An analyst's position separation supplies no unreceived role or free native
response decoder. The actual profile error remains a part-4/5 obligation. -/
@[clause "25.2" 17]
theorem result_25_2_17_L622 :
    (∀ (G : PhysicalGlobalData N n T Λ) i l t, 0 ≤ t →
      mindTrace (G.state t) i l = Real.exp (-G.data.rate l * t) * mindTrace (G.state 0) i l +
        G.data.rate l * (∫ s in (0 : ℝ)..t,
          Real.exp (-G.data.rate l * (t - s)) * G.x s i)) ∧
    (∀ lr d X : ℝ, 0 < lr → 0 < d →
      expConv lr 0 (rectangle (2 * d) d X) (3 * d) - expConv lr 0 (rectangle 0 d X) (3 * d) =
        X * (1 - Real.exp (-lr * d)) * (1 - Real.exp (-2 * lr * d))) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) i l H r₀ Er Ex (x₀ : ℝ → ℝ),
      0 < G.data.rate l → 0 ≤ H → IntervalIntegrable x₀ volume 0 H →
      |mindTrace (G.state 0) i l - r₀| ≤ Er →
      (∀ s ∈ Icc 0 H, |G.x s i - x₀ s| ≤ Ex) →
      |mindTrace (G.state H) i l - expConv (G.data.rate l) r₀ x₀ H| ≤
        Real.exp (-G.data.rate l * H) * Er + (1 - Real.exp (-G.data.rate l * H)) * Ex) ∧
    (∀ a b a₀ b₀ E : ℝ, |a - a₀| ≤ E → |b - b₀| ≤ E → 2 * E < b₀ - a₀ → a < b) ∧
    (∀ (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (extra : Ω → Y),
      Measurable extra → ∀ A B : Set (FullRecord N n T Λ H Y),
      MeasurableSet A → MeasurableSet B → Disjoint A B →
      1 ≤ (nativeRecordLaw E H extra).real Aᶜ + (nativeRecordLaw E H extra).real Bᶜ) :=
  ⟨fun G i l _ ht ↦ actual_trace_convolution G i l ht,
    fun _ _ X hl hd ↦ position_contrast hl hd X,
    fun G i l _ _ _ _ _ ↦ native_trace_error G i l,
    fun _ _ _ _ _ ↦ separated_trace_bounds, native_record_obstruction⟩

end
end MindFormal.A617PaperConsumers
