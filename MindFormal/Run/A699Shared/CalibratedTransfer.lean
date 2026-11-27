import MindFormal.Run.A699Shared.CalibratedWindow
import MindFormal.Tools.A699Shared.CalibratedBracketFrom
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

omit [Fintype J] in
/-- The same calibrated first-awareness read on a complete noisy native
experiment. The printed finite enclosure supplies only its actual entering
and complete-target error and its failure budget. The stopped native row,
fixed-chart Itô equation, loading-error excursion event, physical-floor
comparison, both closed-hit implications and both evaluated cosine-series
endpoints are constructed internally. All writers, values, traces, inputs
and original sources remain in E. Already-aware actual and nominal starts
are included; δT=0 with bY=0 incurs exactly zero loading-error failure.
Sol binds the preparation/probe enclosure to this shared transfer theorem. -/
theorem native_calibrated_bracket [Finite J] (a : A) (i : Fin (N a)) {χ α : ℝ} (j₀ : J)
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) {H : ℝ≥0} (hH : 0 < H)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {T x₀ δ₀ δ b εenv : ℝ} (hT : 0 ≤ T) (hx₀ : 0 ≤ x₀)
    (G : Set Ω) (hEnv : μ.real Gᶜ ≤ εenv) (hδ₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hbpos : 0 < δ → 0 < b)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → |activity E.observed a 0 ω i - x₀| ≤ δ₀ ∧
      ∀ t ≤ H, |target E.observed a t ω i - T| ≤ δ) :
    let ν := (E.observed.member a).activity.ν
    let l := calibratedLength ν χ T α
    let z := calibratedTransform ν χ T (min x₀ α)
    let εY := calibratedDistanceAllowance ν χ α δ₀ δ H b
    let εtot := min 1 (εenv + calibratedFailureAllowance ν χ α δ H b)
    max 0 (reflectedPassage H (l + εY) z - εtot) ≤
      μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ∧
    μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ≤
      min 1 (reflectedPassage H (max (l - εY) 0) z + εtot) := by
  let := Fintype.ofFinite J
  dsimp only
  obtain ⟨D, hX, hU⟩ := native_calibrated_window E a i j₀ hα.le hχ hc H hlo hup
  have hnom : min x₀ α ∈ Icc 0 α := ⟨le_min hx₀ hα.le, min_le_right _ _⟩
  have hencl : ∀ᵐ ω ∂μ, ω ∈ G → |D.X 0 ω - min x₀ α| ≤ δ₀ ∧
      ∀ t ≤ H, |D.U t ω - T| ≤ δ := by
    filter_upwards [hG, nativeBoundedTarget_original E a] with ω hg hu hω
    constructor
    · rw [hX, cappedActivity_zero]
      have hh := abs_min_sub_min_le_max (activity E.observed a 0 ω i) α x₀ α
      simp only [sub_self, abs_zero,
        max_eq_left (abs_nonneg (activity E.observed a 0 ω i - x₀))] at hh
      exact hh.trans (hg hω).1
    · intro t ht
      rw [hU]
      change |nativeBoundedTarget E a t ω i - T| ≤ δ
      rw [hu t i]
      exact (hg hω).2 t ht
  have hh := calibrated_window_bracket_from hH (E.observed.member a).activity.ν_pos
    hα hχ hT hnom D G hEnv hδ₀ hδ hb hbpos hencl
  have he : {ω | ∃ t ≤ H, α ≤ D.X t ω} =
      {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} := by
    rw [hX]
    ext ω
    exact cappedActivity_hit_iff (activity_continuous E.observed a ω i) le_rfl
  rwa [he] at hh

end
end MindFormal.A699Shared
