import MindFormal.Run.A699Shared.CalibratedTransfer
import MindFormal.Tools.A699Shared.RaceInitial
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Identifies the actual native calibrated awareness probability when
its complete target is the printed constant reference target. This is a
corollary of the constructed native transfer with zero errors and zero
failure, not an assumed scalar law. Includes zero deadline, zero awareness
and every already-aware entering value. The general noisy native transfer
does not require a constant target and remains in `native_calibrated_bracket`. -/
theorem native_calibrated_passage (a : A) (i : Fin (N a)) {χ α T x₀ : ℝ} (j₀ : J)
    (hα : 0 ≤ α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hT : 0 ≤ T) (hx₀ : 0 ≤ x₀)
    (hinit : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x₀)
    (htarget : ∀ᵐ ω ∂μ, ∀ t ≤ H, target E.observed a t ω i = T) :
    μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} =
      if α ≤ x₀ then 1 else if H = 0 then 0 else
        calibratedPassage (E.observed.member a).activity.ν χ T α x₀ H := by
  by_cases ha : α ≤ x₀
  · rw [ite_eq_left ha]
    have hp := probability_of_ae_iff μ {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i}
      True (by
        filter_upwards [hinit] with ω hi
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, bot_le, by rwa [hi]⟩⟩)
    simpa using hp
  · rw [ite_eq_right ha]
    by_cases hH : H = 0
    · rw [ite_eq_left hH]
      subst H
      have hp := probability_of_ae_iff μ {ω | ∃ t ≤ (0 : ℝ≥0),
        α ≤ activity E.observed a t ω i} False (by
          filter_upwards [hinit] with ω hi
          constructor
          · rintro ⟨t, ht, hh⟩
            have ht0 : t = 0 := le_antisymm ht bot_le
            rw [ht0, hi] at hh
            exact ha hh
          · exact False.elim)
      simpa using hp
    · rw [ite_eq_right hH]
      have hHp : 0 < H := pos_iff_ne_zero.2 hH
      have hap : 0 < α := hx₀.trans_lt (lt_of_not_ge ha)
      have henv : μ.real (univ : Set Ω)ᶜ ≤ (0 : ℝ) := by simp
      have hencl : ∀ᵐ ω ∂μ, ω ∈ (univ : Set Ω) →
          |activity E.observed a 0 ω i - x₀| ≤ (0 : ℝ) ∧
          ∀ t ≤ H, |target E.observed a t ω i - T| ≤ (0 : ℝ) := by
        filter_upwards [hinit, htarget] with ω hi ht _
        simp only [hi, sub_self, abs_zero, le_refl, true_and]
        intro t hth
        simp [ht t hth]
      have hh := native_calibrated_bracket E a i j₀ hap hχ hc hHp hlo hup hT hx₀
        univ henv (le_refl 0) (le_refl 0) (le_refl 0) (fun h ↦ (lt_irrefl _ h).elim) hencl
      have hm : min x₀ α = x₀ := min_eq_left (le_of_not_ge ha)
      have hlt := calibrated_transform_strictMono (E.observed.member a).activity.ν_pos
        hα hχ hT (show x₀ ∈ Icc 0 α from ⟨hx₀, le_of_not_ge ha⟩)
        ⟨hα, le_rfl⟩ (lt_of_not_ge ha)
      have hl := calibrated_length_pos (E.observed.member a).activity.ν_pos hap hχ hT
      change calibratedTransform (E.observed.member a).activity.ν χ T x₀ <
        calibratedLength (E.observed.member a).activity.ν χ T α at hlt
      have hh' : reflectedPassage H
            (calibratedLength (E.observed.member a).activity.ν χ T α)
            (calibratedTransform (E.observed.member a).activity.ν χ T x₀) ≤
          μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ∧
          μ.real {ω | ∃ t ≤ H, α ≤ activity E.observed a t ω i} ≤
            reflectedPassage H (calibratedLength (E.observed.member a).activity.ν χ T α)
              (calibratedTransform (E.observed.member a).activity.ν χ T x₀) := by
        simpa [calibratedDistanceAllowance, calibratedFailureAllowance,
          hm, max_eq_left hl.le] using hh
      have he : reflectedPassage H (calibratedLength (E.observed.member a).activity.ν χ T α)
          (calibratedTransform (E.observed.member a).activity.ν χ T x₀) =
          calibratedPassage (E.observed.member a).activity.ν χ T α x₀ H := by
        simp only [reflectedPassage, calibratedPassage,
          ite_eq_right (not_le_of_gt hlt),
          ite_eq_right (not_le_of_gt (show (0 : ℝ) < H from hHp))]
      rw [he] at hh'
      exact le_antisymm hh'.2 hh'.1

end
end MindFormal.A699Shared
