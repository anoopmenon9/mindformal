import MindFormal.Tools.A699Shared.CalibratedTransferFrom
import MindFormal.Tools.A699Shared.ReflectedProbabilityFrom
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

theorem calibrated_window_hit_inclusions_from {H : ℝ≥0} {ν χ α T ε : ℝ}
    (hν : 0 < ν) (hα : 0 ≤ α) (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    {z : ℝ} (hz : 0 ≤ z)
    (D : CalibratedWindow hB H ν χ α) (W : ℝ≥0 → Ω → ℝ)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω)
    (ω : Ω) (hx : ∀ t ≤ H, D.X t ω ∈ Icc 0 α)
    (hd : ∀ t ≤ D.τ ω,
      |calibratedTransform ν χ T (D.X t ω) -
        reflectedBrownianPath z (fun s ↦ W s ω) (hWc ω) t| ≤ ε) :
    (ω ∈ reflectedHitFrom W hWc z H (calibratedLength ν χ T α + ε) →
      ∃ t ≤ H, α ≤ D.X t ω) ∧
    ((∃ t ≤ H, α ≤ D.X t ω) →
      ω ∈ reflectedHitFrom W hWc z H (max (calibratedLength ν χ T α - ε) 0)) := by
  constructor
  · rintro ⟨t, ht, hr⟩
    by_contra hn
    have hτ : D.τ ω = H := (D.stop_eq ω).trans (cappedLevelHit_eq_of_no_hit (D.continuous ω) hn)
    have hd' := hd t (by rw [hτ]; exact ht)
    have hxt : D.X t ω < α := lt_of_not_ge fun hh ↦ hn ⟨t, ht, hh⟩
    have hlt := calibrated_transform_strictMono hν hα hχ hT (hx t ht) ⟨hα, le_rfl⟩ hxt
    change calibratedTransform ν χ T (D.X t ω) < calibratedLength ν χ T α at hlt
    linarith [(abs_le.1 hd').1]
  · intro hh
    have hc : D.X (D.τ ω) ω = α := by
      rw [D.stop_eq]
      exact cappedLevelHit_contact (D.continuous ω) (hx 0 bot_le).2 hh
    refine ⟨D.τ ω, D.stop_le ω, max_le ?_ ?_⟩
    · have hh := hd (D.τ ω) le_rfl
      rw [hc] at hh
      change |calibratedLength ν χ T α - _| ≤ ε at hh
      linarith [(abs_le.1 hh).2]
    · exact reflectedBrownianPath_nonneg hz _ (hWc ω) _

set_option maxHeartbeats 600000 in
-- The same physical event is transported through both closed-hit inclusions and the original-source law.
/-- RC8.15's evaluated, clipped awareness bracket for an actual calibrated
window. The original physical threshold is α on both sides; only the
reference Brownian length is shifted. Takes the primitive window and the
verified complete-target/entering enclosure with its failure budget.
Constructs the Itô distance and loading-error price internally, then proves
both event implications and evaluates both endpoint probabilities by the
cosine series, including the nonpositive lower length. No desired passage
probability, transformed SDE or successful-noise event is a premise. -/
theorem calibrated_window_bracket_from {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T x₀ δ₀ δ b εenv : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ Icc 0 α)
    (D : CalibratedWindow hB H ν χ α)
    (G : Set Ω) (hEnv : μ.real Gᶜ ≤ εenv) (hδ₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hbpos : 0 < δ → 0 < b)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → |D.X 0 ω - x₀| ≤ δ₀ ∧ ∀ t ≤ H, |D.U t ω - T| ≤ δ) :
    let εY := calibratedDistanceAllowance ν χ α δ₀ δ H b
    let εtot := min 1 (εenv + calibratedFailureAllowance ν χ α δ H b)
    max 0 (reflectedPassage H (calibratedLength ν χ T α + εY)
      (calibratedTransform ν χ T x₀) - εtot) ≤
      μ.real {ω | ∃ t ≤ H, α ≤ D.X t ω} ∧
    μ.real {ω | ∃ t ≤ H, α ≤ D.X t ω} ≤
      min 1 (reflectedPassage H (max (calibratedLength ν χ T α - εY) 0)
        (calibratedTransform ν χ T x₀) + εtot) := by
  dsimp only
  let z := calibratedTransform ν χ T x₀
  have hz : 0 ≤ z := (calibrated_entering_range hν hα.le hχ hT hx₀).1
  let W := zeroBrownian (hB.brownian D.j₀)
  have hWc := zeroBrownian_continuous (hB.brownian D.j₀)
  obtain ⟨F, hF, hd⟩ := calibrated_window_distance_from
    hH hν hα hχ hT hx₀ D G hEnv hδ₀ hδ hb hbpos hG
  let εY := calibratedDistanceAllowance ν χ α δ₀ δ H b
  let L := reflectedHitFrom W hWc z H (calibratedLength ν χ T α + εY)
  let U := reflectedHitFrom W hWc z H (max (calibratedLength ν χ T α - εY) 0)
  let A := {ω | ∃ t ≤ H, α ≤ D.X t ω}
  have hi : ∀ᵐ ω ∂μ, ω ∉ F → (ω ∈ L → ω ∈ A) ∧ (ω ∈ A → ω ∈ U) := by
    filter_upwards [hd, D.range] with ω hd hx hf
    exact calibrated_window_hit_inclusions_from hν hα.le hχ hT hz D W hWc ω hx (hd hf)
  have hlo : ∀ᵐ ω ∂μ, ω ∈ L → ω ∈ A ∨ ω ∈ F := by
    filter_upwards [hi] with ω hi hl
    by_cases hf : ω ∈ F
    · exact Or.inr hf
    · exact Or.inl ((hi hf).1 hl)
  have hup : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ U ∨ ω ∈ F := by
    filter_upwards [hi] with ω hi ha
    by_cases hf : ω ∈ F
    · exact Or.inr hf
    · exact Or.inl ((hi hf).2 ha)
  have hp := event_probability_bracket μ L A U F hF hlo hup
  have hs := BrownianFiltration.singleton_natural
    (zeroBrownian_law (hB.brownian D.j₀)) (zeroBrownian_measurable (hB.brownian D.j₀))
  have hL : μ.real L = reflectedPassage H (calibratedLength ν χ T α + εY) z :=
    reflected_passage_probability hs hWc hz H _
  have hU : μ.real U = reflectedPassage H (max (calibratedLength ν χ T α - εY) 0) z :=
    reflected_passage_probability hs hWc hz H _
  rwa [hL, hU] at hp

end
end MindFormal.A699Shared
