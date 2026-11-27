import MindFormal.Tools.A699Shared.CalibratedWindow
import MindFormal.Tools.A699Shared.CalibratedDistance
import MindFormal.Tools.A699Shared.HitDistance
import MindFormal.Tools.A699Shared.ZeroBrownian
import MindFormal.Tools.A699Shared.CalibratedProbabilityOrder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

def calibratedDistanceAllowance (ν χ α δ₀ δ H b : ℝ) : ℝ :=
  2 * (δ₀ / calibratedMarginRoot ν χ α + calibratedDriftConstant ν χ α * δ * H + b)

def calibratedLoadingFailure (ν χ α δ H b : ℝ) : ℝ :=
  min 1 (2 * Real.exp (-b ^ 2 / (2 * ((calibratedLoadingConstant ν χ α * δ) ^ 2 * H))))

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

set_option maxHeartbeats 1000000 in
-- The proof combines the actual chart row, its stopped source and one common failure event.
/-- RC7.9 for an actual calibrated window on the original finite Brownian
ground. Takes only the primitive physical window and the complete-target
enclosure with its entering-state and failure budgets. Constructs the
transformed Itô row, its loading-difference martingale, and a single failure
event with the printed summed price. Provides the simultaneous pre-hit
distance to the same-source reflected Brownian reference. There is no
supplied transformed SDE or proximity premise and no conditioning on the
enclosure. Sol supplies the complete native enclosure, including all pool
rows, both writers, carried traces and the entering preparation discrepancy. -/
theorem calibrated_window_distance {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T δ₀ δ b εenv : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T)
    (D : CalibratedWindow hB H ν χ α)
    (G : Set Ω) (hEnv : μ.real Gᶜ ≤ εenv) (hδ₀ : 0 ≤ δ₀) (hδ : 0 < δ) (hb : 0 < b)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → D.X 0 ω ≤ δ₀ ∧ ∀ t ≤ H, |D.U t ω - T| ≤ δ) :
    ∃ F : Set Ω, μ.real F ≤ min 1 (εenv + calibratedLoadingFailure ν χ α δ H b) ∧
      ∀ᵐ ω ∂μ, ω ∉ F → ∀ t ≤ D.τ ω,
        |calibratedTransform ν χ T (D.X t ω) -
          reflectedBrownianPath 0 (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
            (zeroBrownian_continuous (hB.brownian D.j₀) ω) t| ≤
            calibratedDistanceAllowance ν χ α δ₀ δ H b := by
  obtain ⟨rY, hcoeff, hito⟩ := calibrated_chart_ito hB H D.r D.j₀ D.τ D.c D.A D.X D.U D.K
    hν hα.le hχ hT D.equation D.c_measurable D.A_measurable D.predictable D.continuous
    D.drift_integrable D.finite_part (D.K_continuous.mono fun _ h ↦ h.continuousOn)
    D.K_monotone D.K_floor D.range D.target_nonnegative D.coefficients
  let q := stoppedCoordinateRow (μ := μ) H D.j₀ D.stopping
  let e := rY - q
  have hData : ∀ᵐ ω ∂μ, ω ∈ G → ∀ t ≤ H,
      D.X t ω ∈ Icc 0 α ∧ 0 ≤ D.U t ω ∧ |D.U t ω - T| ≤ δ := by
    filter_upwards [D.range, D.target_nonnegative, hG] with ω hx hu hg hω t ht
    exact ⟨hx t ht, hu t ht, (hg hω).2 t ht⟩
  have hEnergy := calibrated_loading_difference_energy rY D.j₀ D.stopping D.U D.X G
    hν.le hα.le hχ hT hcoeff hData
  have hσ : 0 < calibratedLoadingConstant ν χ α * δ := by
    have hm : 0 < calibratedMarginRoot ν χ α :=
      Real.sqrt_pos.2 (calibrated_margin hν.le hα.le hχ).2
    unfold calibratedLoadingConstant
    positivity
  let Fγ := {ω | ω ∈ G ∧ ∃ t ≤ H, b ≤ |rowCont hB H e t ω|}
  have hFγ : μ.real Fγ ≤ calibratedLoadingFailure ν χ α δ H b :=
    original_excursion_on_event hB hH e G hσ hb hEnergy
  let F := Gᶜ ∪ Fγ
  have hF : μ.real F ≤ min 1 (εenv + calibratedLoadingFailure ν χ α δ H b) := by
    apply le_min measureReal_le_one
    exact (measureReal_union_le Gᶜ Fγ).trans (add_le_add hEnv hFγ)
  refine ⟨F, hF, ?_⟩
  have hsub := rowCont_sub hB H rY q
  have hunit := stoppedCoordinateRow_integral hB H D.j₀ D.stopping D.stop_le
  filter_upwards [hito, hsub, hunit, D.range, D.target_nonnegative, hG,
    D.K_continuous, D.K_monotone, D.K_floor, zeroBrownian_original (hB.brownian D.j₀)]
      with ω hi hm hu hx hU hg hKc hKm hKf hW hω t ht
  have hgood : ω ∈ G := by
    by_contra hn
    exact hω (Or.inl hn)
  have herr (s : ℝ≥0) (hs : s ≤ H) : |rowCont hB H e s ω| ≤ b := by
    apply le_of_lt
    by_contra! hn
    exact hω (Or.inr ⟨hgood, s, hs, hn⟩)
  apply calibrated_distance H (D.τ ω) (D.stop_le ω)
    (fun s ↦ D.X s ω) (fun s ↦ D.K s ω)
    (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
    (fun s ↦ rowCont hB H e s ω) (fun s ↦ D.U s ω)
    (D.continuous ω) hKc (zeroBrownian_continuous (hB.brownian D.j₀) ω)
    hν hα.le hχ hT hδ₀ hδ.le hb.le
    (fun s hs ↦ hx s (hs.trans (D.stop_le ω))) (hg hgood).1
    (fun s hs ↦ (hg hgood).2 s (hs.trans (D.stop_le ω)))
    (hKm.mono (Icc_subset_Icc_right (D.stop_le ω)))
    (fun a d had hd hp ↦ hKf a d had (hd.trans (D.stop_le ω)) hp) _
    (fun s hs ↦ herr s (hs.trans (D.stop_le ω))) t ht
  intro s hs
  have hh := hi s (hs.trans (D.stop_le ω))
  have hms := hm s
  have hus := hu s
  rw [min_eq_left hs] at hus
  change rowCont hB H q s ω = _ at hus
  change rowCont hB H rY s ω - rowCont hB H q s ω = rowCont hB H e s ω at hms
  rw [hW s, hW 0]
  linarith

end
end MindFormal.A699Shared
