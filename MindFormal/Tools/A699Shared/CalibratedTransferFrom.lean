import MindFormal.Tools.A699Shared.CalibratedTransfer
import MindFormal.Tools.A699Shared.OriginalExcursionBudget
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- Zero target error costs zero extra failure; otherwise use the printed
exponential original-row excursion price. -/
def calibratedFailureAllowance (ν χ α δ H b : ℝ) : ℝ :=
  if δ = 0 then 0 else calibratedLoadingFailure ν χ α δ H b

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

set_option maxHeartbeats 1000000 in
-- The proof combines the actual chart row, its stopped source and one common failure event.
/-- The complete RC8 entering-state transfer, also covering exactly zero
target mismatch. Constructs the chart, original loading-error integral and
failure event from the primitive calibrated window. A nonzero nominal
start and arbitrary dependence on all other original sources are retained. -/
theorem calibrated_window_distance_from {H : ℝ≥0} (hH : 0 < H)
    {ν χ α T x₀ δ₀ δ b εenv : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx₀ : x₀ ∈ Icc 0 α)
    (D : CalibratedWindow hB H ν χ α)
    (G : Set Ω) (hEnv : μ.real Gᶜ ≤ εenv) (hδ₀ : 0 ≤ δ₀) (hδ : 0 ≤ δ)
    (hb : 0 ≤ b) (hbpos : 0 < δ → 0 < b)
    (hG : ∀ᵐ ω ∂μ, ω ∈ G → |D.X 0 ω - x₀| ≤ δ₀ ∧ ∀ t ≤ H, |D.U t ω - T| ≤ δ) :
    ∃ F : Set Ω, μ.real F ≤ min 1 (εenv + calibratedFailureAllowance ν χ α δ H b) ∧
      ∀ᵐ ω ∂μ, ω ∉ F → ∀ t ≤ D.τ ω,
        |calibratedTransform ν χ T (D.X t ω) -
          reflectedBrownianPath (calibratedTransform ν χ T x₀)
            (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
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
  have hσ : 0 < calibratedLoadingConstant ν χ α := by
    have hm : 0 < calibratedMarginRoot ν χ α :=
      Real.sqrt_pos.2 (calibrated_margin hν.le hα.le hχ).2
    unfold calibratedLoadingConstant
    positivity
  obtain ⟨Fγ, hFγ, herror⟩ := original_excursion_budget hB hH e G
    (mul_nonneg hσ.le hδ) hb (fun hp ↦ hbpos ((mul_pos_iff_of_pos_left hσ).mp hp)) hEnergy
  have hzero : calibratedLoadingConstant ν χ α * δ = 0 ↔ δ = 0 := by
    constructor
    · intro hh
      exact (mul_eq_zero.mp hh).resolve_left hσ.ne'
    · intro hh
      rw [hh, mul_zero]
  have hprice : μ.real Fγ ≤ calibratedFailureAllowance ν χ α δ H b := by
    simpa only [hzero, calibratedFailureAllowance, calibratedLoadingFailure] using hFγ
  let F := Gᶜ ∪ Fγ
  have hF : μ.real F ≤ min 1 (εenv + calibratedFailureAllowance ν χ α δ H b) := by
    apply le_min measureReal_le_one
    exact (measureReal_union_le Gᶜ Fγ).trans (add_le_add hEnv hprice)
  refine ⟨F, hF, ?_⟩
  have hsub := rowCont_sub hB H rY q
  have hunit := stoppedCoordinateRow_integral hB H D.j₀ D.stopping D.stop_le
  filter_upwards [hito, hsub, hunit, D.range, D.target_nonnegative, hG,
    D.K_continuous, D.K_monotone, D.K_floor, herror, zeroBrownian_original (hB.brownian D.j₀)]
      with ω hi hm hu hx hU hg hKc hKm hKf herr hW hω t ht
  have hgood : ω ∈ G := by
    by_contra hn
    exact hω (Or.inl hn)
  have herr' := herr hgood (fun h ↦ hω (Or.inr h))
  apply calibrated_distance_from H (D.τ ω) (D.stop_le ω)
    (fun s ↦ D.X s ω) (fun s ↦ D.K s ω)
    (fun s ↦ zeroBrownian (hB.brownian D.j₀) s ω)
    (fun s ↦ rowCont hB H e s ω) (fun s ↦ D.U s ω)
    (D.continuous ω) hKc (zeroBrownian_continuous (hB.brownian D.j₀) ω)
    hν hα.le hχ hT hx₀ hδ₀ hδ hb
    (fun s hs ↦ hx s (hs.trans (D.stop_le ω))) (hg hgood).1
    (fun s hs ↦ (hg hgood).2 s (hs.trans (D.stop_le ω)))
    (hKm.mono (Icc_subset_Icc_right (D.stop_le ω)))
    (fun a d had hd hp ↦ hKf a d had (hd.trans (D.stop_le ω)) hp) _
    (fun s hs ↦ herr' s (hs.trans (D.stop_le ω))) t ht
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
