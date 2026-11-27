import MindFormal.Tools.A730ValueChoice.HeldVariance
import MindTag

set_option linter.style.header false

/-! 13.15.8: the held scalar identity comparison's stationary variance. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open MeasureTheory ProbabilityTheory Set Real ItoFiltration
open scoped NNReal

/-- 13.15.8 (VH2.3). The held scalar identity comparison of Equation III: one
value coordinate with identity response, its presence held at `P > 0` (so no
presence change and forecast `P v`), constant delivery `K`, learning rate
`η > 0` and horizon `τ > 0`, so its surprise is `K − P v/τ` and its drift
`P η (K − P v/τ)`; its innovation is the ground's integral over finitely many
Brownian sources of a predictable row whose squared norm is the constant `G_v²`
(the row itself may move with the state and correlate with every other row).
For any horizon `H`, any such coordinate with continuous paths and an entering
value known at time zero with finite second moment: the drift is the restoring
drift `−(ηP²/τ)(v − Kτ/P)`; almost surely `v(H) − Kτ/P` is the decayed entering
gap plus the kernel-weighted innovation; the mean relaxes to `Kτ/P` at rate
`ηP²/τ`; and the variance is exactly
`e^{−2ηP²H/τ} Var v(0) + V(1 − e^{−2ηP²H/τ})`, `V = G_v² τ/(2ηP²)`. Hence `V`
is the stationary variance: an entering variance `V` stays `V` at every horizon,
no other entering variance is preserved at any positive horizon, and every
variance approaches `V` as `|Var v(H) − V| = e^{−2ηP²H/τ}|Var v(0) − V|`. -/
@[clause "13.15" 8]
theorem result_13_15_8_L730 {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration μ ℱ B) {P η τ K Gv : ℝ} (hP : 0 < P) (hη : 0 < η) (hτ : 0 < τ)
    (H : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hnorm : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 = Gv ^ 2)
    (v : ℝ≥0 → Ω → ℝ) (hv0 : StronglyMeasurable[ℱ 0] (v 0)) (hL2 : MemLp (v 0) 2 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ v t ω)
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ H → v t ω = v 0 ω +
      (∫ s in (0 : ℝ)..t, P * η * (K - P * v s.toNNReal ω / τ)) + itoVecCont B H f t ω) :
    (∀ x : ℝ, P * η * (K - P * x / τ) = -(η * P ^ 2 / τ) * (x - K * τ / P)) ∧
    (∀ᵐ ω ∂μ, v H ω - K * τ / P = exp (-(η * P ^ 2 / τ) * H) * (v 0 ω - K * τ / P) +
      itoVecCont B H (fun j ↦ mulWeightOn H (fun s (_ : Ω) ↦ expWeight (η * P ^ 2 / τ) H s)
        (expWeight_predictable (η * P ^ 2 / τ) H)
        (expWeight_bound (by positivity) H) (f j)) H ω) ∧
    MemLp (v H) 2 μ ∧
    ∫ ω, v H ω ∂μ = K * τ / P + exp (-(η * P ^ 2 / τ) * H) * (∫ ω, v 0 ω ∂μ - K * τ / P) ∧
    ∫ ω, (v H ω - ∫ ω', v H ω' ∂μ) ^ 2 ∂μ =
      exp (-2 * (η * P ^ 2 / τ) * H) * ∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ +
        Gv ^ 2 * τ / (2 * η * P ^ 2) * (1 - exp (-2 * (η * P ^ 2 / τ) * H)) ∧
    (∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ = Gv ^ 2 * τ / (2 * η * P ^ 2) →
      ∫ ω, (v H ω - ∫ ω', v H ω' ∂μ) ^ 2 ∂μ = Gv ^ 2 * τ / (2 * η * P ^ 2)) ∧
    (0 < (H : ℝ) → ∫ ω, (v H ω - ∫ ω', v H ω' ∂μ) ^ 2 ∂μ =
        ∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ →
      ∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ = Gv ^ 2 * τ / (2 * η * P ^ 2)) ∧
    |∫ ω, (v H ω - ∫ ω', v H ω' ∂μ) ^ 2 ∂μ - Gv ^ 2 * τ / (2 * η * P ^ 2)| =
      exp (-2 * (η * P ^ 2 / τ) * H) *
        |∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ - Gv ^ 2 * τ / (2 * η * P ^ 2)| := by
  have ha : 0 < η * P ^ 2 / τ := by positivity
  have hdrift : ∀ x : ℝ, P * η * (K - P * x / τ) = -(η * P ^ 2 / τ) * (x - K * τ / P) := by
    intro x; field_simp; ring
  have heq' : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ H → v t ω = v 0 ω +
      (∫ s in (0 : ℝ)..t, -(η * P ^ 2 / τ) * (v s.toNNReal ω - K * τ / P)) +
        itoVecCont B H f t ω := by
    filter_upwards [heq] with ω h t ht
    rw [h t ht]
    simp_rw [hdrift]
  obtain ⟨hrep, hmem, hmean, hvar⟩ := held_affine_moments hB ha H f hnorm v hv0 hL2 hcont heq'
  have hV : Gv ^ 2 / (2 * (η * P ^ 2 / τ)) = Gv ^ 2 * τ / (2 * η * P ^ 2) := by
    field_simp
  rw [hV] at hvar
  set V := Gv ^ 2 * τ / (2 * η * P ^ 2)
  set e := exp (-2 * (η * P ^ 2 / τ) * H)
  have he0 : 0 < e := exp_pos _
  refine ⟨hdrift, hrep, hmem, hmean, hvar, fun h0 ↦ ?_, fun hH hsame ↦ ?_, ?_⟩
  · rw [hvar, h0]; ring
  · have he1 : e < 1 := by
      simp only [e]
      have : 0 < η * P ^ 2 / τ * H := mul_pos ha hH
      exact Real.exp_lt_one_iff.mpr (by linarith)
    rw [hvar] at hsame
    have h : (1 - e) * (∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ - V) = 0 := by linarith
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · linarith
  · rw [hvar, show e * ∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ + V * (1 - e) - V =
      e * (∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ - V) by ring, abs_mul, abs_of_pos he0]

end
end MindFormal.A730ValueChoice
