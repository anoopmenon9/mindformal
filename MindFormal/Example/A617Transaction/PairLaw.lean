import MindFormal.Example.A617Transaction.PairNoise
import MindFormal.Tools.A617Transaction.Gaussian
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A617Market
open scoped NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

def pairCrossing {ε : ℝ} (hε : 0 < ε) (Δ : ℝ) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) (H : ℝ≥0) : Set Ω :=
  {ω | ∃ t : HorizonTime (H:ℝ), pairContrast hε Δ G hG H t ω ≤ 0}

/-- Reflection is applied to the actual constructed native pair after
its original-driver and entire-writer cancellation have been proved. -/
theorem pair_crossing_law {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G)
    {H : ℝ≥0} (hH : H ≠ 0) :
    G.μ.real (pairCrossing hε Δ G hG H)=
      2*(1-normalCDF (Δ/(2*ε*Real.sqrt H))) := by
  let := G.probability
  have he : pairCrossing hε Δ G hG H =ᵐ[G.μ]
      {ω | ∃ t ≤ H, Δ/(2*ε) ≤ -G.brownian 4 t ω} := by
    filter_upwards [pair_contrast hε Δ G hG H] with ω hh
    apply propext
    constructor
    · rintro ⟨t,ht⟩
      rw [hh] at ht
      refine ⟨⟨t,t.property.1⟩,t.property.2,?_⟩
      rw [div_le_iff₀ (by positivity : 0 < 2*ε)]
      linarith
    · rintro ⟨t,ht,hh'⟩
      refine ⟨⟨t,t.coe_nonneg,ht⟩,?_⟩
      rw [hh]
      rw [show (⟨(t:ℝ),_⟩ : ℝ≥0)=t by ext; rfl]
      rw [div_le_iff₀ (by positivity : 0 < 2*ε)] at hh'
      linarith
  rw [measureReal_congr he]
  have hp := BrownianFiltration.reflection_principle (G.isBrownian 4).neg
    (show 0 ≤ Δ/(2*ε) by positivity) hH
  simp only [Pi.neg_apply] at hp
  rw [hp]
  have ht := gaussian_atLeast (HasLaw.id (μ := gaussianReal 0 H)) measurable_id hH (Δ/(2*ε))
  change (gaussianReal 0 H).real (Ici (Δ/(2*ε)))=_ at ht
  rw [ht,zero_sub,neg_div,normalCDF_neg]
  congr 3
  ring

theorem pair_crossing_positive {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G)
    {H : ℝ≥0} (hH : H ≠ 0) : 0 < G.μ.real (pairCrossing hε Δ G hG H) := by
  rw [pair_crossing_law hε hΔ G hG hH]
  have hp := normalCDF_pos (-(Δ/(2*ε*Real.sqrt H)))
  rw [normalCDF_neg] at hp
  positivity

/-- The exact finite crossing probabilities tend to one. This concerns
loss of the value sign and does not assert an uncalibrated sale reversal. -/
theorem pair_crossing_limit {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (G : EquationGround Ω (Fin 5)) (hG : CompletedEquationGround G) :
    Tendsto (fun H : ℝ≥0 ↦ G.μ.real (pairCrossing hε Δ G hG H)) atTop (𝓝 1) := by
  have hs : Tendsto (fun H : ℝ≥0 ↦ Real.sqrt (H:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hz : Tendsto (fun H : ℝ≥0 ↦ Δ/(2*ε*Real.sqrt H)) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero.comp hs).const_mul (Δ/(2*ε))
    simpa only [Function.comp_def,← div_eq_mul_inv,div_div,mul_zero] using hi
  have hc : Continuous normalCDF :=
    (show Differentiable ℝ normalCDF from
      fun x ↦ (MarketResponseCalculus.standardCDF_derivative x).differentiableAt).continuous
  have hlim := ((hc.continuousAt.tendsto.comp hz).const_sub 1).const_mul 2
  rw [normalCDF_zero] at hlim
  norm_num only [show (2:ℝ)*(1-1/2)=1 by norm_num] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with H hH
  exact (pair_crossing_law hε hΔ G hG hH.ne').symm

end
end MindFormal.A617Transaction.Symmetric
