import MindFormal.Run.SupportHistory
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Pathwise convolution against a continuous cumulative innovation. This
integration-by-parts form applies to both Brownian noise and the regulator. -/
def dampedIncrement (ν : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t-ν*(∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*A s)

/-- OC1.3 on the original admitted moving experiment, at any nonnegative
time including a realized native answer time. The whole target and both
minimal reflection regulators remain in the exact identity. -/
theorem actual_lead_identity {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    let G := E.supportHistory ω
    let ν := G.data.activity.ν
    G.x t i-G.x t j = Real.exp (-ν*t)*(G.x 0 i-G.x 0 j)+
      ν*(∫ s in (0:ℝ)..t,Real.exp (-ν*(t-s))*(G.target i s-G.target j s))+
      dampedIncrement ν (fun s ↦ G.driver s.toNNReal (.inr (.inl i))-
        G.driver s.toNNReal (.inr (.inl j))) t+
      dampedIncrement ν (fun s ↦ G.realPush s i-G.realPush s j) t := by
  let G := E.supportHistory ω
  let ν := G.data.activity.ν
  let w := fun s ↦ Real.exp (-ν*t-(-ν*s))
  have hw : Continuous w := by fun_prop
  have hT (k : Fin N) := (G.target_integrable k ht).continuousOn_mul hw.continuousOn
  have hξ (k : Fin N) : Continuous (fun s : ℝ ↦ G.driver s.toNNReal (.inr (.inl k))) :=
    (continuous_apply _).comp (G.driver.continuous.comp (by fun_prop))
  have hK (k : Fin N) : Continuous (fun s : ℝ ↦ G.realPush s k) :=
    (continuous_apply _).comp G.realPush.continuous
  have hξi (k : Fin N) : IntervalIntegrable (fun s ↦ w s*G.driver s.toNNReal (.inr (.inl k))) volume 0 t := (hw.mul (hξ k)).intervalIntegrable (μ := volume) 0 t
  have hKi (k : Fin N) : IntervalIntegrable (fun s ↦ w s*G.realPush s k) volume 0 t := (hw.mul (hK k)).intervalIntegrable (μ := volume) 0 t
  have ident (k : Fin N) := E.support_integrating_factor ω k t ht
  have expanded (k : Fin N) : G.x t k=Real.exp (-ν*t)*G.x 0 k+
      ν*(∫ s in (0:ℝ)..t,w s*G.target k s)-
      ν*(∫ s in (0:ℝ)..t,w s*G.driver s.toNNReal (.inr (.inl k)))-
      ν*(∫ s in (0:ℝ)..t,w s*G.realPush s k)+
      G.driver t.toNNReal (.inr (.inl k))+G.realPush t k := by
    rw [ident k,expConv_eq]
    simp only [StateExperiment.supportInnovation,mul_sub,mul_add]
    rw [intervalIntegral.integral_sub (hT k) ((hξi k).add (hKi k)),
      intervalIntegral.integral_add (hξi k) (hKi k)]
    ring
  change G.x t i-G.x t j=_
  rw [expanded i,expanded j]
  unfold dampedIncrement
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hT i) (hT j),
    intervalIntegral.integral_sub (hξi i) (hξi j),intervalIntegral.integral_sub (hKi i) (hKi j)]
  ring

end
end MindFormal.LeadConfidence
