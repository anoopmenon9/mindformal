import MindFormal.Tools.A699Shared.Quadrature
import MindFormal.Tools.LocalizedReflectedODE
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {I : Type*} [Fintype I] {H : ℝ}

/-- The bounded coefficient extension used for a certified Picard
calculation. Its equality to the original equation is proved by the
constructor, never inferred from numerical proximity to the solution. -/
structure QuadratureCertificate (hH : 0 ≤ H) (start : I → ℝ)
    (x : C(HorizonTime H, I → ℝ)) where
  drift : ℝ → (I → ℝ) → I → ℝ
  measurable : Measurable (Function.uncurry drift)
  lip : ℝ≥0
  lipschitz : ∀ t ∈ Icc 0 H, LipschitzWith lip (drift t)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bounded : ∀ t ∈ Icc 0 H, ∀ z, ‖drift t z‖ ≤ bound
  equation : ∀ t : HorizonTime H, x t = start +
    ∫ s in (0 : ℝ)..(t : ℝ), drift s (x.IccExtend hH s)

namespace QuadratureCertificate

variable {hH : 0 ≤ H} {start : I → ℝ} {x : C(HorizonTime H, I → ℝ)}
  (C : QuadratureCertificate hH start x)

theorem integrable (z : C(HorizonTime H, I → ℝ)) :
    IntervalIntegrable (fun t ↦ C.drift t (z.IccExtend hH t)) volume 0 H :=
  timeDrift_intervalIntegrable hH C.drift C.measurable C.lipschitz
    C.bound (fun t ht ↦ C.bounded t ht 0) z

def step := quadrature hH C.drift C.integrable start

def iterate (j : ℕ) : C(HorizonTime H, I → ℝ) :=
  C.step^[j] (ContinuousMap.const _ start)

theorem fixed : C.step x = x := by
  ext t i
  exact congrFun (C.equation t).symm i

theorem error (j : ℕ) : ‖x - C.iterate j‖ ≤
    C.bound * (C.lip : ℝ) ^ j * H ^ (j + 1) / (j + 1)! :=
  quadrature_uniform_error hH C.drift C.integrable C.lipschitz C.bounded start x C.fixed j

theorem converges : Tendsto C.iterate atTop (𝓝 x) :=
  quadrature_tendsto hH C.drift C.integrable C.lipschitz C.bounded start x C.fixed

end QuadratureCertificate

/-- Local regularity and the ordinary integral equation produce an
explicit bounded coordinate-clamp extension with certified uniform Picard
convergence. No global growth hypothesis is added. Native consumers first
construct their complete reference, then use this theorem to identify its
quadratures; they do not supply a presence path. -/
theorem local_quadrature_certificate (hH : 0 ≤ H)
    {b : ℝ → (I → ℝ) → I → ℝ} (hb : LocalDriftOn H b)
    (start : I → ℝ) (x : C(HorizonTime H, I → ℝ))
    (hx : ∀ t : HorizonTime H, x t = start +
      ∫ s in (0 : ℝ)..(t : ℝ), b s (x.IccExtend hH s)) :
    ∃ C : QuadratureCertificate hH start x,
      ∀ t ∈ Icc 0 H, C.drift t (x.IccExtend hH t) = b t (x.IccExtend hH t) := by
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨hm, L, M, hM, hL, hb0⟩ := localDrift_cutoff hb hR
  obtain ⟨K, hK⟩ := hb.lipschitz R hR
  let c := fun t z ↦ b t (vectorClamp R hR.le z)
  have hc : ∀ t ∈ Icc 0 H, ∀ z, ‖c t z‖ ≤ (K : ℝ) * R + M := by
    intro t ht z
    have hz := (vectorClamp_ball hR.le z).1
    have hz0 : (0 : I → ℝ) ∈ Metric.closedBall 0 R := by
      simpa only [Metric.mem_closedBall, dist_self] using hR.le
    have he0 : vectorClamp R hR.le (0 : I → ℝ) = 0 :=
      (vectorClamp_ball hR.le 0).2 (by simpa using hR.le)
    have hbound := hb0 t ht
    rw [he0] at hbound
    have hdiff := (hK t ht).dist_le_mul _ hz _ hz0
    rw [dist_eq_norm, dist_zero_right] at hdiff
    have hzn : ‖vectorClamp R hR.le z‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact (norm_le_norm_sub_add (c t z) (b t 0)).trans
      (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left hzn K.coe_nonneg)) hbound)
  have he (t : ℝ) (ht : t ∈ Icc 0 H) :
      c t (x.IccExtend hH t) = b t (x.IccExtend hH t) := by
    rw [show x.IccExtend hH t = x ⟨t, ht⟩ from Set.IccExtend_val hH x ⟨t, ht⟩]
    change b t (vectorClamp R hR.le (x ⟨t, ht⟩)) = _
    rw [(vectorClamp_ball hR.le (x ⟨t, ht⟩)).2
      ((x.norm_coe_le_norm _).trans (by dsimp [R]; linarith))]
  refine ⟨{
    drift := c
    measurable := hm
    lip := L
    lipschitz := hL
    bound := (K : ℝ) * R + M
    bound_nonneg := by positivity
    bounded := hc
    equation := ?_ }, he⟩
  intro t
  rw [hx t]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  exact (he s ⟨hs.1, hs.2.trans t.property.2⟩).symm

end
end MindFormal.A699Shared
