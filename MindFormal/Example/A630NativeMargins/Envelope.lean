import MindFormal.Example.A630NativeMargins.SourceMoments
import MindFormal.Run.RestartedActivity
import MindFormal.Run.FrozenMargin
import MindFormal.Tools.ReflectedLinear.Bounds

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem scalar_driver_bound {γ ε S : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0) (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω)
    (sourceBound : ∀ j, ∀ t ≤ H, |G.brownian j t ω| ≤ S)
    (t : ℝ≥0) (ht : t ≤ H) :
    |(global hγ hε G hG negative ω).driver t (.inr (.inl 0))| ≤ ε*S := by
  rw [global_driver_scale hγ hε G hG negative ω good, driver_coordinates]
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, abs_mul, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (sourceBound 1 t ht) hε.le

/-- The actual reflected activity is dominated by the same Brownian
maximum for every positive loading at most one. Neither the relation
nor the value writer is bounded or removed in this argument. -/
theorem sample_activity_envelope {γ ε S : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0) (ω : Ω)
    (good : (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData.Good ω)
    (hS : 0 ≤ S) (sourceBound : ∀ j, ∀ t ≤ H, |G.brownian j t ω| ≤ S)
    (t : HorizonTime (H : ℝ)) :
    |mindActivity ((global hγ hε G hG negative ω).state t) 0| ≤ 3/4+4*(ε*S) := by
  let P := global hγ hε G hG negative ω
  let D := P.toFinite H
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl 0))
  let w := pathCoordinate D.driver (.inr (.inl 0))
  have hu := ReflectedLinear.upper_envelope H.coe_nonneg
    D.data.activity.ν_pos.le x w _ (D.scalarTarget D.coupledHistory 0)
    (physical_scalar_dynamics D D.coupledHistory 0)
    (fun s ↦ congrArg (fun z ↦ D.data.activity.ν *
      (D.scalarTarget D.coupledHistory 0 s - z))
        (Set.IccExtend_val H.coe_nonneg x s))
    (mul_nonneg hε.le hS) (by norm_num : (0 : ℝ) ≤ 3/4) t
    (fun s _ ↦ by
      have hh := (assembledTarget_bounds D.data (D.coupledInput s) (D.coupledMode s)
        ((D.response D.coupledHistory).IccExtend H.coe_nonneg s) 0).2.le
      change D.scalarTarget D.coupledHistory 0 s ≤ 1 - D.data.activity.g at hh
      rw [show D.data.activity.g = (1/4 : ℝ) from rfl] at hh
      linarith)
    (fun s _ ↦ by
      change |pathCoordinate (P.toFinite H).driver (.inr (.inl 0)) s -
        pathCoordinate (P.toFinite H).driver (.inr (.inl 0)) ⟨0,le_rfl,H.coe_nonneg⟩| ≤ _
      rw [P.window_driver, P.window_driver, Real.toNNReal_zero, P.driver_zero]
      simp only [Pi.zero_apply, sub_zero]
      exact scalar_driver_bound hγ hε G hG negative H ω good sourceBound
        (s : ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr s.property.2))
  have hx0 : x ⟨0,le_rfl,H.coe_nonneg⟩ = 1/4 := by
    change pathCoordinate ((P.toFinite H).response (P.toFinite H).coupledHistory)
      (.inr (.inl 0)) ⟨0,le_rfl,H.coe_nonneg⟩ = _
    rw [P.window_activity, global_start]
    norm_num [mindActivity, start]
  rw [hx0] at hu
  norm_num only [max_eq_right (by norm_num : (1 : ℝ)/4 ≤ 3/4)] at hu
  have hp := (P.realPath t).property.1 0
  change 0 ≤ mindActivity ((global hγ hε G hG negative ω).state t) 0 at hp
  rw [abs_of_nonneg hp]
  exact (P.window_activity H 0 t) ▸ hu

def uniformEnvelope (G : EquationGround Ω (Fin 3)) (H : ℝ≥0) (ω : Ω) : ℝ :=
  3/4+4*sourceMaximum G H ω

theorem uniform_envelope_memLp (G : EquationGround Ω (Fin 3)) (H : ℝ≥0) :
    MemLp (uniformEnvelope G H) 2 G.μ := by
  let := G.probability
  exact (memLp_const (3/4 : ℝ)).add ((source_maximum_memLp G H).1.const_mul 4)

theorem uniform_activity_moments {γ : ℝ} (hγ : 0 < γ)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      ∀ t : HorizonTime (H : ℝ),
      |mindActivity ((global hγ hε G hG negative ω).state t) 0| ≤ uniformEnvelope G H ω := by
  filter_upwards [physicalBrownian_good_ae
    (data hγ (by norm_num : (0 : ℝ) < 1) G hG negative).toPhysicalNoiseData,
    (source_maximum_memLp G H).2] with ω good hb ε hε hε1 t
  have hS : 0 ≤ sourceMaximum G H ω :=
    Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)
  have hu := sample_activity_envelope hγ hε G hG negative H ω good hS hb t
  exact hu.trans (by dsimp [uniformEnvelope]; nlinarith [mul_le_mul_of_nonneg_right hε1 hS])

theorem activity_measurable {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
    (negative : Bool) (t : ℝ) :
    Measurable (fun ω ↦ mindActivity ((global hγ hε G hG negative ω).state t) 0) :=
  frozen_coordinate_measurable (data hγ hε G hG negative).toPhysicalNoiseData
    (.inr (.inl 0)) t

end
end MindFormal.A630NativeMargins.Learning
