import MindFormal.Tools.CompanionExchange.PresenceGaussian
import MindFormal.Tools.CompanionExchange.GaussianMixture

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev PresenceCode := C(ℝ, ℝ) × C(ℝ, ℝ)

/-- Joint continuity is proved before random subsystem paths are inserted. -/
theorem learningFactor_joint_continuous (η τ : ℝ) :
    Continuous (fun z : C(ℝ, ℝ) × ℝ ↦ learningFactor η τ z.1 z.2) := by
  have hi : Continuous (fun z : C(ℝ, ℝ) × ℝ ↦ ∫ s in (0 : ℝ)..z.2, (z.1 s)^2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun p : C(ℝ, ℝ) ↦ fun s : ℝ ↦ (p s)^2) (by fun_prop)
  unfold learningFactor learningLog
  have he : Continuous (fun z : C(ℝ, ℝ) × ℝ ↦ (z.1 z.2)^2 - (z.1 0)^2) := by fun_prop
  exact Real.continuous_exp.comp ((he.const_mul (η/2)).sub (hi.const_mul (η/τ)))

theorem inverseFactorRate_joint_continuous (η τ : ℝ) :
    Continuous (fun z : PresenceCode × ℝ ↦ inverseFactorRate η τ z.1.1 z.1.2 z.2) := by
  have hc : Continuous (fun z : PresenceCode × ℝ ↦ learningFactor η τ z.1.1 z.2) :=
    (learningFactor_joint_continuous η τ).comp
      (f := fun z : PresenceCode × ℝ ↦ (z.1.1,z.2))
      (continuous_fst.fst.prodMk continuous_snd)
  unfold inverseFactorRate
  apply Continuous.div _ hc (fun z ↦ ne_of_gt (learningFactor_positive η τ z.1.1 z.2))
  fun_prop

def codedValue (η τ : ℝ) (H : ℝ≥0) (z : PresenceCode) (w : C(ℝ≥0, ℝ)) : ℝ :=
  pathValue η τ z.1 z.2 H w

theorem codedValue_continuous (η τ : ℝ) (H : ℝ≥0) :
    Continuous (fun z : PresenceCode × C(ℝ≥0, ℝ) ↦ codedValue η τ H z.1 z.2) := by
  have hA : Continuous (fun z : PresenceCode × C(ℝ≥0, ℝ) ↦
      learningFactor η τ z.1.1 H) :=
    (learningFactor_joint_continuous η τ).comp
      (f := fun z : PresenceCode × C(ℝ≥0, ℝ) ↦ (z.1.1,(H : ℝ)))
      (continuous_fst.fst.prodMk continuous_const)
  have hrate : Continuous (fun z : (PresenceCode × C(ℝ≥0, ℝ)) × ℝ ↦
      inverseFactorRate η τ z.1.1.1 z.1.1.2 z.2) :=
    (inverseFactorRate_joint_continuous η τ).comp
      (f := fun z : (PresenceCode × C(ℝ≥0, ℝ)) × ℝ ↦ (z.1.1,z.2))
      (continuous_fst.fst.prodMk continuous_snd)
  have hint : Continuous (fun z : PresenceCode × C(ℝ≥0, ℝ) ↦
      ∫ s in (0 : ℝ)..(H : ℝ), (z.2 s.toNNReal - z.2 0) *
        inverseFactorRate η τ z.1.1 z.1.2 s) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z : PresenceCode × C(ℝ≥0, ℝ) ↦ fun s ↦
        (z.2 s.toNNReal - z.2 0) * inverseFactorRate η τ z.1.1 z.1.2 s)
    exact (show Continuous (fun z : (PresenceCode × C(ℝ≥0, ℝ)) × ℝ ↦
      z.1.2 z.2.toNNReal - z.1.2 0) from by fun_prop).mul hrate
  change Continuous (fun z : PresenceCode × C(ℝ≥0, ℝ) ↦
    learningFactor η τ z.1.1 H *
      ((learningFactor η τ z.1.1 H)⁻¹ * (z.2 H - z.2 0) - _))
  exact hA.mul ((hA.inv₀ (fun z ↦ ne_of_gt (learningFactor_positive η τ z.1.1 H))).mul
    (by fun_prop) |>.sub hint)

theorem varianceClock_joint_continuous (η τ : ℝ) (H : ℝ≥0) :
    Continuous (fun p : C(ℝ, ℝ) ↦ varianceClock η τ p H) := by
  have hA : Continuous (fun p : C(ℝ, ℝ) ↦ learningFactor η τ p H) :=
    (learningFactor_joint_continuous η τ).comp
      (f := fun p : C(ℝ, ℝ) ↦ (p,(H : ℝ))) (continuous_id.prodMk continuous_const)
  have hi : Continuous (fun p : C(ℝ, ℝ) ↦ ∫ s in (0 : ℝ)..(H : ℝ),
      (learningFactor η τ p s)⁻¹^2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : C(ℝ, ℝ) ↦ fun s ↦ (learningFactor η τ p s)⁻¹^2)
    exact ((learningFactor_joint_continuous η τ).inv₀
      (fun z ↦ ne_of_gt (learningFactor_positive η τ z.1 z.2))).pow 2
  exact (hA.pow 2).mul hi

def varianceUpper (η τ : ℝ) (H : ℝ≥0) : ℝ :=
  (Real.exp (η/2))^2 * ((H : ℝ) * (Real.exp (-η/2 - η/τ*H))⁻¹^2)

theorem varianceClock_bound {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (H : ℝ≥0)
    (p : C(ℝ, ℝ)) (hb : ∀ s ∈ Icc 0 (H : ℝ), p s ∈ Icc (0 : ℝ) 1) :
    varianceClock η τ p H ≤ varianceUpper η τ H := by
  have hi0 : 0 ≤ ∫ s in (0 : ℝ)..(H : ℝ), (learningFactor η τ p s)⁻¹^2 :=
    intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ sq_nonneg _)
  have hi : (∫ s in (0 : ℝ)..(H : ℝ), (learningFactor η τ p s)⁻¹^2) ≤
      (H : ℝ) * (Real.exp (-η/2 - η/τ*H))⁻¹^2 := by
    have hc := (learningFactor_continuous η τ p.continuous).inv₀
      (fun s ↦ ne_of_gt (learningFactor_positive η τ p s))
    have h := intervalIntegral.integral_mono_on H.coe_nonneg
      ((hc.pow 2).intervalIntegrable 0 H)
      (intervalIntegrable_const (μ := volume) (c := (Real.exp (-η/2 - η/τ*H))⁻¹^2))
      (fun s hs ↦ pow_le_pow_left₀ (inv_pos.mpr (learningFactor_positive η τ p s)).le
        (inv_anti₀ (Real.exp_pos _) (learningFactor_bounds hη hτ p.continuous hb hs).1) 2)
    simpa using h
  have hA := (learningFactor_bounds hη hτ p.continuous hb
    (show (H : ℝ) ∈ Icc (0 : ℝ) H from ⟨H.coe_nonneg,le_rfl⟩)).2
  exact mul_le_mul (pow_le_pow_left₀ (learningFactor_positive η τ p H).le hA 2) hi hi0
    (sq_nonneg _)

end
end MindFormal.CompanionExchange
