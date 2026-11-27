import MindFormal.Run.A699Shared.ControlledCalendar
import MindFormal.Run.AccessibleOutcome.PrimitiveData
import MindFormal.Tools.DeterministicBrownianShift.ScaledControl
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- Actual complete native event used by the seed/preparation price.
Both timed histories are those computed from the deterministic reference;
the complete state bound includes I, both II writers, every III kind and D4.
This definition makes no assertion that the event occurs. -/
def nativeCalendarEvent (S : PhysicalBrownianData Ω N n T Λ (Noisy N n T))
    (H : ℝ≥0) (y : C(HorizonTime H, PhysicalState N n T Λ)) (E δ : ℝ) : Set Ω :=
  {ω | let D := (S.globalData ω).toFinite H
    D.coupledHistory = referenceCalendar D y ∧
      ∀ t, ‖D.response D.coupledHistory t - (y t).val‖ ≤ E ∧
        ‖D.response D.coupledHistory t - (y t).val‖ < δ}

/-- G06 / AB1.11, quantitative full native calendar price. Takes the
original constructed constant-noise physical mind, its original independent
Brownian ground, positive scalar amplitudes on EVERY I/II/III coordinate,
and the printed finite-energy controlled path, local complete-drift error
and strict event margins. Provides the exact anisotropic two-term product
squared times exp(-energy), strictly positive, below the probability of
the actual full-state/native-record event. Arbitrary changing winners and
actual history-dependent inputs remain; no clock is externally imposed.
The controlled subset only removes energy of zero controls, never their
noise factors. Taking it to be all coordinates gives AB1.11; taking the
activity subset with zero II/III controls gives CT1's learned-bank price.
Use admittedConstantData to instantiate this on an admitted equation mind. -/
theorem native_calendar_tube_price
    (S : PhysicalBrownianData Ω N n T Λ (Noisy N n T)) [IsProbabilityMeasure S.μ]
    (hB : BrownianFiltration S.μ S.filtration S.noise.brownian)
    (H : ℝ≥0) (hH : 0 < H) (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hdiag : ∀ w : Noisy N n T → ℝ, ∀ c,
      (∑ j, S.noise.matrix c j * w j) = noisyInclusion (fun j ↦ s j * w j) c)
    (h : Noisy N n T → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h0 : ∀ j, h j 0 = 0)
    (he : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (controlled : Finset (Noisy N n T))
    (hzero : ∀ j, j ∉ controlled → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, PhysicalState N n T Λ))
    (f : ℝ → MindState (Fin N) n T Λ) (hf : IntervalIntegrable f volume 0 (H : ℝ))
    (a : PhysicalState N n T Λ) (v : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hv : ∀ t : HorizonTime H, v t = noisyInclusion (fun j ↦ h j t))
    (hy : reflectedForcing H.coe_nonneg mindFloor f hf a.val v = physicalPathValue y)
    (hy0 : (y ⟨0, le_rfl, H.coe_nonneg⟩).val = a.val)
    {d0 b L Δ δ : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 (H : ℝ))
    (hbudget : ∀ t : HorizonTime H, (∫ u in (0 : ℝ)..(t : ℝ), m u) ≤ Δ)
    (hclear : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < δ)
    (hcertificate : ∀ᵐ ω ∂S.μ, let D := (S.globalData ω).toFinite H
      ‖D.start.val - a.val‖ ≤ d0 ∧ ReleaseClearance D y δ ∧
        ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
          ‖z.val - (y t).val‖ ≤ δ →
          ‖assembledDrift D.data (D.world.input ((referenceCalendar D y) false).val t)
            (historyPulse (D.pause true) ((referenceCalendar D y) true).val t) z.val - f t‖ ≤
              L * ‖z.val - (y t).val‖ + m t) :
    let p0 := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ controlled, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p0 ^ 2 * Real.exp (-energy) ∧
      p0 ^ 2 * Real.exp (-energy) ≤ S.μ.real
        (nativeCalendarEvent S H y (2 * (d0 + b + Δ) * Real.exp (2 * L * H)) δ) := by
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price hB hH s hs h
    hac h0 he controlled hzero hb
  refine ⟨hp.1, hp.2.trans ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hcertificate, physicalBrownian_global_identification S]
    with ω hω hi htube
  let D := (S.globalData ω).toFinite H
  have hdriver (t : HorizonTime H) : ‖D.driver t - v t‖ ≤ b := by
    rw [hv]
    change ‖(S.globalData ω).driver ⟨t, t.property.1⟩ -
      noisyInclusion (fun j ↦ h j t)‖ ≤ b
    rw [hi.1]
    have heq : S.driver.path ⟨t, t.property.1⟩ ω =
        noisyInclusion (fun j ↦ s j * S.noise.brownian j ⟨t, t.property.1⟩ ω) := by
      funext c
      exact hdiag _ c
    rw [heq, ← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro j
    exact (htube j ⟨t, t.property.1⟩ (by exact_mod_cast t.property.2)).le
  exact controlled_calendar_corridor D y f hf a v hy hy0 hd0 hb.le hL hΔ
    hω.1 hdriver m hm hbudget hω.2.2 hclear hω.2.1

end
end MindFormal.A699Shared
