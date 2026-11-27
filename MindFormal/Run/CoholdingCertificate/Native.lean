import MindFormal.Run.CoholdingCertificate.Quiet
import MindFormal.Run.AccessibleOutcome.Price
import MindFormal.Tools.DeterministicBrownianShift.ScaledControl
set_option linter.style.header false

/-! Full-state, two-clock transfer of a raw scalar source tube. The
deterministic proposed reference is still explicit input to these adapters;
particular coholding paths must discharge it, including both writers. -/

namespace MindFormal.CoholdingCertificate
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open AccessibleOutcome

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

set_option maxHeartbeats 1000000 in
-- Both full physical flow records are unfolded only to identify their paths.
/-- CT1 C6--C7: derive the complete quiet native corridor from a proposed
physical reference. This retains I reflection, every II/III scalar, D4 and
both event clocks. The compact drift estimate removes its first exit. -/
theorem quiet_native_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {U B C b : ℝ} (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 < C) (hb : 0 ≤ b)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖D.world.input (emptyHistory (Fin N)) t‖ ≤ U)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hclose : 2 * b * Real.exp
      (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H) < C)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < C → ∀ c j, D.guard c z j < 0) :
    (∀ c k, ((D.flow.schedule D.coupledHistory c).search k).event = none) ∧
      ∀ t, ‖D.response D.coupledHistory t - y t‖ ≤
        2 * b * Real.exp
          (2 * (fullBoxLipschitz D.data D.regular U (B + C) : ℝ) * H) ∧
        ‖D.response D.coupledHistory t - y t‖ < C := by
  have hquiet := quiet_corridor D y hy hy₀ hU hB hC hb hinput hbound hdriver hclose
  have hq : ∀ t ∈ Icc 0 (H : ℝ), ∀ c j,
      D.flow.guard c ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t) j < 0 := by
    intro t ht c j
    let a : HorizonTime H := ⟨t, ht⟩
    rw [show (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t =
      D.flow.path (emptyClocks N) a from
        Set.IccExtend_val H.coe_nonneg (D.flow.path (emptyClocks N)) a]
    exact hguard a _ (hquiet a).2 c j
  have heq := path_eq_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq
  refine ⟨no_event_from_empty D.flow D.coupledHistory
    (physical_coupled_history_spec D) hq, ?_⟩
  intro t
  have ht : D.response D.coupledHistory t = D.response (emptyClocks N) t :=
    congrArg Subtype.val (congrArg (fun p ↦ p t) heq)
  rw [ht]
  exact hquiet t

variable {Ω : Type*} [MeasurableSpace Ω]

/-- CT1 C6: the original loaded rectangular event, with every original
I/II/III scalar retained and a raw deterministic control on each scalar. -/
def rawTube (C : ConstantSetting H Ω N n T Λ) (s : Noisy N n T → ℝ)
    (h : Noisy N n T → ℝ → ℝ) (b : ℝ) : Set Ω :=
  {ω | ∀ j, ∀ t ≤ H, |s j * C.ground.brownian j t ω - h j t| < b}

/-- CT1 C6: the event on the actual admitted native state, with both
native clocks quiet and the complete state in the proposed open corridor.
This is an event definition, not a prescribed history or a changed equation. -/
def nativeCorridor (C : ConstantSetting H Ω N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (δ : ℝ) : Set Ω :=
  {ω | (∀ c k, (((C.actual ω).native H c).search k).event = none) ∧
    ∀ t (ht : t ∈ Icc 0 (H : ℝ)), ‖(C.actual ω).state t - y ⟨t, ht⟩‖ < δ}

set_option maxHeartbeats 1000000 in
-- This wrapper identifies the actual admitted full physical flow and sources.
/-- CT1 C6--C7: identify the original diagonal sources, transfer a raw
scalar tube through the complete reflected comparison, and derive the actual
native calendar inclusion. The reference-innovation identity is the precise
deterministic construction obligation; it cannot be supplied by a future
native event or an assumed stochastic preparation certificate. -/
theorem rawTube_native (C : ConstantSetting H Ω N n T Λ)
    (s : Noisy N n T → ℝ)
    (hdiag : ∀ v j, C.loading v j = s j * v j)
    (h : Noisy N n T → ℝ → ℝ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, referenceInnovation C.deterministic y hy t =
      noisyInclusion (fun j ↦ h j t))
    {B δ b : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hb : 0 < b)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hclose : 2 * b * Real.exp
      (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
        C.inputBound (B + δ) : ℝ) * H) < δ)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < δ → ∀ c j, C.deterministic.guard c z j < 0) :
    rawTube C s h b ≤ᵐ[C.ground.μ] nativeCorridor C y δ := by
  filter_upwards [C.ae_fields] with ω hω hTube
  let D := (C.actual ω).toFinite H
  have hinput : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin N)) t =
        C.deterministic.world.input (emptyHistory (Fin N)) t := by
    intro t ht
    rw [hω.2 t ht]
    change C.input t = C.input (max t 0)
    rw [max_eq_left ht.1]
  have hreference := referenceInnovation_congr D C.deterministic y hy rfl rfl hinput
  have hdriver (t : HorizonTime H) :
      ‖D.driver t - referenceInnovation D y hy t‖ ≤ b := by
    rw [hreference, href]
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    change ‖(C.actual ω).driver ⟨t, ht₀⟩ -
      noisyInclusion (fun j ↦ h j t)‖ ≤ b
    rw [hω.1 ⟨t, ht₀⟩]
    have hload : fullLoading (Λ := Λ) C.loading
        (fun j ↦ C.ground.brownian j ⟨t, ht₀⟩ ω) =
        noisyInclusion (fun j ↦ s j * C.ground.brownian j ⟨t, ht₀⟩ ω) := by
      change noisyInclusion _ = noisyInclusion _
      congr 1
      funext j
      exact hdiag _ j
    rw [hload, ← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro j
    change |s j * C.ground.brownian j ⟨t, ht₀⟩ ω - h j t| ≤ b
    exact (hTube j ⟨t, ht₀⟩ (by exact_mod_cast t.property.2)).le
  obtain ⟨hnone, hcorridor⟩ := quiet_native_corridor D y hy hy₀ C.bound_nonneg hB hδ hb.le
    (by intro t ht; rw [hω.2 t ht]; exact C.bounded_input t ht)
    hbound hdriver hclose hguard
  refine ⟨?_, ?_⟩
  · intro c k
    rw [physicalGlobal_native_event]
    exact hnone c k
  · intro t ht
    rw [physicalGlobal_state_eq (C.actual ω) H t ht]
    change ‖(D.response D.coupledHistory).IccExtend H.coe_nonneg t - y ⟨t, ht⟩‖ < δ
    erw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
      D.response D.coupledHistory ⟨t, ht⟩ from
        Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) ⟨t, ht⟩]
    exact (hcorridor ⟨t, ht⟩).2

/-- CT1 C6: the exact anisotropic product and activity-only control energy
price the actual full native corridor on its own original ground. This
adapter deliberately exposes its deterministic reference and finite-energy
obligations. It supplies no particular acquired bank or source L_K formula. -/
theorem rawTube_native_price (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hdiag : ∀ v j, C.loading v j = s j * v j)
    (h : Noisy N n T → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset (Noisy N n T))
    (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, referenceInnovation C.deterministic y hy t =
      noisyInclusion (fun j ↦ h j t))
    {B δ b : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hb : 0 < b)
    (hbound : ∀ t, ‖y t‖ ≤ B)
    (hclose : 2 * b * Real.exp
      (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
        C.inputBound (B + δ) : ℝ) * H) < δ)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < δ → ∀ c j, C.deterministic.guard c z j < 0) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let Econtrol := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ),
      (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p₀ ^ 2 * Real.exp (-Econtrol) ∧
      p₀ ^ 2 * Real.exp (-Econtrol) ≤ C.ground.μ.real (nativeCorridor C y δ) := by
  let := C.ground.probability
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration C.ground) hH s hs h hac h₀ hc activity hzero hb
  refine ⟨hp.1, hp.2.trans ?_⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (rawTube_native C s hdiag h y hy hy₀ href hB hδ hb hbound hclose hguard))

end
end MindFormal.CoholdingCertificate
