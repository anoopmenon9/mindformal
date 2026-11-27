import MindFormal.Run.AccessibleOutcome.Control
import MindFormal.Run.ConstantAdapter
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

/-- 02.20 RP17: deterministic data used to evaluate the proposed full
drift. The original admitted coefficients and physical start are unchanged;
zero driver and empty-record input are constructed, not a solved reference. -/
def deterministicData (I : EquationInstance N n T Λ (Noisy N n T)) (A : InstanceAdmission I)
    (s₀ : PhysicalState N n T Λ) (u : ℝ → Fin N → ℝ) (hu : Measurable u)
    {U : ℝ} (hU : 0 ≤ U) (hub : ∀ t ∈ Icc 0 (H : ℝ), ‖u t‖ ≤ U)
    (hun : ∀ t ∈ Icc 0 (H : ℝ), 0 ≤ u t) : PhysicalCouplingData H N n T Λ where
  horizon_nonneg := H.coe_nonneg
  data := canonicalPresenceData I.drift
  regular := canonicalPresence_regular_of_primitives I.drift A.regular
    A.presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (A.rate_positive l).le
  start := s₀
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  world := {
    read := fun t _ ↦ u t
    measurable := fun _ _ ↦ hu.comp (measurable_id.max measurable_const)
    nonnegative := fun _ _ t ht ↦ hun t ht
    bounded := fun _ _ ↦ ⟨U, hU, hub⟩ }
  pause := I.pause
  pause_pos := A.pause_positive
  guard := I.reads.guards
  score := fun c ↦ I.reads.scores c

/-- 02.20 RP18: construct the actual admitted constant-noise global run
from the original completed ground, causal own-history world and fixed
physical initial information. All subsequent learning and feedback remain. -/
def admittedGlobal (I : EquationInstance N n T Λ (Noisy N n T)) (A : InstanceAdmission I)
    (Q : ConstantInstanceNoise I) (G : EquationGround Ω (Noisy N n T))
    (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (s₀ : PhysicalState N n T Λ) (ω : Ω) : PhysicalGlobalData N n T Λ :=
  (admittedConstantData I A Q G hG W ⟨fun _ ↦ s₀, measurable_const⟩).toPhysicalNoiseData.globalData
    ω

omit [Fintype T] [Fintype Λ] in
/-- 02.20 RP18: the joint filtration used for the completed deterministic
integral is exactly the admitted equation ground's original source basis. -/
theorem groundFiltration (G : EquationGround Ω (Noisy N n T)) :
    BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩

/-- 02.20 RP18: the same original-ground event identifies every actual
driver row with the original Brownian loading, for all times, and identifies
the world at every history. No innovation or native-solution identity is an
input to this wrapper. -/
theorem ae_admitted_fields (I : EquationInstance N n T Λ (Noisy N n T))
    (A : InstanceAdmission I) (Q : ConstantInstanceNoise I)
    (G : EquationGround Ω (Noisy N n T)) (hG : CompletedEquationGround G)
    (W : ConstructedWorld I G) (s₀ : PhysicalState N n T Λ)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hload : ∀ v : Noisy N n T → ℝ, ∀ c,
      (∑ j, Q.matrix c j * v j) = fullLoading (Λ := Λ) S v c) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, (admittedGlobal I A Q G hG W s₀ ω).driver t =
        fullLoading S (fun j ↦ G.brownian j t ω)) ∧
      (∀ t h, (admittedGlobal I A Q G hG W s₀ ω).read t h = W.world t h ω) := by
  filter_upwards [physicalBrownian_global_identification
    (admittedConstantData I A Q G hG W ⟨fun _ ↦ s₀, measurable_const⟩).toPhysicalNoiseData]
    with ω hω
  refine ⟨?_, hω.2.1⟩
  intro t
  dsimp only [admittedGlobal]
  rw [hω.1 t]
  funext c
  exact hload (fun j ↦ G.brownian j t ω) c

/-- 02.20 RP17: equal complete coefficients, start and pre-first-action
inputs make the constructed proposed innovations equal. Later world feedback
does not occur in this deterministic compact-prefix identity. -/
theorem referenceInnovation_congr (D E : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hy : ∀ t, PhysicalMindState (y t))
    (hd : D.data = E.data) (hs : D.start = E.start)
    (hu : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin N)) t = E.world.input (emptyHistory (Fin N)) t) :
    referenceInnovation D y hy = referenceInnovation E y hy := by
  ext t c
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), quietForcing D y s) =
      ∫ s in (0 : ℝ)..(t : ℝ), quietForcing E y s := by
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le t.property.1] at hs'
    simp only [quietForcing, hd, hu s ⟨hs'.1, hs'.2.trans t.property.2⟩]
  change (y t - D.start.val - (∫ s in (0 : ℝ)..(t : ℝ), quietForcing D y s)) c =
    (y t - E.start.val - (∫ s in (0 : ℝ)..(t : ℝ), quietForcing E y s)) c
  rw [hs, hi]

/-- 02.20 RP17: the inverse-loading L² primitive is the proposed
reference innovation for the full physical equation, derived from absolute
continuity, the actual start, complete drift, and D4. -/
theorem control_reference (D : PhysicalCouplingData H N n T Λ)
    (R : ℝ → MindState (Fin N) n T Λ)
    (hac : ∀ c, AbsolutelyContinuousOnInterval (fun s ↦ R s c) 0 (H : ℝ))
    (hy : ∀ t, PhysicalMindState (R (t : HorizonTime H)))
    (h₀ : R 0 = D.start.val)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (he : ∀ j, MemLp
      (fun t ↦ controlDerivative S R (quietForcing D (proposedPath R hac)) t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (htrace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun s ↦ R s (.inr (.inr (.inr (i, l))))) t =
        quietForcing D (proposedPath R hac) t (.inr (.inr (.inr (i, l)))))
    (t : HorizonTime H) :
    fullLoading S (fun j ↦ DeterministicBrownianShift.Joint.primitive H
      (controlLp S R (quietForcing D (proposedPath R hac)) he) j ⟨t, t.property.1⟩) =
        referenceInnovation D (proposedPath R hac) hy t := by
  have h := loaded_primitive S R (quietForcing D (proposedPath R hac)) hac
    (quietForcing_integrable D _ hy) he htrace ⟨t, t.property.1⟩
    (by exact_mod_cast t.property.2)
  rw [h₀] at h
  exact h

end
end MindFormal.AccessibleOutcome
