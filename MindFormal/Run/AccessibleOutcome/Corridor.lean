import MindFormal.Run.AccessibleOutcome.PrimitiveData
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP17: the source-accessible proposed path and strict geometric
clearances. Fields describe only a deterministic proposed state, its D4
equations, start and open guard neighborhoods. No actual solution, tube,
native record, probability or finite-energy conclusion is a field. -/
structure Corridor (D : PhysicalCouplingData H N n T Λ) (i : Fin N) where
  state : ℝ → MindState (Fin N) n T Λ
  ac : ∀ c, AbsolutelyContinuousOnInterval (fun s ↦ state s c) 0 (H : ℝ)
  physical : ∀ t : HorizonTime H, PhysicalMindState (state t)
  initial : state 0 = D.start.val
  d4 : ∀ j l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
    deriv (fun s ↦ state s (.inr (.inr (.inr (j, l))))) t =
      quietForcing D (proposedPath state ac) t (.inr (.inr (.inr (j, l))))
  clearance : ℝ
  clearance_pos : 0 < clearance
  initial_unqualified : ∀ j, D.guard false D.start j < 0
  focus_clearance : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
    ‖z.val - state t‖ < clearance → ∀ j, D.guard true z j < 0
  rival_clearance : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
    ‖z.val - state t‖ < clearance → ∀ j, j ≠ i → D.guard false z j < 0
  terminal_qualification : ∀ z : PhysicalState N n T Λ,
    ‖z.val - state H‖ < clearance → 0 < D.guard false z i

/-- 02.20 RP17: the full continuous proposed path is constructed from the
coordinate absolute continuity supplied by the source corridor. -/
def Corridor.path {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) : C(HorizonTime H, MindState (Fin N) n T Λ) :=
  proposedPath P.state P.ac

/-- 02.20 RP17: the explicit finite-energy condition applies to the
inverse-loading residual of the complete proposed full drift. -/
def Corridor.FiniteEnergy {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) : Prop :=
  ∀ j, MemLp (fun t ↦ controlDerivative S P.state (quietForcing D P.path) t j) 2
    (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))

/-- 02.20 RP17: the source's exact squared-derivative energy, with the
inverse of the full invertible loading and every noisy scalar coordinate. -/
def Corridor.energy {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) : ℝ :=
  ∫ t in Ioc (0 : ℝ) (H : ℝ),
    ∑ j, (controlDerivative S P.state (quietForcing D P.path) t j) ^ 2

/-- 02.20 RP17: construct the deterministic time-L² integrands from the
source finite-energy hold, without a supplied likelihood or path law. -/
def Corridor.control {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (he : P.FiniteEnergy S) :
    Noisy N n T → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
  controlLp S P.state (quietForcing D P.path) he

/-- 02.20 RP18: compute the reflected error using the actual induced
matrix norm and the coefficient constant derived on the compact proposed
state neighborhood. Compactness supplies its state bound automatically. -/
def Corridor.error {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (U r : ℝ) : ℝ :=
  2 * (‖S.toContinuousLinearMap‖ * r) * Real.exp
    (2 * (fullBoxLipschitz D.data D.regular U (‖P.path‖ + P.clearance) : ℝ) * H)

/-- 02.20 RP17: the completed likelihood energy equals the source's
explicit integral. In particular no estimate silently drops a noisy row. -/
theorem Corridor.control_energy {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (he : P.FiniteEnergy S) :
    (DeterministicBrownianShift.Joint.energy H (P.control S he) : ℝ) = P.energy S :=
  control_energy_eq S P.state (quietForcing D P.path) he

/-- 02.20 RP17: the constructed control produces exactly the proposed
full-state innovation; absolute continuity and D4 discharge this identity. -/
theorem Corridor.control_reference {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (he : P.FiniteEnergy S) (t : HorizonTime H) :
    fullLoading S (fun j ↦ DeterministicBrownianShift.Joint.primitive H
      (P.control S he) j ⟨t, t.property.1⟩) = referenceInnovation D P.path P.physical t :=
  AccessibleOutcome.control_reference D P.state P.ac P.physical P.initial S he P.d4 t

/-- 02.20 RP18: a positive strict geometric margin admits a positive
source radius preserving the derived reflected comparison estimate. -/
theorem Corridor.small_radius {D : PhysicalCouplingData H N n T Λ} {i : Fin N}
    (P : Corridor D i) (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (U : ℝ) :
    ∃ r : ℝ, 0 < r ∧ P.error S U r < P.clearance := by
  let a := 2 * ‖S.toContinuousLinearMap‖ * Real.exp
    (2 * (fullBoxLipschitz D.data D.regular U (‖P.path‖ + P.clearance) : ℝ) * H)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ha₁ : 0 < a + 1 := by positivity
  refine ⟨P.clearance / (a + 1), div_pos P.clearance_pos ha₁, ?_⟩
  have h : a * (P.clearance / (a + 1)) < P.clearance := by
    rw [← mul_div_assoc, div_lt_iff₀ ha₁]
    nlinarith [P.clearance_pos]
  convert h using 1
  dsimp only [Corridor.error, a]
  ring

end
end MindFormal.AccessibleOutcome
