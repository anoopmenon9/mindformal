import MindFormal.Example.ChoicePreparations.PoolAlgebra
import MindFormal.Run.FullReferenceEvent

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Pool
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
variable {N n : ℕ} {T Λ : Type*}

/-- The source's held comparison, with all nonactivity coordinates still
represented. Their omitted full writers are charged in the residual bill. -/
def heldState (s0 : PhysicalState N n T Λ) (ν : ℝ) (targets : Fin N → ℝ)
    (t : ℝ) : MindState (Fin N) n T Λ := fun c ↦ match c with
  | .inr (.inl i) => referenceActivity ν (targets i) 0 t
  | c => s0.val c

def heldVelocity (ν : ℝ) (targets : Fin N → ℝ) (t : ℝ) : MindState (Fin N) n T Λ :=
  fun c ↦ match c with
  | .inr (.inl i) => ν*(targets i-referenceActivity ν (targets i) 0 t)
  | _ => 0

theorem held_continuous (s0 : PhysicalState N n T Λ) (ν : ℝ) (targets : Fin N → ℝ) :
    Continuous (heldState s0 ν targets) := by
  apply continuous_pi
  intro c
  rcases c with c | (c | (c | c)) <;> dsimp [heldState,referenceActivity] <;> fun_prop

theorem velocity_continuous (ν : ℝ) (targets : Fin N → ℝ) :
    Continuous (heldVelocity (n := n) (T := T) (Λ := Λ) ν targets) := by
  apply continuous_pi
  intro c
  rcases c with c | (c | (c | c)) <;> dsimp [heldVelocity,referenceActivity] <;> fun_prop

theorem held_derivative (s0 : PhysicalState N n T Λ) (ν : ℝ) (targets : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (heldState s0 ν targets) (heldVelocity ν targets t) t := by
  apply hasDerivAt_pi.mpr
  intro c
  rcases c with c | (c | (c | c))
  · exact hasDerivAt_const _ _
  · exact referenceActivity_solves ν (targets c) 0 t
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

theorem held_initial (s0 : PhysicalState N n T Λ) (ν : ℝ) (targets : Fin N → ℝ)
    (hstart : ∀ i, mindActivity s0.val i=0) : heldState s0 ν targets 0=s0.val := by
  funext c
  rcases c with c | (c | (c | c)) <;> try rfl
  exact (referenceActivity_zero _ _ _).trans (hstart c).symm

theorem held_physical (s0 : PhysicalState N n T Λ) {ν : ℝ} (hν : 0≤ν)
    (targets : Fin N → ℝ) (hT : ∀ i, 0≤targets i) {t : ℝ} (ht : 0≤t) :
    PhysicalMindState (heldState s0 ν targets t) := by
  constructor
  · intro i
    change 0 ≤ referenceActivity ν (targets i) 0 t
    have he : Real.exp (-ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hp := mul_nonneg (hT i) (sub_nonneg.mpr he)
    dsimp [referenceActivity]
    nlinarith
  · exact s0.property.2

def heldPath (s0 : PhysicalState N n T Λ) (ν : ℝ) (targets : Fin N → ℝ) (H : ℝ≥0) :
    C(HorizonTime (H:ℝ),MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ heldState s0 ν targets t,(held_continuous s0 ν targets).comp continuous_subtype_val⟩

variable [Fintype T] [Fintype Λ]

/-- PI1.3 is a verified reflected integral path; its nonactivity zero
velocity is explicit, so the actual full-drift residual cannot be omitted. -/
theorem held_equation (s0 : PhysicalState N n T Λ) {ν : ℝ} (hν : 0≤ν)
    (targets : Fin N → ℝ) (hT : ∀ i, 0≤targets i) (H : ℝ≥0)
    (hstart : ∀ i, mindActivity s0.val i=0) :
    reflectedForcing H.coe_nonneg mindFloor (heldVelocity ν targets)
      ((velocity_continuous ν targets).intervalIntegrable 0 H) s0.val 0=
        heldPath s0 ν targets H := by
  have hfree : forcingInput H.coe_nonneg (heldVelocity ν targets)
      ((velocity_continuous ν targets).intervalIntegrable 0 H) s0.val 0=
        heldPath s0 ν targets H := by
    ext t c
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc (0:ℝ) t) ↦ held_derivative s0 ν targets s)
      ((velocity_continuous ν targets).intervalIntegrable 0 t)
    change (s0.val+(∫ s in (0:ℝ)..t,heldVelocity (n := n) (T := T) (Λ := Λ) ν targets s)+0) c=
      heldState s0 ν targets t c
    rw [hi,held_initial s0 ν targets hstart]
    simp
  rw [reflectedForcing,hfree]
  ext t c
  rcases c with c | (i | (c | c))
  · rfl
  · have hz : floorRegulator (pathCoordinate (heldPath s0 ν targets H) (.inr (.inl i))) t=0 := by
      apply le_antisymm
      · apply floorRegulator_le _ _ le_rfl
        intro s _
        exact neg_nonpos.mpr ((held_physical s0 hν targets hT s.property.1).1 i)
      · exact (floorReflection_nonnegative _ _).1
    change heldState s0 ν targets t (.inr (.inl i))+
      floorRegulator (pathCoordinate (heldPath s0 ν targets H) (.inr (.inl i))) t=_
    rw [hz,add_zero]
    rfl
  · rfl
  · rfl

end
end MindFormal.ChoicePreparations.Pool
