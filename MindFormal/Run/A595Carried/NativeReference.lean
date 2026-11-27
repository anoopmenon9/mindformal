import MindFormal.Run.A595Carried.Episodes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The zero-innovation comparison is constructed by the same native
physical solver, including both clocks and the causal returned input.
Giving a program never supplies its successful event record. This reference
does not replace any original positive Brownian loading in an experiment. -/
def InputProgram.nativeReference (P : InputProgram N)
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (X : PhysicalState N n T Λ) : PhysicalGlobalData N n T Λ where
  data := canonicalPresenceData I.drift
  regular := canonicalPresence_regular_of_primitives I.drift A.regular
    A.presence_derivative_lipschitz
  rate_nonneg := fun l ↦ (A.rate_positive l).le
  start := X
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := fun t h ↦ P.read (t,h)
  measurable := fun _h _ ↦ P.measurable.comp
    ((measurable_id.max measurable_const).prodMk
      (actionPast_measurable.comp ((measurable_id.max measurable_const).prodMk measurable_const)))
  nonnegative := fun _ _ _ _ ↦ P.nonnegative _
  bounded := fun _ _ _ _ ↦ ⟨P.bound,P.bound_nonneg,fun _ _ ↦ P.bounded _⟩
  pause := I.pause
  pause_pos := A.pause_positive
  reads := I.reads

theorem InputProgram.reference_initial (P : InputProgram N)
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (X : PhysicalState N n T Λ) :
    (P.nativeReference I A X).state 0=X.val := physicalGlobal_state_zero _

theorem InputProgram.reference_input (P : InputProgram N)
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (X : PhysicalState N n T Λ) {H : ℝ≥0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    let G := P.nativeReference I A X
    G.input t=P.read (t,actionPast t ((G.toFinite H).coupledHistory false).val) := by
  dsimp only
  rw [physicalGlobal_input_eq _ H t ht]
  change P.read (max t 0,actionPast (max t 0) _) = _
  rw [max_eq_left ht.1]

/-- The comparison still solves both complete writers and vector III.
There is no W/v push; the sole normal term is the ordinary activity floor. -/
theorem InputProgram.reference_equation (P : InputProgram N)
    (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (X : PhysicalState N n T Λ) (t : ℝ) (ht : 0 ≤ t)
    (c : CoordinateIndex (Fin N) n T Λ) :
    let G := P.nativeReference I A X
    G.state t c=X.val c+
      (∫ s in (0 : ℝ)..t,assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c)+
      (match c with | .inr (.inl i) => G.realPush t i | _ => 0) := by
  dsimp only
  have h := physicalGlobal_coordinate_equation (P.nativeReference I A X) t ht c
  rw [P.reference_initial] at h
  have hd : (P.nativeReference I A X).driver t.toNNReal c=0 := rfl
  rw [hd,add_zero] at h
  exact h

end
end MindFormal.A595Carried
