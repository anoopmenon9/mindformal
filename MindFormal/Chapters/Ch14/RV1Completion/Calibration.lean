import MindFormal.Run.RV1Completion.Fields
import MindFormal.Tools.RV1Completion.Design
import MindFormal.Run.SupportRecords
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! RV1.10--11 at complete native states, with exact conditional-field
calibration and matched preparations. Learning is never held on an episode. -/
namespace MindFormal.RV1Completion
noncomputable section
open scoped NNReal BigOperators Matrix
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J K : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] [Fintype K]

/-- Everything in a column is evaluated at the same complete native
state: its input, native pulse, full value bank, residue, and every member
of the activity pool. `field` is a calibrated conditional I coefficient,
not an ordinary derivative of the observed path. Different experiments
have the same mind; `matched` requires the same instantaneous unknown row
in all columns, rather than a stack of different learned rows. -/
structure CalibratedDesign where
  mind : EquationInstance N n T Λ J
  experiment : K → StateExperiment Ω N n T Λ J
  sameMind : ∀ k, (experiment k).mind = mind
  sample : K → Ω
  time : K → ℝ≥0
  within : ∀ k, time k ≤ (experiment k).horizon
  receiver : Fin N
  row : Fin N → ℝ
  matched : ∀ k j,
    mindRelation (((experiment k).supportHistory (sample k)).path (time k)).val receiver j = row j
  relu : ∀ z, mind.transform.ψ z = max z 0
  interior : ∀ k i,
    0 < mindActivity (((experiment k).supportHistory (sample k)).path (time k)).val i
  active : ∀ k i, 0 < normalizedTarget mind.activity.σ mind.activity.g
    (assembledInputs mind.drift
      (((experiment k).supportHistory (sample k)).input (time k))
      (((experiment k).supportHistory (sample k)).pulse (time k))
      (((experiment k).supportHistory (sample k)).path (time k)).val) i
  field : K → Fin N → ℝ
  calibrated : ∀ k i, field k i = assembledDrift mind.drift
    (((experiment k).supportHistory (sample k)).input (time k))
    (((experiment k).supportHistory (sample k)).pulse (time k))
    (((experiment k).supportHistory (sample k)).path (time k)).val (.inr (.inl i))

namespace CalibratedDesign
variable (D : CalibratedDesign (Ω:=Ω) (N:=N) (n:=n) (T:=T) (Λ:=Λ) (J:=J) (K:=K))

def state (k : K) := (((D.experiment k).supportHistory (D.sample k)).path (D.time k)).val
def input (k : K) := ((D.experiment k).supportHistory (D.sample k)).input (D.time k)
def pulse (k : K) := ((D.experiment k).supportHistory (D.sample k)).pulse (D.time k)
def design : Matrix (Fin N) K ℝ := fun i k ↦ mindActivity (D.state k) i
def shares (k : K) := calibratedShare D.mind.activity.ν D.mind.activity.g
  (mindActivity (D.state k)) (D.field k)
def residual (k : K) := D.mind.activity.σ * D.shares k D.receiver /
  (1 - ∑ i, D.shares k i) -
    D.mind.drive (D.input k D.receiver) (D.pulse k D.receiver) (mindValue (D.state k) D.receiver) -
    D.mind.residue (mindTrace (D.state k) D.receiver)

omit [Fintype K] in
theorem inverse (k : K) :
    FieldInverse D.mind.activity (mindActivity (D.state k)) (D.field k)
      (assembledInputs D.mind.drift (D.input k) (D.pulse k) (D.state k)) ∧
    D.residual k = ∑ j, D.row j * D.design j k := by
  have hf : D.field k = fun i ↦ assembledDrift D.mind.drift (D.input k) (D.pulse k)
      (D.state k) (.inr (.inl i)) := funext (D.calibrated k)
  have h := native_field D.mind.drift (D.input k) (D.pulse k) (D.state k)
    D.relu (D.interior k) (D.active k)
  dsimp only at h
  refine ⟨?_,?_⟩
  · simpa only [hf,EquationInstance.drift] using h.1
  · simpa only [residual,shares,hf,design,state,D.matched,EquationInstance.drift] using h.2 D.receiver

omit [Fintype K] in
theorem design_equation : D.row ᵥ* D.design = D.residual := by
  funext k
  exact (D.inverse k).2.symm

set_option maxHeartbeats 800000 in
-- Native projections are reduced in the conjunction of the four exact matrix consequences.
/-- Exact data only. No estimated design or finite-data estimator is
asserted: RV1.12 would additionally require calibration/drive/residue
errors, an appropriate operator norm, and a design perturbation/rank margin. -/
theorem recovery (A : Set (Fin N → ℝ)) :
    (∀ k, FieldInverse D.mind.activity (mindActivity (D.state k)) (D.field k)
      (assembledInputs D.mind.drift (D.input k) (D.pulse k) (D.state k))) ∧
    D.row ᵥ* D.design = D.residual ∧
    {w | w ᵥ* D.design = D.residual} =
      {w | ∃ h : Fin N → ℝ, h ᵥ* D.design = 0 ∧ w = D.row+h} ∧
    A ∩ {w | w ᵥ* D.design = D.residual} =
      A ∩ {w | ∃ h : Fin N → ℝ, h ᵥ* D.design = 0 ∧ w = D.row+h} ∧
    (D.design.rank = N →
      D.row = D.residual ᵥ* (D.design.transpose * (D.design * D.design.transpose)⁻¹) ∧
      {w | w ᵥ* D.design = D.residual} =
        {D.residual ᵥ* (D.design.transpose * (D.design * D.design.transpose)⁻¹)}) := by
  refine ⟨fun k ↦ (D.inverse k).1,D.design_equation,
    design_fiber D.design D.residual D.row D.design_equation,
    constrained_fiber A D.design D.residual D.row D.design_equation,?_⟩
  intro hrank
  have hr : D.design.rank = Fintype.card (Fin N) := by simpa using hrank
  exact ⟨by simpa only [D.design_equation,rightInverse] using recover_row D.design D.row hr,
    by simpa only [rightInverse] using unique_row D.design D.residual D.row D.design_equation hr⟩

end CalibratedDesign
end
end MindFormal.RV1Completion
