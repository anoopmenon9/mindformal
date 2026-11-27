import MindFormal.Example.ReceptionExtension.Returns
import MindFormal.Example.ReceptionExtension.Moving
import MindFormal.Example.ReceptionExtension.TransportedScores
import MindFormal.Example.ReceptionExtension.Parameters
import MindFormal.Example.ReceptionExtension.Orbit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The admitted explicit family, its different hidden banks and reception,
and its maximal old record law for every source-compatible preparation,
input protocol, horizon and common observation. -/
theorem admitted_old_family {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (HorizonTime (H:ℝ) → Fin 2 → Unit → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    InstanceAdmission (family ell γ ε h hell) ∧
    (mindRelation (UnitTransport.state 2 start.val) 0 0=4 ∧
      mindRelation start.val 0 0=2 ∧
      mindValue (UnitTransport.state 2 start.val) 0 0 ()=1/2 ∧
      mindValue start.val 0 0 ()=1 ∧
      (family 2 20 ε h (by norm_num)).drive 3 0 0=46 ∧
      (mind 0 ε h).drive 3 0 0=3) ∧
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (F.supportHistory ω).input t,
       fun t ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (F.supportHistory ω).pulse t,
       fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (E0.supportHistory ω).input t,
       fun t ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (E0.supportHistory ω).pulse t,
       fun c k ↦ E0.supportRecord H c k ω)) := by
  dsimp only
  exact ⟨family_admitted hell hγ hε hh,distinct_hidden_and_reception ε h,
    old_maximal_law ell γ ε h hell hγ hε hh G hG W X hX H old instrument⟩

/-- An admitted member outside every finite composition of the displayed
transports lies in the same entire old-record fiber. -/
theorem nonexhaustive_old_family {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0<γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind 0 ε h) G) (X : EquationStart G 2 2 Unit Unit)
    (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ) (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (instrument : ((HorizonTime (H:ℝ) → Fin 2 → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (HorizonTime (H:ℝ) → Fin 2 → Unit → ℝ) ×
      (HorizonTime (H:ℝ) → Fin 2 → ℝ) × (Bool → ℕ → ActionSlot (Fin 2))) → Z) :
    let E := experiment γ ε h hγ.le hε hh G hG W X hX H
    let E0 := experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    InstanceAdmission (family ell γ ε h hell) ∧
    (¬Relation.ReflTransGen (fun I J : EquationInstance 2 2 Unit Unit Coord ↦
      (∃ a ha, J=UnitTransport.rescale I a ha) ∨
      (∃ a, J=ValueUnits.rescale I a) ∨
      (∃ hO hY hOL hYL, J=ReadRecalibration.recalibrate I hO hY hOL hYL))
      (mind 0 ε h) (family ell γ ε h hell)) ∧
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (F.supportHistory ω).input t,
       fun t ↦ mindActivity ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((F.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (F.supportHistory ω).pulse t,
       fun c k ↦ F.supportRecord H c k ω))=
    G.μ.map (fun ω ↦ instrument
      (fun t ↦ (E0.supportHistory ω).input t,
       fun t ↦ mindActivity ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ mindTrace ((E0.supportHistory ω).path ⟨t,t.property.1⟩).val,
       fun t ↦ (E0.supportHistory ω).pulse t,
       fun c k ↦ E0.supportRecord H c k ω)) := by
  dsimp only
  exact ⟨family_admitted hell hγ.le hε hh,reception_outside_orbit ell γ ε h hell hγ,
    old_maximal_law ell γ ε h hell hγ.le hε hh G hG W X hX H old instrument⟩

end
end MindFormal.ReceptionExtension
