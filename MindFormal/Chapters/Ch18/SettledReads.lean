import MindFormal.Chapters.Ch18.SameObject
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal.FourReads
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] [DecidableEq A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}
  (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))
local notation "P" => W.program admission constant complete start

/-- UO1.5 for the declared instrument's joint native first acts,
including absence and off-menu labels. The reached law is the original
class's reached-stage selection; its existence under block minorization is
battery_equilibrium_exists. The numerator and denominator are constructed
native completed rows, not an assumed act law. -/
theorem settled_joint_ratio {C D : Type*} [DecidableEq C]
    [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (preparation : GroupPreparation G) (H : ℝ≥0) (participants : List A)
    (free : (P H).Record × ℝ≥0 → Bool) (feedback : (P H).Record × ℝ≥0 → A → D)
    (hf : Measurable free) (hd : Measurable feedback)
    (decode : (a : A) → Fin (N a) → Option C) (nullRecord : D)
    (r : W.ReachedStage admission constant complete start preparation H participants
      (completedMark W admission constant complete start H free feedback)
      (completedMark_measurable W admission constant complete start H free feedback hf hd)
      (nativeInstrument decode nullRecord)) (s : A → Option C) :
    (W.reachedStage admission constant complete start r).joint s =
      KernelPoisson.freeRatio r.law
        (W.completedMarkRow admission constant complete start H participants
          (completedMark W admission constant complete start H free feedback)
          (fun z ↦ z.1 && decide ((nativeInstrument decode nullRecord).act z = s)))
        (W.completedMarkRow admission constant complete start H participants
          (completedMark W admission constant complete start H free feedback) Prod.fst) := by
  let := r.reached.1
  exact W.completed_price_eq_ratio admission constant complete start H participants r.law
    (completedMark W admission constant complete start H free feedback)
    (completedMark_measurable W admission constant complete start H free feedback hf hd)
    Prod.fst (nativeInstrument decode nullRecord).act s

end
end MindFormal.FourReads
