import MindFormal.Chapters.Ch17.A640Standards.NativeTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {QD QP QU UU : Type*} [Fintype QP]
  {C : A → Type*} [∀ i, Fintype (C i)]

/-- Declared complete experiments and external meanings, with no success
test as a field. Each experiment carries every native writer, original
source, focus pulse, act clock and returned physical input. -/
structure DeclaredBattery where
  deduction : QD → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  dPlayer : QD → A
  dTime : QD → ℝ≥0
  dPort : ∀ q, Fin (N (dPlayer q))
  bar : ℝ
  semantic : QD → Prop
  probability : QP → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  pPlayer : QP → A
  pTime : QP → ℝ≥0
  pPort : ∀ q, Fin (N (pPlayer q))
  union : UU → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  unionPlayer : UU → A
  unionTime : UU → ℝ≥0
  unionPort : ∀ q, Fin (N (unionPlayer q))
  members : UU → Finset QP
  chi : ℝ
  chi_pos : 0 < chi
  world : QP → ℝ
  utility : QU → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  uPlayer : QU → A
  uHorizon : QU → ℝ≥0
  uIndex : QU → ℕ
  menu : ∀ q, Finset (Fin (N (uPlayer q)))
  expectedUtility : ∀ q, Fin (N (uPlayer q)) → ℝ
  selected : ∀ q, Fin (N (uPlayer q))
  selectedConvention : Bool
  selectedMeaning : ∀ q, selected q ∈ menu q ∧
    (∀ j ∈ menu q, expectedUtility q j ≤ expectedUtility q (selected q)) ∧
    ∀ j ∈ menu q, expectedUtility q j=expectedUtility q (selected q) → selected q ≤ j
  uEntry : QU → ℝ
  uDeadline : QU → ℝ
  game : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  protocol : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X)
  entering : ProbabilityMeasure X
  decode : (i : A) → Fin (N i) → Option (C i)
  fallback : (i : A) → C i
  freePositive : 0 < (protocol.marks game (entering : Measure X)).accepted Prod.fst
  payoff : A → ((i : A) → C i) → ℝ

namespace DeclaredBattery
variable (b : DeclaredBattery (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)
  (X := X) (QD := QD) (QP := QP) (QU := QU) (UU := UU) (C := C))

def D : Prop := NativeDeduction b.deduction b.dPlayer b.dTime b.dPort b.bar b.semantic
def P : Prop := NativeProbability b.probability b.pPlayer b.pTime b.pPort b.union
  b.unionPlayer b.unionTime b.unionPort b.members b.chi b.world
def U : Prop := if b.selectedConvention then
  NativeExactUtility b.utility b.uPlayer b.uHorizon b.uIndex b.selected b.uEntry b.uDeadline
  else NativeMaxUtility b.utility b.uPlayer b.uHorizon b.uIndex b.menu b.expectedUtility
    b.uEntry b.uDeadline
def Nash : Prop :=
  MenuNash b.game b.protocol (b.entering : Measure X) b.decode b.freePositive b.fallback b.payoff
def tests : Fin 4 → Prop := ![b.D,b.P,b.U,b.Nash]
def passes : Prop := FourHistoryTests b.tests
end DeclaredBattery

/-- The four sets are the actual annotated native tests. Their data do
not include any asserted winner law, calibration, product law or success. -/
@[clause "19.61" 1]
theorem result_battery_19_61_1_L641 {Z : Type*}
    (b : Z → DeclaredBattery (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)
      (X := X) (QD := QD) (QP := QP) (QU := QU) (UU := UU) (C := C)) :
    {z | (b z).passes} = {z | (b z).D} ∩ {z | (b z).P} ∩ {z | (b z).U} ∩ {z | (b z).Nash} := by
  simpa [DeclaredBattery.passes,DeclaredBattery.tests] using
      result_19_61_1_L641 (fun z ↦ (b z).tests)

/-- SM3.1: for any nonnegative-parameter path of complete declared
native batteries with their fixed meanings and protocols, the first outward
failure of simultaneous passage is the infimum of the four separate exits.
No individual standard is assumed to pass along that path. -/
@[clause "19.63" 1]
theorem result_battery_19_63_1_L641
    (path : ℝ≥0 → DeclaredBattery (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB)
      (X := X) (QD := QD) (QP := QP) (QU := QU) (UU := UU) (C := C)) :
    FirstExit.outward (fun l ↦ (path l).passes) =
      ⨅ k, FirstExit.outward (fun l ↦ (path l).tests k) :=
  FirstExit.all_eq_inf (fun k l ↦ (path l).tests k)

end
end MindFormal.A640Standards
