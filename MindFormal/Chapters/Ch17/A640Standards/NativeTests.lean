import MindTag
import MindFormal.Chapters.Ch17.A640Standards.NativeRace
import MindFormal.Chapters.Ch17.A640Standards.MenuGameTests
import MindFormal.Tools.A640Standards.FirstExit

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory NativeRows
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Physical words index complete protocols; their annotations are fixed
field meanings. A fragment certifies exactly its annotated queries. -/
def NativeDeduction {Q : Type*}
    (D : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (bar : ℝ) (entails : Q → Prop) : Prop :=
  ∀ q, (1/2 < μ.real {ω | bar ≤ activity (D q).observed (player q) (time q) ω (port q)}) ↔
    entails q

/-- Trialwise atom calibration and each separately queried union are
different physical obligations. External member sums spend no extra port. -/
def NativeProbability {Q U : Type*} [Fintype Q]
    (P : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (union : U → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (up : U → A) (ut : U → ℝ≥0) (ui : ∀ q, Fin (N (up q)))
    (members : U → Finset Q) (χ : ℝ) (world : Q → ℝ) : Prop :=
  (∀ q, ∀ᵐ ω ∂μ, likelihood (P q).observed (player q) χ (time q) ω (port q)=world q) ∧
    ∀ u, ∀ᵐ ω ∂μ, activity (union u).observed (up u) (ut u) ω (ui u)=
      ∑ q ∈ members u, activity (P q).observed (player q) (time q) ω (port q)

/-- Exact utility tests the first eligible native V mark, including its
deadline and all previous slots. Its selected label is independently fixed
by the offered menu, expected utility and the declared priority. -/
def NativeExactUtility {Q : Type*}
    (U : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0) (index : Q → ℕ)
    (winner : ∀ q, Fin (N (player q))) (entry deadline : Q → ℝ) : Prop :=
  ∀ q, ∀ᵐ ω ∂μ, FirstEligible (E := U q) (a := player q) (H := H q)
    ω (index q) (winner q) (entry q) (deadline q)

/-- The independently declared maximizing-support convention allows all
maximizers. It still counts a missing first eligible mark as failure. -/
def NativeMaxUtility {Q : Type*}
    (U : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0) (index : Q → ℕ)
    (menu : ∀ q, Finset (Fin (N (player q))))
    (payoff : ∀ q, Fin (N (player q)) → ℝ) (entry deadline : Q → ℝ) : Prop :=
  ∀ q, ∀ᵐ ω ∂μ, ∃ i ∈ menu q,
    (∀ j ∈ menu q, payoff q j ≤ payoff q i) ∧
      FirstEligible (E := U q) (a := player q) (H := H q)
        ω (index q) i (entry q) (deadline q)

/-- These weaker instruments are separately named, not folded into P or U. -/
def NativeMeanCalibration {Q : Type*}
    (P : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (time : Q → ℝ≥0) (port : ∀ q, Fin (N (player q)))
    (χ : ℝ) (world : Q → ℝ) : Prop :=
  ∀ q, (∫ ω, activity (P q).observed (player q) (time q) ω (port q) ∂μ)=χ*world q

def NativeMajorityUtility {Q : Type*}
    (U : Q → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (player : Q → A) (H : Q → ℝ≥0) (index : Q → ℕ)
    (winner : ∀ q, Fin (N (player q))) (entry deadline : Q → ℝ) : Prop :=
  ∀ q, 1/2 < μ.real {ω | FirstEligible (E := U q) (a := player q) (H := H q)
    ω (index q) (winner q) (entry q) (deadline q)}

/-- A battery's four exact tests are evaluated on complete histories.
N is MenuNash on its declared complete free native encounter; using a
settled N additionally requires its separately established behavioral
limit. This finite map asserts neither acquisition nor nonemptiness. -/
def FourHistoryTests (tests : Fin 4 → Prop) : Prop := ∀ k, tests k

/-- SM1.1 is the exact intersection of the four separately declared
history tests, with every strict/weak/equality convention left intact. -/
theorem result_19_61_1_L641 {Z : Type*} (tests : Z → Fin 4 → Prop) :
    {z | FourHistoryTests (tests z)} =
      {z | tests z 0} ∩ {z | tests z 1} ∩ {z | tests z 2} ∩ {z | tests z 3} := by
  ext z
  simp only [mem_ofPred_eq,mem_inter_iff,FourHistoryTests]
  constructor
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ k
    fin_cases k <;> assumption

/-- SM3.1 applies the exact tests pointwise along a specified path of
complete protocols. The extended infimum retains infinity and ties. -/
theorem result_19_63_1_L641 (tests : Fin 4 → ℝ≥0 → Prop) :
    FirstExit.outward (fun l ↦ FourHistoryTests (fun k ↦ tests k l)) =
      ⨅ k, FirstExit.outward (tests k) := FirstExit.all_eq_inf tests

/-- SM3's differentiable equality and continuous finite-margin cases.
The quadratic example shows that a zero first derivative does not preserve
an equality. Simple-root sensitivities are derived in FirstExit separately. -/
@[clause "19.63" 2]
theorem result_19_63_2_L641
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite K]
    (f : ℝ → F) (v : F) (hf : HasDerivAt f v 0) (hv : v ≠ 0) (h0 : f 0 = 0)
    (G : K → ℝ → ℝ) (hc : ∀ k, ContinuousAt (G k) 0) (hp : ∀ k, 0 < G k 0) :
    FirstExit.outward (fun l ↦ f l=0)=0 ∧
      (∃ r > 0, ∀ l ∈ Ico (0 : ℝ) r, ∀ k, 0 < G k l) ∧
      HasDerivAt (fun l : ℝ ↦ l^2) 0 0 ∧
        FirstExit.outward (fun l ↦ (l : ℝ)^2=0)=0 :=
  ⟨(FirstExit.equality_derivative f v hf hv h0).2,
    FirstExit.positive_margins G hc hp,FirstExit.tangent_counterexample⟩

end
end MindFormal.A640Standards
