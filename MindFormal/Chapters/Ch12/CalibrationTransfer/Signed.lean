import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Chapters.Ch12.CalibrationScale.Residual
import MindFormal.Chapters.Ch12.NativeExpectationRepair.Calibration
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationScale
open scoped NNReal BigOperators

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The complete signed residual, before comparison with the interpreted
frequency. Its two terms separate entering/ongoing activity from the entire
clipped support/pool target; no competing content is discarded. -/
def signedResidual (a : A) (χ : ℝ) (ω : Ω) (t : ℝ≥0) (i : Fin (N a)) (p : ℝ) : ℝ :=
  activity E.observed a t ω i - target E.observed a t ω i +
    (max (support E.observed a t ω i /
      pool (E.observed.member a).activity.σ (support E.observed a t ω) -
      (E.observed.member a).activity.g) 0 - χ * p)

structure SignedConclusions (a : A) (χ : ℝ) (label : D → Fin (N a))
    (F : InterpretedEvents μ D) : Prop where
  error : ∀ ω t d, likelihood E.observed a χ t ω (label d) - F.target d =
    signedResidual E a χ ω t (label d) (F.target d) / χ
  upward : ∀ ω t d, F.target d < likelihood E.observed a χ t ω (label d) ↔
    0 < signedResidual E a χ ω t (label d) (F.target d)
  absent : ∀ ω t d, likelihood E.observed a χ t ω (label d) = F.target d ↔
    signedResidual E a χ ω t (label d) (F.target d) = 0
  reverse : ∀ ω t d, likelihood E.observed a χ t ω (label d) < F.target d ↔
    signedResidual E a χ ω t (label d) (F.target d) < 0
  original_focus : ∀ ω a (t H : ℝ≥0), t ≤ H → E.observed.rawMode t ω a =
    residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
      (E.observed.records H ω a true).val t
  causal_returns : ∀ t ω, E.observed.input t ω = E.receipts.emit t
    (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω

theorem signed_conclusions (a : A) {χ : ℝ} (hχ : 0 < χ)
    (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    SignedConclusions E a χ label F := by
  have he (ω t d) : likelihood E.observed a χ t ω (label d) - F.target d =
      signedResidual E a χ ω t (label d) (F.target d) / χ := by
    unfold likelihood signedResidual target normalizedTarget
    field_simp
    ring
  refine ⟨he, ?_, ?_, ?_, ?_, E.receipts.actual⟩
  · intro ω t d
    rw [← sub_pos, he, div_pos_iff_of_pos_right hχ]
  · intro ω t d
    rw [← sub_eq_zero, he, div_eq_zero_iff]
    simp [hχ.ne']
  · intro ω t d
    rw [← sub_neg, he, div_lt_iff₀ hχ]
    simp only [zero_mul]
  · intro ω a t H ht
    exact focus_identity E.observed a ω ht

/-- With no deterministic normal push, the benchmark residual gives all
three signs. Rare base rates alone never replace these signed tests. -/
theorem settled_signs {C : Type*} [Fintype C] {χ g L : ℝ}
    (hχ : 0 < χ) (p Z : C → ℝ) (hp : ∑ i, p i = 1)
    (hcap : χ + (Fintype.card C : ℝ) * g < 1)
    (hP : 0 < pool L Z) (i : C) (hpi : 0 < p i) :
    (p i < normalizedTarget L g Z i / χ ↔ 0 < residualNumerator χ g L p Z i) ∧
      (normalizedTarget L g Z i / χ < p i ↔ residualNumerator χ g L p Z i < 0) :=
  residual_signs hχ p Z hp hcap hP i hpi

/-- Explicit complete-support comparisons at the flight posterior. The
rare-outcome upward bias can disappear and reverse at one fixed unit. -/
theorem disappearance_reversal :
    normalizedTarget (1 : ℝ) 0 (fun _ : Bool ↦ (1 / 2 : ℝ)) true / (1 / 2) = 1 / 2 ∧
      normalizedTarget (1 : ℝ) 0 (fun b : Bool ↦ if b then 0 else 1) true /
        (1 / 2) < 1 / 2 := by
  norm_num [normalizedTarget, pool]

end
end MindFormal.CalibrationTransfer
