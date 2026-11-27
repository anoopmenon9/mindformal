import MindFormal.Run.CompanionSharedEvidence.CommonEvidence
import MindFormal.Tools.CompanionSharedEvidence.CoverageComparison

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal BigOperators

variable {Ω A J Z U Hist : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- The printed implemented-quotient interface. Hist ranges over the
specified reachable conditional complete histories. Each conditional
composition has an actual native experiment and complete record, not a
controller that prescribes internal states. `conditional` is total
probability for EVERY next-state event and history, with the same kernel
on each observed-state fiber. No optimal probability or attaining policy
is a field. The absorbing flag records prior success without holding any
physical writer. -/
structure ImplementedCoverage (M : FiniteCoverage Z U) where
  state : Hist → Z
  branch : Hist → U → Z → Hist
  branch_state : ∀ h u z, state (branch h u z) = z
  experiment : ∀ d, Hist → FiniteCoverage.Plan Z U d →
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  instrument : ∀ d h p, FiniteInstrument (X := Z) (I := Unit) (experiment d h p).observed
  initial : ∀ h p ω, (instrument 0 h p).read ω = state h
  stopped : ∀ d h (p : FiniteCoverage.Plan Z U (d+1)), p.1 = none →
    ∀ ω, (instrument (d+1) h p).read ω = state h
  absorbing : ∀ d h p, M.hit (state h) = true →
    ∀ ω, M.hit ((instrument d h p).read ω) = true
  conditional : ∀ d h (p : FiniteCoverage.Plan Z U (d+1)) u,
    p.1 = some u → M.valid (d+1) (state h) p → M.hit (state h) = false →
    ∀ S : Set Z,
      (μ.map (instrument (d+1) h p).read).real S =
        ∑ z, M.kernel u (state h) z*
          (μ.map (instrument d (branch h u z) (p.2 z)).read).real S

theorem encoded_bit_probability {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (f : Ω → X) (hf : Measurable f)
    (test : X → Bool) (bit : Bool) (same : ∀ ω, test (f ω) = bit) :
    (μ.map f).real {x | test x = true} = if bit then 1 else 0 := by
  rw [Measure.real,Measure.map_apply hf (Set.to_countable _).measurableSet]
  cases bit
  · have pre : f ⁻¹' {x | test x = true} = ∅ := by ext ω; simp [same ω]
    rw [pre]; simp
  · have pre : f ⁻¹' {x | test x = true} = univ := by ext ω; simp [same ω]
    rw [pre]; simp

namespace ImplementedCoverage
variable {M : FiniteCoverage Z U}
  (C : ImplementedCoverage (A := A) (N := N) (n := n) (V := V) (Λ := Λ)
    (hB := hB) (Hist := Hist) M)

theorem terminal_probability (d : ℕ) (h : Hist) (p : FiniteCoverage.Plan Z U d)
    (valid : M.valid d (C.state h) p) :
    (μ.map (C.instrument d h p).read).real {z | M.hit z = true} =
      M.evaluate d (C.state h) p := by
  induction d generalizing h with
  | zero =>
    exact encoded_bit_probability (μ := μ) _ (C.instrument 0 h p).measurable_read M.hit
      (M.hit (C.state h)) (fun ω ↦ congrArg M.hit (C.initial h p ω))
  | succ d ih =>
    cases hit : M.hit (C.state h) with
    | true =>
      have prob := encoded_bit_probability (μ := μ) _ (C.instrument (d+1) h p).measurable_read
        M.hit true (C.absorbing (d+1) h p hit)
      simpa only [FiniteCoverage.evaluate,hit,↓reduceIte] using prob
    | false =>
      cases command : p.1 with
      | none =>
        have prob := encoded_bit_probability (μ := μ) _ (C.instrument (d+1) h p).measurable_read
          M.hit false (fun ω ↦ by rw [C.stopped d h p command ω,hit])
        simpa only [FiniteCoverage.evaluate,hit,Bool.false_eq_true,↓reduceIte,
          command,FiniteCoverage.average] using prob
      | some u =>
        rw [C.conditional d h p u command valid hit]
        simp only [FiniteCoverage.evaluate,hit,Bool.false_eq_true,↓reduceIte,
          command,FiniteCoverage.average]
        apply Finset.sum_congr rfl
        intro z _
        have hv : M.valid d (C.state (C.branch h u z)) (p.2 z) := by
          rw [C.branch_state]
          exact valid.2 z
        rw [ih (C.branch h u z) (p.2 z) hv,C.branch_state]

/-- Native attainment follows from finite maximization and the supplied
implementation closure, rather than being assumed in the interface. -/
theorem exact_optimum (d : ℕ) (h : Hist) :
    (∀ p, M.valid d (C.state h) p →
      (μ.map (C.instrument d h p).read).real {z | M.hit z = true} ≤ M.value d (C.state h)) ∧
    (∃ p, M.valid d (C.state h) p ∧
      (μ.map (C.instrument d h p).read).real {z | M.hit z = true} = M.value d (C.state h)) := by
  constructor
  · intro p valid
    rw [C.terminal_probability d h p valid]
    exact (M.bellman d).2.1 (C.state h) p valid
  · obtain ⟨p,valid,optimal⟩ := (M.bellman d).2.2 (C.state h)
    exact ⟨p,valid,(C.terminal_probability d h p valid).trans optimal⟩

end ImplementedCoverage
end
end MindFormal.CompanionSharedEvidence
