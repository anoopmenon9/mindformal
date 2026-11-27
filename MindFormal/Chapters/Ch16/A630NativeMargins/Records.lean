import MindFormal.Run.A630NativeMargins.Serial
import MindFormal.Run.A595Trade.CompleteIto
import MindTag

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J X I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  [MeasurableSpace X]

/-- 19.4 clause 1. Given a finite instrument of the complete native
continuation, its declared participants' partitions and zero-mass convention,
the read is measurable and its exact common information algebra is their
intersection. The encoding covers every complete history, with no success
conditioning. The identity also holds on infinite record spaces.
Supplied proof steps: none. -/
@[clause "19.4" 1]
theorem result_19_4_1_L636
    (D : FiniteInstrument (X := X) (I := I) E.observed) :
    Measurable D.read ∧ D.commonInformation = ⨅ i, information (D.partitions i) :=
  ⟨D.measurable_read,D.common_intersection⟩

/-- 19.4 clause 2. For the same actual complete record instrument and
its declared null-record convention, a set is a nonempty atom of the
intersection algebra exactly when it is a connected component generated
by a move within any participant's retained information cell. No
positive-mass or successful-history restriction is added to an atom.
Supplied proof steps: none. -/
@[clause "19.4" 2]
theorem result_19_4_2_L636
    (D : FiniteInstrument (X := X) (I := I) E.observed) (event : Set D.Record) :
    InformationAtom D.commonInformation event ↔ ∃ x, event = component D.partitions x :=
  D.atoms event

/-- 19.4 clause 3. On the finite declared record space with its actual
null convention, iterated knowledge holds precisely at components wholly
contained in the event. The recursion stabilizes in at most the number
of initially retained event records. Neither visited outcomes nor correct
answers define the support. Supplied proof steps: none. -/
@[clause "19.4" 3]
theorem result_19_4_3_L636 [Finite X]
    (D : FiniteInstrument (X := X) (I := I) E.observed) (event : Set D.Record) :
    (∀ x, x ∈ commonKnowledge D.partitions event ↔ component D.partitions x ⊆ event) ∧
      ∃ k ≤ event.ncard, commonKnowledge D.partitions event = knowledge D.partitions event k ∧
        ∀ m, k ≤ m → knowledge D.partitions event m = knowledge D.partitions event k :=
  ⟨D.common_knowledge event,finite_commonKnowledge D.partitions event⟩

/-- 19.2 clause 1. In a complete admitted continuation a serial task
requires d native IV selections at increasing actual slots. On completion
of its last required slot the elapsed time from the eligible zero start
is at least (d - 1)rho. Entering residual waits only strengthen the bound;
intervening selections and simultaneous IV/V boundaries are permitted.
The terminal mark is the task completion observation, not an assumed
spacing rule. Supplied proof steps: none. -/
@[clause "19.2" 1]
theorem result_19_2_1_L636 (H : ℝ≥0) (ω : Ω) (a : A) {d : ℕ}
    (hd : 0 < d) (slot : Fin d → ℕ) (ordered : StrictMono slot)
    (t : ℝ) (label : Fin (N a))
    (completed : (E.observed.records H ω a true).val.val (slot ⟨d - 1, by omega⟩) =
      (t, Sum.inl label)) :
    ((d - 1 : ℕ) : ℝ) * (E.observed.member a).pause true ≤ t :=
  native_serial_depth E.observed H ω a hd slot ordered t label completed

/-- 19.2 clause 2. Each stage success is read from the actual complete
record. Given its conditional lower certificate after all previous
successes, the probability of surviving every stage is at least the
product of 1-epsilon_j. Errors are at most one; negative errors would
merely be stronger certificates. No independence is assumed. The past
algebras must know the full previous-success event and be subalgebras of
the actual probability space. Supplied proof steps: none. -/
@[clause "19.2" 2]
theorem result_19_2_2_L636 [Finite X] [MeasurableSingletonClass X]
    (D : FiniteInstrument (X := X) (I := I) E.observed)
    (success : ℕ → Set X) (past : ℕ → MeasurableSpace Ω) (ε : ℕ → ℝ)
    (hsub : ∀ j, past j ≤ mΩ)
    (hknown : ∀ j, MeasurableSet[past j] (survived (fun j ↦ D.read ⁻¹' success j) j))
    (hε : ∀ j, ε j ≤ 1)
    (hconditional : ∀ j, ∀ᵐ ω ∂μ, ω ∈ survived (fun j ↦ D.read ⁻¹' success j) j →
      1 - ε j ≤ μ[(D.read ⁻¹' success j).indicator (1 : Ω → ℝ) | past j] ω) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - ε j)) ≤
      μ.real (survived (fun j ↦ D.read ⁻¹' success j) k) :=
  serial_survival μ _ past _ hsub hknown
    (fun j ↦ (Set.toFinite (success j)).measurableSet.preimage D.measurable_read)
    (fun j ↦ sub_nonneg.mpr (hε j)) hconditional k

end
end MindFormal.A630NativeMargins
