import MindFormal.Run.SupportRecords
import MindFormal.Tools.AfriatEnvelope
import Mathlib.Probability.Kernel.Composition.MeasureComp
set_option linter.style.header false

namespace MindFormal.RevealedChoice
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The timed native observation law retains the no-act marker. -/
def recordLaw (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (k : ℕ) :
    Measure (ActionSlot (Fin N)) := E.ground.μ.map (E.supportRecord H false k)

/-- The law of every timed native slot of both clocks, through the
experiment's horizon. The existing slot representation retains absence. -/
def completeRecordLaw (E : StateExperiment Ω N n T Λ J) :
    Measure (Bool → ℕ → ActionSlot (Fin N)) :=
  E.ground.μ.map (fun ω c k ↦ E.supportRecord E.horizon c k ω)

/-- All coordinates of the complete native record are measurable. -/
theorem complete_record_measurable (E : StateExperiment Ω N n T Λ J) :
    Measurable (fun ω c k ↦ E.supportRecord E.horizon c k ω) :=
  Measurable.of_eval fun c ↦ Measurable.of_eval fun k ↦
    E.support_record_measurable E.horizon c k

/-- The joint law of the full activity path and both complete timed
records. The path is read on every time of the horizon, without binning. -/
def activityRecordLaw (E : StateExperiment Ω N n T Λ J) :
    Measure ((HorizonTime (E.horizon : ℝ) → Fin N → ℝ) ×
      (Bool → ℕ → ActionSlot (Fin N))) :=
  E.ground.μ.map (fun ω ↦ ((fun t i ↦ (E.supportHistory ω).x t i),
    fun c k ↦ E.supportRecord E.horizon c k ω))

/-- The complete activity path and the native records are jointly
measurable, by the already constructed adapted physical path. -/
theorem activity_record_measurable (E : StateExperiment Ω N n T Λ J) :
    Measurable (fun ω ↦ ((fun t : HorizonTime (E.horizon : ℝ) ↦
      (E.supportHistory ω).x t), fun c k ↦ E.supportRecord E.horizon c k ω)) := by
  apply Measurable.prodMk _ (complete_record_measurable E)
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro i
  have hm := ((physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1
    t.val.toNNReal).mono (E.ground.filtration.le _) le_rfl
  exact (measurable_pi_apply (.inr (.inl i))).comp (measurable_subtype_coe.comp hm)

/-- RP1.3 for a common candidate class of complete native experiments:
a requested preparation quantity is recoverable exactly when it is constant
on all equal-law fibers. Recovery is set theoretic; measurable recovery is
a separate factorization problem. This is no finite-sample estimator. -/
theorem native_identification_own_floor_corner {Candidate Read : Type*} [Nonempty Read]
    (candidate : Candidate → StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (k : ℕ) (read : Candidate → Read) :
    (∃ recover : Measure (ActionSlot (Fin N)) → Read,
      ∀ θ, recover (recordLaw (candidate θ) H k) = read θ) ↔
    ∀ θ θ', recordLaw (candidate θ) H k = recordLaw (candidate θ') H k → read θ = read θ' :=
  identifies_iff_fibers (fun θ ↦ recordLaw (candidate θ) H k) read

/-- Forgetting a part of the observation only merges candidate fibers. -/
theorem forgetting_enlarges_fiber {Candidate X Y : Type*}
    (observe : Candidate → X) (forget : X → Y) (θ : Candidate) :
    {θ' | observe θ' = observe θ} ⊆ {θ' | forget (observe θ') = forget (observe θ)} :=
  fun _ h ↦ congrArg forget h

/-- A fixed protocol's observation kernel acts on its complete two-clock
record law. Deterministic time bins and omitted coordinates are kernels too. -/
def observedLaw {Y : Type*} [MeasurableSpace Y] (E : StateExperiment Ω N n T Λ J)
    (κ : Kernel (Bool → ℕ → ActionSlot (Fin N)) Y) : Measure Y :=
  κ ∘ₘ completeRecordLaw E

/-- A stochastic observation kernel preserves probability mass. -/
theorem observed_probability {Y : Type*} [MeasurableSpace Y]
    (E : StateExperiment Ω N n T Λ J)
    (κ : Kernel (Bool → ℕ → ActionSlot (Fin N)) Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (observedLaw E κ) := by
  have := E.ground.probability
  have : IsProbabilityMeasure (completeRecordLaw E) :=
    (Measure.isProbabilityMeasure_map_iff (complete_record_measurable E).aemeasurable).mpr
      E.ground.probability
  exact inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ completeRecordLaw E))

variable {P : Type*} {Y : P → Type*} [∀ p, MeasurableSpace (Y p)]

/-- The candidate class is a set of families of the existing experiments.
Within a candidate every protocol uses one mind; its world, preparation,
ground and horizon may depend on the protocol. This adds no run interface. -/
def sameMind (e : P → StateExperiment Ω N n T Λ J) : Prop :=
  ∀ p q, (e p).mind = (e q).mind

/-- The family of observed laws, with one fixed observation kernel for
each protocol and no kernel depending on the candidate. -/
def familyLaw (e : P → StateExperiment Ω N n T Λ J)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p)) : ∀ p, Measure (Y p) :=
  fun p ↦ observedLaw (e p) (κ p)

/-- RP1.3's identified set: reads of the coherent candidates in the given
class matching every observed protocol law. An empty fiber stays empty. -/
def identifiedSet {Read : Type*} (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (law : ∀ p, Measure (Y p)) (read : (P → StateExperiment Ω N n T Λ J) → Read) : Set Read :=
  read '' {e | e ∈ C ∧ sameMind e ∧ familyLaw e κ = law}

/-- The boxed RP1.3 formula, retaining one instance per candidate across
all protocols and the full measured two-clock histories before observation. -/
theorem mem_identifiedSet {Read : Type*} (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (law : ∀ p, Measure (Y p)) (read : (P → StateExperiment Ω N n T Λ J) → Read) (r : Read) :
    r ∈ identifiedSet C κ law read ↔ ∃ e ∈ C, sameMind e ∧
      (∀ p, observedLaw (e p) (κ p) = law p) ∧ read e = r := by
  simp only [identifiedSet, mem_image, mem_ofPred_eq, and_assoc, funext_iff, familyLaw]

/-- RP1.3 on whole protocol families: a quantity has a set-theoretic
recovery map exactly when each identified set contains at most one read.
No measurable estimator or finite-sample claim is made. -/
theorem native_identification {Read : Type*} [Nonempty Read]
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    (∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ e ∈ C, sameMind e → recover (familyLaw e κ) = read e) ↔
      ∀ law, (identifiedSet C κ law read).Subsingleton := by
  constructor
  · rintro ⟨recover, hr⟩ law r ⟨e, ⟨he, hm, hl⟩, her⟩ r' ⟨e', ⟨he', hm', hl'⟩, her'⟩
    rw [← her, ← her', ← hr e he hm, ← hr e' he' hm', hl, hl']
  · intro h
    let candidates := {e : P → StateExperiment Ω N n T Λ J // e ∈ C ∧ sameMind e}
    obtain ⟨recover, hr⟩ := (identifies_iff_fibers
      (fun e : candidates ↦ familyLaw e.val κ) (fun e : candidates ↦ read e.val)).mpr (by
        intro e e' heq
        exact h (familyLaw e.val κ)
          ⟨e.val, ⟨e.property.1, e.property.2, rfl⟩, rfl⟩
          ⟨e'.val, ⟨e'.property.1, e'.property.2, heq.symm⟩, rfl⟩)
    exact ⟨recover, fun e he hm ↦ hr ⟨e, he, hm⟩⟩

/-- A further observation kernel can only enlarge the identified set.
Measurement noise and deterministic forgetting are both included. -/
theorem forgetting_identifiedSet {Read : Type*} {Z : P → Type*}
    [∀ p, MeasurableSpace (Z p)]
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (forget : ∀ p, Kernel (Y p) (Z p)) (law : ∀ p, Measure (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    identifiedSet C κ law read ⊆
      identifiedSet C (fun p ↦ forget p ∘ₖ κ p) (fun p ↦ forget p ∘ₘ law p) read := by
  rintro r ⟨e, ⟨he, hm, hl⟩, hr⟩
  refine ⟨e, ⟨he, hm, ?_⟩, hr⟩
  funext p
  change (forget p ∘ₖ κ p) ∘ₘ completeRecordLaw (e p) = _
  rw [← Measure.comp_assoc]
  exact congrArg (fun μ ↦ forget p ∘ₘ μ) (congrFun hl p)

/-- Applying a measurable binning or coordinate-forgetting map after
observation is the deterministic instance of the kernel theorem. -/
theorem measurable_forgetting_identifiedSet {Read : Type*} {Z : P → Type*}
    [∀ p, MeasurableSpace (Z p)]
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (forget : ∀ p, Y p → Z p) (hf : ∀ p, Measurable (forget p))
    (law : ∀ p, Measure (Y p)) (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    identifiedSet C κ law read ⊆ identifiedSet C
      (fun p ↦ Kernel.deterministic (forget p) (hf p) ∘ₖ κ p)
      (fun p ↦ Kernel.deterministic (forget p) (hf p) ∘ₘ law p) read :=
  forgetting_identifiedSet C κ (fun p ↦ Kernel.deterministic (forget p) (hf p)) law read

/-- More protocols shrink the matching candidate set and hence its set of
reads. Calibrated additional observations are additional tests of this form. -/
theorem more_protocols_shrink {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (law : ∀ p, Measure (Y p)) (read : (P → StateExperiment Ω N n T Λ J) → Read)
    {S U : Set P} (hSU : S ⊆ U) :
    read '' {e | e ∈ C ∧ sameMind e ∧ ∀ p ∈ U, observedLaw (e p) (κ p) = law p} ⊆
      read '' {e | e ∈ C ∧ sameMind e ∧ ∀ p ∈ S, observedLaw (e p) (κ p) = law p} := by
  rintro r ⟨e, ⟨he, hm, hl⟩, hr⟩
  exact ⟨e, ⟨he, hm, fun p hp ↦ hl p (hSU hp)⟩, hr⟩

end
end MindFormal.RevealedChoice
