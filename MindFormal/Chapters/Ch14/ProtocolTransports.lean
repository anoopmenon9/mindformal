import MindFormal.Chapters.Ch14.ReadRecalibration
set_option linter.style.header false

/-! RP1.3 with the three exact own-run transports. Protocols may have
different worlds, starts, grounds and horizons; one candidate has one mind.
All observation kernels are fixed independently of the candidate. -/
namespace MindFormal.RevealedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J P : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {Y : P → Type*} [∀ p, MeasurableSpace (Y p)]

/-- RP1.4 preserves the same-mind condition and every observed protocol
law, with every kernel applied to the complete timed record. -/
theorem scalar_family (e : P → StateExperiment Ω N n T Λ J) (hm : sameMind e)
    (a : ℝ) (ha : 0 < a)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p)) :
    sameMind (fun p ↦ UnitTransport.experiment (e p) a ha) ∧
      familyLaw (fun p ↦ UnitTransport.experiment (e p) a ha) κ = familyLaw e κ := by
  constructor
  · intro p q
    exact congrArg (fun I ↦ UnitTransport.rescale I a ha) (hm p q)
  · funext p
    simp only [familyLaw, observedLaw, UnitTransport.complete_record_law]

/-- In a class closed under RP1.4, each transported read belongs to the
original candidate's identified set, for every family and every kernel. -/
theorem scalar_identified {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (e : P → StateExperiment Ω N n T Λ J) (he : e ∈ C) (hm : sameMind e)
    (a : ℝ) (ha : 0 < a)
    (closed : ∀ f ∈ C, sameMind f → (fun p ↦ UnitTransport.experiment (f p) a ha) ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    read (fun p ↦ UnitTransport.experiment (e p) a ha) ∈
      identifiedSet C κ (familyLaw e κ) read :=
  ⟨_, ⟨closed e he hm, (scalar_family e hm a ha κ).1, (scalar_family e hm a ha κ).2⟩, rfl⟩

/-- Any read distinguished by the explicit RP1.4 image cannot be recovered
in a class closed under that image. The read distinction is the stated
selection of quantity; the observation equality is proved, never assumed. -/
theorem scalar_not_recovered {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (e : P → StateExperiment Ω N n T Λ J) (he : e ∈ C) (hm : sameMind e)
    (a : ℝ) (ha : 0 < a)
    (closed : ∀ f ∈ C, sameMind f → (fun p ↦ UnitTransport.experiment (f p) a ha) ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read)
    (changed : read (fun p ↦ UnitTransport.experiment (e p) a ha) ≠ read e) :
    ¬ ∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ f ∈ C, sameMind f → recover (familyLaw f κ) = read f := by
  rintro ⟨recover, hr⟩
  obtain ⟨hm', hl⟩ := scalar_family e hm a ha κ
  apply changed
  rw [← hr _ (closed e he hm) hm', hl, hr e he hm]

/-- The positive pool floor supplies a concrete unrecoverable read at
nonunit scale; no difference of instances or observations is assumed. -/
theorem scalar_floor_not_recovered
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (e : P → StateExperiment Ω N n T Λ J) (he : e ∈ C) (hm : sameMind e)
    (a : ℝ) (ha : 0 < a) (hne : a ≠ 1)
    (closed : ∀ f ∈ C, sameMind f → (fun p ↦ UnitTransport.experiment (f p) a ha) ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p)) (p : P) :
    ¬ ∃ recover : (∀ p, Measure (Y p)) → ℝ,
      ∀ f ∈ C, sameMind f → recover (familyLaw f κ) = (f p).mind.activity.σ := by
  apply scalar_not_recovered C e he hm a ha closed κ (fun f ↦ (f p).mind.activity.σ)
  intro h
  exact hne ((UnitTransport.read_unchanged_iff a _).mp h |>.resolve_right
    (e p).mind.activity.σ_pos.ne')

/-- RP1.5 preserves the per-candidate instance and every observed law,
with arbitrary positive units for each value kind. -/
theorem value_family (e : P → StateExperiment Ω N n T Λ J) (hm : sameMind e)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p)) :
    sameMind (fun p ↦ ValueUnits.experiment (e p) h hh) ∧
      familyLaw (fun p ↦ ValueUnits.experiment (e p) h hh) κ = familyLaw e κ := by
  constructor
  · intro p q
    exact congrArg (fun I ↦ ValueUnits.rescale I h) (hm p q)
  · funext p
    simp only [familyLaw, observedLaw, ValueUnits.complete_record_law]

/-- Closure under RP1.5 puts the entire value-unit orbit in one identified
set, with no restriction on observation kernels. -/
theorem value_identified {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (e : P → StateExperiment Ω N n T Λ J) (he : e ∈ C) (hm : sameMind e)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (closed : ∀ f ∈ C, sameMind f → (fun p ↦ ValueUnits.experiment (f p) h hh) ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    read (fun p ↦ ValueUnits.experiment (e p) h hh) ∈
      identifiedSet C κ (familyLaw e κ) read :=
  ⟨_, ⟨closed e he hm, (value_family e hm h hh κ).1, (value_family e hm h hh κ).2⟩, rfl⟩

/-- A read changed by the proved value-unit image cannot be recovered.
`ValueUnits.own_hidden_reads` identifies exactly which actual value
coordinates change; the hypothesis here selects a distinguished read. -/
theorem value_not_recovered {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J))
    (e : P → StateExperiment Ω N n T Λ J) (he : e ∈ C) (hm : sameMind e)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (closed : ∀ f ∈ C, sameMind f → (fun p ↦ ValueUnits.experiment (f p) h hh) ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read)
    (changed : read (fun p ↦ ValueUnits.experiment (e p) h hh) ≠ read e) :
    ¬ ∃ recover : (∀ p, Measure (Y p)) → Read,
      ∀ f ∈ C, sameMind f → recover (familyLaw f κ) = read f := by
  rintro ⟨recover, hr⟩
  obtain ⟨hm', hl⟩ := value_family e hm h hh κ
  apply changed
  rw [← hr _ (closed e he hm) hm', hl, hr e he hm]

section Recalibration
variable (e : P → StateExperiment Ω N n T Λ J) (hO hY : ℝ → ℝ)
  (hOm : StrictMono hO) (hYm : StrictMono hY)
  (hOL : ∀ p, LocallyLipschitz (hO ∘ (e p).mind.reads.output))
  (hYL : ∀ p, LocallyLipschitz (hY ∘ (e p).mind.reads.attention))
  (hOB : ∀ p R, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hO ∘ (e p).mind.reads.output) {z | ‖z.val‖ ≤ R})
  (hYB : ∀ p R, 0 ≤ R → ∃ K : ℝ≥0,
    LipschitzOnWith K (hY ∘ (e p).mind.reads.attention) {z | ‖z.val‖ ≤ R})
  (hOG : ∀ p, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hO ((e p).mind.reads.output z)| ≤ K * (1 + ‖z.val‖))
  (hYG : ∀ p, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, |hY ((e p).mind.reads.attention z)| ≤ K * (1 + ‖z.val‖))
local notation "e'" => fun p ↦ ReadRecalibration.experiment (e p) hO hY hOm hYm
  (hOL p) (hYL p) (hOB p) (hYB p) (hOG p) (hYG p)

/-- Arbitrary increasing recalibration under exactly the composed-read
hold preserves coherent candidates and every observed protocol law. -/
theorem recalibration_family (hm : sameMind e)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p)) :
    sameMind e' ∧ familyLaw e' κ = familyLaw e κ := by
  constructor
  · intro p q
    change ReadRecalibration.recalibrate (e p).mind hO hY (hOL p) (hYL p) =
      ReadRecalibration.recalibrate (e q).mind hO hY (hOL q) (hYL q)
    congr 1
    exact hm p q
  · funext p
    simp only [familyLaw, observedLaw, ReadRecalibration.complete_record_law]

/-- A recalibrated candidate in the class is in the original identified
set. A class closed under recalibration supplies this membership. -/
theorem recalibration_identified {Read : Type*}
    (C : Set (P → StateExperiment Ω N n T Λ J)) (hm : sameMind e) (closed : e' ∈ C)
    (κ : ∀ p, Kernel (Bool → ℕ → ActionSlot (Fin N)) (Y p))
    (read : (P → StateExperiment Ω N n T Λ J) → Read) :
    read e' ∈ identifiedSet C κ (familyLaw e κ) read :=
  ⟨_, ⟨closed, (recalibration_family e hO hY hOm hYm hOL hYL hOB hYB hOG hYG hm κ).1,
    (recalibration_family e hO hY hOm hYm hOL hYL hOB hYB hOG hYG hm κ).2⟩, rfl⟩
end Recalibration
end
end MindFormal.RevealedChoice
