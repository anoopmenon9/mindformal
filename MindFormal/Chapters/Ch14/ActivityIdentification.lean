import MindFormal.Chapters.Ch14.ProtocolTransports
set_option linter.style.header false

namespace MindFormal.RevealedChoice
noncomputable section
open MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J P : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The scalar image stays in the class of all coherent admitted families.
The experiment constructor proves admission, including both live writers. -/
theorem scalar_all_families (e : P → StateExperiment Ω N n T Λ J)
    (hm : sameMind e) (a : ℝ) (ha : 0 < a) :
    sameMind (fun p ↦ UnitTransport.experiment (e p) a ha) ∧
    (∀ p, 0 < (UnitTransport.experiment (e p) a ha).mind.β ∧
      (UnitTransport.experiment (e p) a ha).mind.β < 1 ∧
      (∀ b, 0 < (UnitTransport.experiment (e p) a ha).mind.η b) ∧
      ∀ z, 0 ≤ z → 0 < (UnitTransport.experiment (e p) a ha).mind.gain z) := by
  refine ⟨fun p q ↦ congrArg (fun I ↦ UnitTransport.rescale I a ha) (hm p q), ?_⟩
  intro p
  exact ⟨(UnitTransport.experiment (e p) a ha).admission.binding_positive,
    (UnitTransport.experiment (e p) a ha).admission.binding_lt_one,
    (UnitTransport.experiment (e p) a ha).admission.learning_positive,
    (UnitTransport.experiment (e p) a ha).admission.gain_positive⟩

/-- Even the joint full-path/two-clock law family cannot recover the pool
scale on all coherent admitted experiments. The dependent pair retains each
protocol's horizon, so no common-horizon or constant-loading hold is imposed. -/
theorem joint_scale_not_recovered (e : P → StateExperiment Ω N n T Λ J)
    (hm : sameMind e) (p₀ : P) :
    ¬ ∃ recover : (P → Σ H : ℝ≥0,
        Measure ((HorizonTime (H : ℝ) → Fin N → ℝ) ×
          (Bool → ℕ → ActionSlot (Fin N)))) → ℝ,
      ∀ f : P → StateExperiment Ω N n T Λ J, sameMind f →
        recover (fun p ↦ ⟨(f p).horizon, activityRecordLaw (f p)⟩) =
          (f p₀).mind.activity.σ := by
  rintro ⟨recover, hr⟩
  let f := fun p ↦ UnitTransport.experiment (e p) 2 (by norm_num)
  have hf : sameMind f := (scalar_all_families e hm 2 (by norm_num)).1
  have hl : (fun p ↦ (⟨(f p).horizon, activityRecordLaw (f p)⟩ :
      Σ H : ℝ≥0, Measure ((HorizonTime (H : ℝ) → Fin N → ℝ) ×
        (Bool → ℕ → ActionSlot (Fin N))))) =
      (fun p ↦ ⟨(e p).horizon, activityRecordLaw (e p)⟩) := by
    funext p
    exact congrArg (Sigma.mk (e p).horizon)
      (UnitTransport.activity_record_law (e p) 2 (by norm_num))
  have heq := hr f hf
  rw [hl, hr e hm] at heq
  change (e p₀).mind.activity.σ = 2 * (e p₀).mind.activity.σ at heq
  linarith [(e p₀).mind.activity.σ_pos]
end
end MindFormal.RevealedChoice
