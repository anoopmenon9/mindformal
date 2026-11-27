import MindFormal.Chapters.Ch15.RedundantPrice.Reference
import MindFormal.Chapters.Ch15.RedundantPrice.Transfer
import MindFormal.Example.RedundantPrice.Completion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The informational benchmark fixes the probability measure, available actions
and every payoff. The physical counterpair below has different input carriers. -/
def InformationOutcome {Ω Z Y Action : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Ω) (record : Ω → Z) (copy : Z → Y)
    (A : Set Action) (payoff : Action → Ω → ℝ) : Prop :=
  (inferInstance : MeasurableSpace (Z × Y)).comap (fun ω ↦ (record ω,copy (record ω)))=
    (inferInstance : MeasurableSpace Z).comap record ∧
  ∀ ω a,a ∈ A →
    (∀ b ∈ A,μ[payoff b | (inferInstance : MeasurableSpace Z).comap record] ω ≤
      μ[payoff a | (inferInstance : MeasurableSpace Z).comap record] ω) →
    (∀ b ∈ A,μ[payoff a | (inferInstance : MeasurableSpace Z).comap record] ω ≤
      μ[payoff b | (inferInstance : MeasurableSpace Z).comap record] ω → b=a) →
    ∃! b,b ∈ A ∧ ∀ c ∈ A,
      μ[payoff c | (inferInstance : MeasurableSpace (Z × Y)).comap
        (fun η ↦ (record η,copy (record η)))] ω ≤
      μ[payoff b | (inferInstance : MeasurableSpace (Z × Y)).comap
        (fun η ↦ (record η,copy (record η)))] ω

theorem information_outcome {Ω Z Y Action : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Ω) (record : Ω → Z) (copy : Z → Y) (hc : Measurable copy)
    (A : Set Action) (payoff : Action → Ω → ℝ) : InformationOutcome μ record copy A payoff :=
  ⟨information_eq record copy hc,fixed_conditional_optimum μ record copy hc A payoff⟩

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- The complete conditional algebra and its bridge from the verified I--III/D4
reference; endpoint affine values va/vr may be any actual finite-bank read. -/
def LoadOutcome (R : LearningReference d H) : Prop := ExactLoad ∧
  ∀ (a r : Fin N) (t0 t zA zR P g va vr : ℝ),0 ≤ t0 → t0 ≤ t → t ≤ H →
    (∀ s ∈ Ioc t0 t,R.target a s=max (zA/P-g) 0) →
    (∀ s ∈ Ioc t0 t,R.target r s=max (zR/P-g) 0) →
    (mindActivity (R.path.IccExtend H.coe_nonneg t) a+va)-
      (mindActivity (R.path.IccExtend H.coe_nonneg t) r+vr)=
    displayContrast d.activity.ν (t-t0)
      (mindActivity (R.path.IccExtend H.coe_nonneg t0) a)
      (mindActivity (R.path.IccExtend H.coe_nonneg t0) r) zA zR P g (va-vr)

theorem load_outcome (R : LearningReference d H) : LoadOutcome R :=
  ⟨exact_load,verified_display R⟩

/-- The cue's complete entering term, actual positive part and both D7 endpoint
branches. Independent native cue-error transfer is included in PathTransfer. -/
def AwarenessOutcome (R : LearningReference d H) : Prop := ExactAwareness ∧
  ∀ (cue : Fin N) (t0 t z P0 L g α : ℝ),0 ≤ t0 → t0 ≤ t → t ≤ H →
    (∀ s ∈ Ioc t0 t,R.target cue s=max (z/(P0+L)-g) 0) →
    let endpoint := Real.exp (-d.activity.ν*(t-t0))*
      mindActivity (R.path.IccExtend H.coe_nonneg t0) cue+
      (1-Real.exp (-d.activity.ν*(t-t0)))*max (z/(P0+L)-g) 0
    mindActivity (R.path.IccExtend H.coe_nonneg t) cue=endpoint ∧
    (α ≤ mindActivity (R.path.IccExtend H.coe_nonneg t) cue ↔ α ≤ endpoint) ∧
    (mindActivity (R.path.IccExtend H.coe_nonneg t) cue < α ↔ endpoint < α)

theorem awareness_outcome (R : LearningReference d H) : AwarenessOutcome R := by
  refine ⟨exact_awareness,?_⟩
  intro cue t0 t z P0 L g α h0 ht hH hc
  have he := verified_held R cue t0 t _ h0 ht hH hc
  dsimp only [held] at he
  exact ⟨he,by rw [he],by rw [he]⟩

end
end MindFormal.RedundantPrice
