import MindFormal.Example.CompanionNativeSupport.ReleaseClocks
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory A705SupportPrograms
open A617PaperConsumers.Formation (Billed billedRow)
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Inclusive continuous-record read at this copy's actual first release. -/
def ownReleaseQuery (R : PhysicalGlobalData 6 2 Unit Unit) (c : Bool) : Prop :=
  ∃ t i, ((R.native horizon c).search 0).event = some (t,i) ∧
    ∃ s j, ((R.native horizon c).search 1).event = some (s,j) ∧ s ≤ t+1/5

variable {Ω : Type*} [MeasurableSpace Ω]

theorem original_native_events (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) (hg : (experiment B hB).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
      |((experiment B hB).supportHistory ω).driver t.toNNReal (billedRow d)| ≤ radius)
    (c : Bool) :
    ∃ t, 0 < t ∧ t ≤ 1/100 ∧
      ((((experiment B hB).supportHistory ω).native horizon c).search 0).event = some (t,2) ∧
      ((((experiment B hB).supportHistory ω).native horizon c).search 1).event =
        some (t+1/5,2) ∧
      ∀ k, 2 ≤ k →
        ((((experiment B hB).supportHistory ω).native horizon c).search k).event = none := by
  let R := (experiment B hB).supportHistory ω
  apply cue_two_native_events R rfl ?_ rfl ?_ hn ?_ c
  · rw [physicalGlobal_state_zero]
    rfl
  · intro t _
    simp only [PhysicalGlobalData.input]
    simp only [R,PhysicalNoiseData.globalData,hg,ite_true]
    rfl
  · intro b
    change (Shared.mind Shared.amplitude).pause b = 1/5
    cases b <;> norm_num [Shared.mind,Shared.base,A617PaperConsumers.Formation.base,
      RationalMind.toInstance]

/-- On the actual original innovation tube each copy sees its second
event at its own inclusive first release, in both races. -/
theorem native_pair_own_release
    (B₀ B₁ : EquationGround Ω Coord) (h₀ : CompletedEquationGround B₀)
    (h₁ : CompletedEquationGround B₁) (hμ : B₁.μ = B₀.μ) :
    ∃ E : Set Ω, MeasurableSet E ∧ B₀.μ.real Eᶜ ≤ 567 / 10 ^ 6 ∧
      ∀ ω ∈ E, ∀ c : Bool,
        ownReleaseQuery ((experiment B₀ h₀).supportHistory ω) c ∧
        ownReleaseQuery ((experiment B₁ h₁).supportHistory ω) c := by
  obtain ⟨E,hm,hp,he⟩ := native_pair_escape B₀ B₁ h₀ h₁ hμ
  refine ⟨E,hm,hp,fun ω hω c ↦ ?_⟩
  have hn := he ω hω
  obtain ⟨t,_,_,ht,ht',_⟩ := original_native_events B₀ h₀ ω hn.1
    (fun s hs d ↦ (hn.2.2 s hs d).1) c
  obtain ⟨s,_,_,hs,hs',_⟩ := original_native_events B₁ h₁ ω hn.2.1
    (fun s hs d ↦ (hn.2.2 s hs d).2) c
  exact ⟨⟨t,2,ht,t+1/5,2,ht',le_rfl⟩,⟨s,2,hs,s+1/5,2,hs',le_rfl⟩⟩

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
