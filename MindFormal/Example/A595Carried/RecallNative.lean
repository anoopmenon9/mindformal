import MindFormal.Example.A595Carried.RecallProbability
import MindFormal.Run.A595Carried.FirstReturn

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Recall
noncomputable section
open Set MeasureTheory PageFamily
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω (Coord 3))
  (hB : CompletedEquationGround B) (high : Bool)

theorem native_focus (ω : Ω) {t : ℝ} (ht : t ∈ Icc (0:ℝ) horizon) :
    ((experiment B hB high).supportHistory ω).pulse t=heldMode (some 2) := by
  apply first_focus _ horizon 2 (initial_events B hB high ω horizon horizon.coe_nonneg true) ht
  change t < (1:ℝ)
  exact ht.2.trans_lt (by norm_num [horizon])

/-- The delivered post-act stream is proved from the run's own initial V
event and refractory record, on the same paths used for the recall estimate. -/
theorem returned_input : ∀ᵐ ω ∂B.μ,∀ t ∈ Ioc (0:ℝ) horizon,
    ((experiment B hB high).supportHistory ω).input t=![1,0,1] := by
  filter_upwards [physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with ω hg t ht
  let D := (experiment B hB high).supportHistory ω
  have he := entered_input parameters B hB horizon (world B) (preparation high) ω hg horizon t
    ⟨ht.1.le,ht.2⟩
  change D.input t=returned (actionPast t ((D.toFinite horizon).coupledHistory false).val) at he
  rw [he,finite_history_native,past_firstRecord _ 2
    (initial_events B hB high ω horizon horizon.coe_nonneg false) ht.1
    (show t≤D.pause false from ht.2.trans (by change (horizon:ℝ)≤1; norm_num [horizon]))]
  norm_num [returned,firstRecord]

theorem one_entering_relation : initial true (.inl (1,0))=4 ∧
    initial false (.inl (1,0))=0 ∧ ∀ c : Coord 3,c≠.inl (1,0) →
      initial true c=initial false c := by
  refine ⟨by norm_num [initial],by norm_num [initial],?_⟩
  intro c hc
  rcases c with ⟨i,j⟩ | (i | (v | r))
  · by_cases hi : i=1
    · subst i
      have hj : j≠0 := by intro hj; subst j; exact hc rfl
      simp [initial,hj]
    · simp [initial,hi]
  all_goals rfl

theorem original_drivers : ∀ᵐ ω ∂B.μ,∀ t ≤ horizon,∀ c : Coord 3,
    ((experiment B hB high).supportHistory ω).driver t c=
      ∑ j,matrix parameters.s c j*B.brownian j t ω := by
  filter_upwards [(experiment B hB high).ownPath_constant (constantNoise parameters),
    physicalBrownian_good_ae (experiment B hB high).own.data.toPhysicalNoiseData]
    with ω hn hg t ht c
  rw [(experiment B hB high).own_driver_eq hg,hn t ht]
  rfl

end
end MindFormal.A595Carried.Recall
