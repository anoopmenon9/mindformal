import MindFormal.Example.A640Arithmetic.HistoryStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Exact reuse of MT18.1's complete 111-unit, 88-source bill. This pays
teaching, preparation, query and native returns on one original noise path. -/
theorem driver_event {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (taught : Bool) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-fullFailure 8 ≤ B.μ.real good ∧
      ∀ z∈good,(experiment B hB taught).own.data.toPhysicalNoiseData.Good z ∧
        ∀ t∈Icc (0:ℝ) 111,∀ c,|((experiment B hB taught).supportHistory z).driver t.toNNReal c| < tiny := by
  let E := experiment B hB taught
  obtain ⟨good,hgm,hgp,hg⟩ := constant_event E (H:=horizon)
    (by norm_num [E,experiment,A595Carried.episodeExperiment,calendar,A595Carried.EpisodeCalendar.boundary,horizon])
    (by norm_num [horizon]) (by norm_num [horizon]) (by
      intro z c
      change ∑ j,(sourceMind.amplitude z c j)^2 ≤ (innovationLoading c)^2
      rcases c with c | (c | (c | c))
      · exact table_amplitude links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
          (fun i ↦ i==3 || i==4) source_admissible z (.inl c)
      · exact table_amplitude links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
          (fun i ↦ i==3 || i==4) source_admissible z (.inr (.inl c))
      · exact table_amplitude links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
          (fun i ↦ i==3 || i==4) source_admissible z (.inr (.inr (.inl c)))
      · simp [sourceMind,TaskPreparations.mind,RationalMind.toInstance,sourceData,
          TaskPreparations.data,innovationLoading])
  refine ⟨good,hgm,hgp,fun z hz ↦ ⟨(hg z hz).1,?_⟩⟩
  intro t ht c
  exact (hg z hz).2 t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) c

end
end MindFormal.A640Arithmetic.History
