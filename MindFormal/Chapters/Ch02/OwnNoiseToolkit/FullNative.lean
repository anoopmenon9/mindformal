import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedMatchedPair
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {EL EH : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- The complete held calculation and its source coefficient, full-bank
and first-search identifications. This contains conclusions, not assumed
native races or probability laws. -/
structure IntegratedSourceConclusion (P : IntegratedMatchedPair EL EH H) : Prop where
  reference : ReferenceConclusion P.family EL.ground.μ
  source_loads : ∀ ω,
    P.family.zL ω = assembledInputs EL.mind.drift (P.physical.inputL ω)
      (P.physical.pulseL ω) (P.physical.stateL ω) ∧
    P.family.zH ω = assembledInputs EL.mind.drift (P.physical.inputH ω)
      (P.physical.pulseH ω) (P.physical.stateH ω)
  comparison_loads : P.lowComparison.load = P.family.zL ∧
    P.highComparison.load = P.family.zH
  complete_banks : P.lowComparison.value = P.physical.values ∧
    P.highComparison.value = P.physical.values
  reference_searchL : ∀ ω
    (S : NativeSearch (P.physical.guardL ω) (P.physical.rawL ω) 0 (P.family.horizon ω)),
    S.event = (P.family.searchL ω).event
  reference_searchH : ∀ ω
    (S : NativeSearch (P.physical.guardH ω) (P.physical.rawH ω) 0 (P.family.horizon ω)),
    S.event = (P.family.searchH ω).event

/-- Literal original first-V event certificate, including binary
completion everywhere on the constructed event and both strip margins. -/
def IntegratedReadConclusion {E : StateExperiment Ω N n T Λ J}
    {B : IntegratedBox E H} {C : IntegratedPreparationComparison B}
    (R : IntegratedReadCertificate C) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1 - B.errorProbability ≤ E.ground.μ.real good ∧
    ∀ ω ∈ good,
      (∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go) ∨
        E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) ∧
      (R.ratio ω < R.cutoff ω - R.radius ω →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go)) ∧
      (R.cutoff ω + R.radius ω < R.ratio ω →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.stay))

/-- The original compact enclosure, every scalar innovation, activity
and complete-bank error, and native first V law hold on one event. -/
def IntegratedPathConclusion {E : StateExperiment Ω N n T Λ J}
    {B : IntegratedBox E H} {C : IntegratedPreparationComparison B}
    (R : IntegratedReadCertificate C) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1 - B.errorProbability ≤ E.ground.μ.real good ∧
    ∀ ω ∈ good,
      E.own.data.toPhysicalNoiseData.Good ω ∧ (H : WithTop ℝ≥0) < B.jointExit ω ∧
      (∀ t ∈ Icc (0 : ℝ) H,
        InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t) ∧
        (∀ c, |(E.supportHistory ω).driver t.toNNReal c| < B.allowance c) ∧
        (∀ i, |(E.supportHistory ω).x t i - C.reference ω i t| ≤ C.Ex) ∧
        (∀ i b a, |(E.supportHistory ω).v t i b a - C.value ω i b a| ≤ C.Ev)) ∧
      (∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go) ∨
        E.supportRecord H false 0 ω = (t, Sum.inl R.stay)) ∧
      (R.ratio ω < R.cutoff ω - R.radius ω →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.go)) ∧
      (R.cutoff ω + R.radius ω < R.ratio ω →
        ∃ t ∈ Icc (0 : ℝ) H, E.supportRecord H false 0 ω = (t, Sum.inl R.stay))

theorem integrated_path_conclusion {E : StateExperiment Ω N n T Λ J}
    {B : IntegratedBox E H} {C : IntegratedPreparationComparison B}
    (R : IntegratedReadCertificate C) (hH : H ≤ E.horizon)
    (targets : ∀ ω ∈ B.stream, 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : ∀ ω ∈ B.stream,
      R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H) :
    IntegratedPathConclusion R := by
  obtain ⟨good, hm, hs, hp, hg⟩ := B.event hH
  refine ⟨good, hm, hs, hp, fun ω hω ↦ ?_⟩
  have hgood := (hg ω hω).1
  have hbox := fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hnoise := fun t ht c ↦ (((hg ω hω).2.2 t ht).2 c).le
  refine ⟨hgood, (hg ω hω).2.1, ?_, ?_⟩
  · intro t ht
    exact ⟨hbox t ht, ((hg ω hω).2.2 t ht).2,
      C.activity_error hgood (hs hω) hbox hnoise ht,
      C.value_error hgood (hs hω) hbox hnoise ht⟩
  · exact R.native_on_barriers (hs hω) (R.barriers hgood (hs hω) hbox hnoise)
      (targets ω (hs hω)) (deadline ω (hs hω))

/-- The M8--M10 finite native conclusion, with every failed or omitted
trial retained in the original probability space. -/
structure IntegratedFiniteConclusion (P : IntegratedMatchedPair EL EH H) : Prop where
  source : IntegratedSourceConclusion P
  low_event : IntegratedReadConclusion P.lowRead
  high_event : IntegratedReadConclusion P.highRead
  low_path : IntegratedPathConclusion P.lowRead
  high_path : IntegratedPathConclusion P.highRead
  low_population : |P.pL - P.pL0| ≤ P.zetaL ∧
    1 - P.zetaL ≤ EL.ground.μ.real P.retainedL ∧
    |P.pL - P.pL0 * EL.ground.μ.real P.retainedL| ≤ P.zetaL
  high_population : |P.pH - P.pH0| ≤ P.zetaH ∧
    1 - P.zetaH ≤ EL.ground.μ.real P.retainedH ∧
    |P.pH - P.pH0 * EL.ground.μ.real P.retainedH| ≤ P.zetaH
  reference_gap : P.pL0 - P.pH0 = P.delta0
  lower_bound : P.delta0 - P.zetaL - P.zetaH ≤ P.pL - P.pH
  strict : P.pH < P.pL

namespace IntegratedMatchedPair
variable (P : IntegratedMatchedPair EL EH H)

theorem source_conclusion
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0) :
    IntegratedSourceConclusion P := by
  have := EL.ground.probability
  exact {
    reference := P.family.conclusion EL.ground.μ highMeas noLowAtom noHighAtom
    source_loads := fun ω ↦ ⟨P.physical.loadL ω, P.physical.loadH ω⟩
    comparison_loads := ⟨P.low_load, P.high_load⟩
    complete_banks := ⟨P.low_value, P.high_value⟩
    reference_searchL := P.physical.every_searchL
    reference_searchH := P.physical.every_searchH }

/-- Full source finite certificate. The switchable mass and every
allowance are computed quantities; the only strict surplus premise is M10. -/
theorem finite_conclusion
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (margin : 0 < P.delta0 - P.zetaL - P.zetaH) :
    IntegratedFiniteConclusion P := by
  have hp := P.population hL hH deadlineL deadlineH lowMeas highMeas
  have hg := P.strict_gap hL hH deadlineL deadlineH lowMeas highMeas noHighAtom margin
  exact {
    source := P.source_conclusion highMeas noLowAtom noHighAtom
    low_event := P.lowRead.native_event hL (fun ω _ ↦ P.low_targets_pos ω) deadlineL
    high_event := P.highRead.native_event hH (fun ω _ ↦ P.high_targets_pos ω) deadlineH
    low_path := integrated_path_conclusion P.lowRead hL (fun ω _ ↦ P.low_targets_pos ω) deadlineL
    high_path := integrated_path_conclusion P.highRead hH (fun ω _ ↦ P.high_targets_pos ω) deadlineH
    low_population := hp.1
    high_population := hp.2
    reference_gap := P.reference_gap highMeas noHighAtom
    lower_bound := hg.1
    strict := hg.2 }

end IntegratedMatchedPair
end
end MindFormal.MatchedSaving
