import MindFormal.Example.A630TwoRaces.AttentionEffect
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- 03.20.2. P: the complete fixed positive-writer TR1.19 experiments,
with the same start, receipt and original Brownian rows; only the native
attention bar is raised to suppress focus in the second. H: any original
Brownian filtration with the standard completed initial sigma field.
C: on a measurable event of positive mass at least 1-72 exp(-5000), the
first native focus precedes the first act on L, whereas the second mind
has no focus by one and acts first on H. All moving read and writer
errors are proved internally. This constant-noise existential witness is
not an assertion that every attention change reverses an act. -/
@[clause "03.20" 2]
theorem result_03_20_2_L633 :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * racePrice ≤ μ.real good ∧
      0 < μ.real good ∧ ∀ ω ∈ good, ∃ F T Q,
      0 < F ∧ F < T ∧ T ≤ 1 ∧ 0 < Q ∧ Q ≤ 1 ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () true rfl).event =
        some (F, 1) ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () false rfl).event =
        some (T, 1) ∧
      (firstSearch (raceSuppressed hB hnull).observed 1 ω () false rfl).event =
        some (Q, 0) ∧
      (1 : WithTop ℝ≥0) < firstQualification (raceSuppressed hB hnull).observed () true ω ∧
      raceUtility ((raceOriginal hB hnull false).observed.path () T.toNNReal ω) 1 <
        raceUtility ((raceSuppressed hB hnull).observed.path () Q.toNNReal ω) 0 :=
  race_attention_effect hB hnull

/-- 03.20.3. P: the unmodified fixed admitted TR1.19 mind and its two
causal receipt continuations from the identical full state and current
input. H: only the original Brownian and completion data.
C: neither the first-label probability nor race-order probability can be
universally evaluated from that snapshot. The fixed instance determines
all thresholds, current targets and scores from these data. The future
received stream is the omitted argument; no inability to solve a fully
specified stochastic instance is asserted. -/
@[clause "03.20" 3]
theorem result_03_20_3_L633 :
    (¬ ∃ evaluate : (MindState (Fin 3) 2 Unit Unit × (Fin 3 → ℝ)) → ℝ,
      ∀ switched, evaluate (raceSnapshot switched) =
        μ.real (raceOriginalHead hB hnull switched)) ∧
    (¬ ∃ evaluate : (MindState (Fin 3) 2 Unit Unit × (Fin 3 → ℝ)) → ℝ,
      ∀ switched, evaluate (raceSnapshot switched) =
        μ.real (raceOriginalOrder hB hnull switched)) :=
  race_no_snapshot_evaluation hB hnull

/-- 03.20.23. P: the two complete, unmodified TR1.19 continuations,
with all positive writers, distinct rates, complete delivery and gain.
H: any original Brownian filtration with completed initial sigma field.
C: the admitted instance and start are the same, receipts agree through
1/100, and both the first-H-act and act-first probabilities differ by at
least 1-72 exp(-5000)>0. Thus even the full current state cannot determine
these probabilities without the future received-stream distribution. -/
@[clause "03.20" 23]
theorem result_03_20_23_L633 :
    InstanceAdmission (raceMind (raceSmall : ℝ) 100 (21 / 20)) ∧
    (raceOriginal hB hnull true).observed.member () =
      (raceOriginal hB hnull false).observed.member () ∧
    (∀ switched, (racePrepared
      (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
      (by norm_num : (0 : ℝ) < 100) (21 / 20) switched).start = raceInitial) ∧
    (∀ t : ℝ≥0, (t : ℝ) ≤ 1 / 100 → raceInput true t = raceInput false t) ∧
    raceSnapshot true = raceSnapshot false ∧
    μ.real (raceOriginalHead hB hnull false) ≤ racePrice ∧
    1 - racePrice ≤ μ.real (raceOriginalHead hB hnull true) ∧
    μ.real (raceOriginalOrder hB hnull false) ≤ racePrice ∧
    1 - racePrice ≤ μ.real (raceOriginalOrder hB hnull true) ∧
    1 - 2 * racePrice ≤ μ.real (raceOriginalHead hB hnull true) -
      μ.real (raceOriginalHead hB hnull false) ∧
    1 - 2 * racePrice ≤ μ.real (raceOriginalOrder hB hnull true) -
      μ.real (raceOriginalOrder hB hnull false) ∧ 0 < 1 - 2 * racePrice := by
  exact ⟨raceMind_admitted (by norm_num [raceSmall]) (by norm_num),rfl,
    fun _ ↦ rfl,raceInput_same,race_snapshot_same,race_stream_probabilities hB hnull⟩

/-- 03.20.13. P: the complete positive-writer TR1.19 variant with drive
10 q and the printed attention bar; the actual values, relations, traces,
normalization and native clocks all move. H: any original Brownian
filtration and completed initial sigma field.
C: a measurable event of mass at least 1-36 exp(-5000) has native focus on
L before a native first act on H. Baseline H has the larger target, but
through the live pulse L has the larger actual target. Its accumulated
activity and qualification advantage therefore prevents target-order
reversal from implying a first-action reversal. -/
@[clause "03.20" 13]
theorem result_03_20_13_L633 :
    InstanceAdmission (raceMind (raceSmall : ℝ) 10 (1 + 297 / 1990)) ∧
    raceTargets 1 < raceTargets 0 ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - racePrice ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ G : RacePath hB hnull
        (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
        (by norm_num : (0 : ℝ) < 10) (by norm_num) (1 + 297 / 1990) false ω,
      ∃ F T, Real.log (1989 / 1000) < F ∧ F ≤ Real.log (1991 / 1000) ∧
        Real.log (1991 / 1000) < T ∧ T ≤ Real.log (21 / 10) ∧
        (firstSearch (raceExperiment hB hnull
          (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
          (by norm_num : (0 : ℝ) < 10) (1 + 297 / 1990) false).observed
          1 ω () true rfl).event = some (F, 1) ∧
        (firstSearch (raceExperiment hB hnull
          (by norm_num [raceSmall] : (0 : ℝ) < (raceSmall : ℝ))
          (by norm_num : (0 : ℝ) < 10) (1 + 297 / 1990) false).observed
          1 ω () false rfl).event = some (T, 0) ∧
        ∀ s ∈ Icc F T, G.realization.path.target 0 s < G.realization.path.target 1 s := by
  refine ⟨raceMind_admitted (by norm_num [raceSmall]) (by norm_num),
    by norm_num [raceTargets],?_⟩
  obtain ⟨good,hm,hp,hg⟩ := race_good hB hnull
    (by norm_num : (0 : ℝ) < 10) (by norm_num) (1 + 297 / 1990) false
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  let G := Classical.choice (hg ω hω)
  obtain ⟨F,T,hFL,hFU,hTL,hTU,hfocus,hact⟩ := race_weak_native G
  refine ⟨G,F,T,hFL,hFU,hTL,hTU,hfocus,hact,?_⟩
  intro s hs
  exact race_weak_target_reversal hB hnull G
    ((Real.log_pos (by norm_num : (1 : ℝ) < 1989 / 1000)).trans hFL) hfocus
    ⟨hs.1,hs.2.trans (hTU.trans
      (log_le_one_of_le_nine_fourths (by norm_num) (by norm_num)))⟩

/-- 03.20.27. P: the same complete attention comparison as 03.20.2,
with independently declared weights (1,-1) or (-1,1). H: only the original
Brownian and completion data. C: on the same positive-probability event,
native attention changes H to L; the total weighted value at the actual
winning acts strictly falls for the first declared weights and rises for
the second. Hence the class gives no universal direction of attention's
total effect on a later winner. The read weights are fixed before either
run, and all utility comparisons use the moving value banks. -/
@[clause "03.20" 27]
theorem result_03_20_27_L633 :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * racePrice ≤ μ.real good ∧
      0 < μ.real good ∧ ∀ ω ∈ good, ∃ F T Q,
      0 < F ∧ F < T ∧ T ≤ 1 ∧ 0 < Q ∧ Q ≤ 1 ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () true rfl).event =
        some (F, 1) ∧
      (firstSearch (raceOriginal hB hnull false).observed 1 ω () false rfl).event =
        some (T, 1) ∧
      (firstSearch (raceSuppressed hB hnull).observed 1 ω () false rfl).event =
        some (Q, 0) ∧
      (1 : WithTop ℝ≥0) < firstQualification (raceSuppressed hB hnull).observed () true ω ∧
      raceUtility ((raceOriginal hB hnull false).observed.path () T.toNNReal ω) 1 <
        raceUtility ((raceSuppressed hB hnull).observed.path () Q.toNNReal ω) 0 ∧
      -raceUtility ((raceSuppressed hB hnull).observed.path () Q.toNNReal ω) 0 <
        -raceUtility ((raceOriginal hB hnull false).observed.path () T.toNNReal ω) 1 := by
  obtain ⟨good,hm,hp,hpos,hg⟩ := race_attention_effect hB hnull
  refine ⟨good,hm,hp,hpos,?_⟩
  intro ω hω
  obtain ⟨F,T,Q,hF,hFT,hT,hQ,hQ1,hfocus,hact,hquiet,hq,hU⟩ := hg ω hω
  exact ⟨F,T,Q,hF,hFT,hT,hQ,hQ1,hfocus,hact,hquiet,hq,hU,by linarith⟩

end
end MindFormal.A630TwoRaces
