import MindFormal.Chapters.Ch19.DoseLimits
import MindFormal.Tools.DampedVector
import MindFormal.Run.ProjectedHistory
import MindFormal.Run.OwnLinearNoise
import MindFormal.Chapters.Ch19.SilentTwin
import MindFormal.Chapters.Ch19.SilentExample
import MindFormal.Chapters.Ch19.ProjectedGroupProbe
import MindFormal.Chapters.Ch19.ProjectedGroup
import MindFormal.Chapters.Ch19.ProbeResidence
import MindFormal.Chapters.Ch19.ProbeLearning
import MindFormal.Chapters.Ch19.ProbeComparison
import MindFormal.Chapters.Ch19.ProbeCertificate
import MindFormal.Chapters.Ch19.Probe
import MindFormal.Chapters.Ch19.MeaningTimes
import MindFormal.Chapters.Ch19.MeaningProbability
import MindFormal.Chapters.Ch19.MeaningMeasurements
import MindFormal.Chapters.Ch19.MeaningGroup
import MindFormal.Chapters.Ch19.MeaningCertificate
import MindFormal.Chapters.Ch19.Meaning
import MindFormal.Tools.AwareSets
import MindFormal.Chapters.Ch19.GroupAware
import MindFormal.Chapters.Ch19.Directions
import MindFormal.Chapters.Ch19.Aware
import MindFormal.Chapters.Ch18.SameObject
import MindFormal.Chapters.Ch18.NoiseBudget
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Chapters.Ch12.Stationary
import MindFormal.Chapters.Ch12.Contrasts
import MindFormal.Chapters.Ch07.CoupledRecall
import MindTag
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 19: L33 restatements of existing proofs. Clause tags await the independent read. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `t`, `ht`. Existing source:
Awareness.aware_sign_set_own_floor_corner. -/
@[clause "23.6" 1]
theorem result_23_6_aware_sign_set_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (ht : OfNat.ofNat 0 ≤ t) :
    E.aware ω t bar = {i : Fin N | OfNat.ofNat 0 ≤ MindFormal.Awareness.margin E ω bar t i} :=
  @MindFormal.Awareness.aware_sign_set_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `bar`, `hbar`, `i`. Existing source:
Awareness.positive_bar_support. -/
@[clause "23.6" 2]
theorem result_23_6_positive_bar_support
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t bar : ℝ) (hbar : OfNat.ofNat 0 < bar) (i : Fin N) :
    bar ≤ (E.supportHistory ω).target i t ↔
        (E.supportHistory ω).J t i ≥ ((E.supportHistory ω).data.activity.g + bar) * E.supportPool ω t :=
  @MindFormal.Awareness.positive_bar_support Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t bar hbar i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`. Existing source: Awareness.zero_bar. -/
@[clause "23.6" 3]
theorem result_23_6_zero_bar
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    E.aware ω t (OfNat.ofNat 0) = Set.univ :=
  @MindFormal.Awareness.zero_bar Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `a`, `b`, `hab`. Existing source:
Awareness.bar_antitone. -/
@[clause "23.6" 4]
theorem result_23_6_bar_antitone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    E.aware ω t b ⊆ E.aware ω t a :=
  @MindFormal.Awareness.bar_antitone Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t a b hab

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `bar`, `hbar`, `S`, `hs`. Existing source:
Awareness.target_budget_own_floor_corner. -/
@[clause "23.6" 5]
theorem result_23_6_target_budget_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t bar : ℝ) (hbar : OfNat.ofNat 0 < bar) (S : Finset (Fin N))
      (hs : ∀ i ∈ S, bar ≤ (E.supportHistory ω).target i t) :
    S.card.cast * (bar + (E.supportHistory ω).data.activity.g) < OfNat.ofNat 1 :=
  @MindFormal.Awareness.target_budget_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t bar hbar S hs

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `i`, `a`, `b`, `ha`, `hab`. Existing source:
Awareness.residence_minimum_own_floor_corner. -/
@[clause "23.6" 6]
theorem result_23_6_residence_minimum_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar : ℝ) (i : Fin N) {a b : ℝ} (ha : OfNat.ofNat 0 ≤ a)
      (hab : a ≤ b) :
    ∃ u ∈ Set.Icc a b,
        (∀ t ∈ Set.Icc a b, MindFormal.Awareness.margin E ω bar u i ≤ MindFormal.Awareness.margin E ω bar t i) ∧
          ((∀ t ∈ Set.Icc a b, i ∈ E.aware ω t bar) ↔ OfNat.ofNat 0 ≤ MindFormal.Awareness.margin E ω bar u i) :=
  @MindFormal.Awareness.residence_minimum_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar i a b ha hab

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `E'`, `ω`, `bar`, `t`, `ht`, `i`. Existing source:
Awareness.entry_between_continuations_own_floor_corner. -/
@[clause "23.6" 7]
theorem result_23_6_entry_between_continuations_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E E' : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i : Fin N) :
    i ∉ E.aware ω t bar ∧ i ∈ E'.aware ω t bar ↔
        MindFormal.Awareness.margin E ω bar t i < OfNat.ofNat 0 ∧ OfNat.ofNat 0 ≤ MindFormal.Awareness.margin E' ω bar t i :=
  @MindFormal.Awareness.entry_between_continuations_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E E' ω bar t ht i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `E'`, `ω`, `bar`, `t`, `ht`, `i`. Existing source:
Awareness.changed_membership_own_floor_corner. -/
@[clause "23.6" 8]
theorem result_23_6_changed_membership_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E E' : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i : Fin N) :
    (i ∉ E.aware ω t bar ∧ i ∈ E'.aware ω t bar ↔
          MindFormal.Awareness.margin E ω bar t i < OfNat.ofNat 0 ∧
            OfNat.ofNat 0 ≤ MindFormal.Awareness.margin E' ω bar t i) ∧
        (i ∈ E.aware ω t bar ∧ i ∉ E'.aware ω t bar ↔
          MindFormal.Awareness.margin E' ω bar t i < OfNat.ofNat 0 ∧
            OfNat.ofNat 0 ≤ MindFormal.Awareness.margin E ω bar t i) :=
  @MindFormal.Awareness.changed_membership_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E E' ω bar t ht i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `share`, `share'`, `g`. Existing source:
Awareness.clipped_increase_iff. -/
@[clause "23.6" 9]
theorem result_23_6_clipped_increase_iff
    (share share' g : ℝ) :
    Max.max (share - g) (OfNat.ofNat 0) < Max.max (share' - g) (OfNat.ofNat 0) ↔ share < share' ∧ g < share' :=
  @MindFormal.Awareness.clipped_increase_iff share share' g

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `J`, `P`, `dJ`, `dP`, `hP`, `hP'`. Existing
source: Awareness.share_increase_iff. -/
@[clause "23.6" 10]
theorem result_23_6_share_increase_iff
    {J P dJ dP : ℝ} (hP : OfNat.ofNat 0 < P) (hP' : OfNat.ofNat 0 < P + dP) :
    J / P < (J + dJ) / (P + dP) ↔ J * dP < P * dJ :=
  @MindFormal.Awareness.share_increase_iff J P dJ dP hP hP'

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `C`, `_inst`, `σ`, `g`, `bar`, `J`, `J'`, `i`.
Existing source: Awareness.excess_change. -/
@[clause "23.6" 11]
theorem result_23_6_excess_change
    {C : Type u_1} [_inst : Fintype C] (σ g bar : ℝ) (J J' : C → ℝ) (i : C) :
    MindFormal.SupportRead.excess σ g J' bar i - MindFormal.SupportRead.excess σ g J bar i =
        J' i - J i - (g + bar) * (MindFormal.pool σ J' - MindFormal.pool σ J) :=
  @MindFormal.Awareness.excess_change C _inst σ g bar J J' i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `s`, `t`, `i`. Existing source:
Awareness.target_direction_own_floor_corner. -/
@[clause "23.6" 12]
theorem result_23_6_target_direction_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (s t : ℝ) (i : Fin N) :
    (E.supportHistory ω).target i s < (E.supportHistory ω).target i t ↔
        (E.supportHistory ω).J s i / E.supportPool ω s < (E.supportHistory ω).J t i / E.supportPool ω t ∧
          (E.supportHistory ω).data.activity.g < (E.supportHistory ω).J t i / E.supportPool ω t :=
  @MindFormal.Awareness.target_direction_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω s t i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `i`. Existing source: Transactions.structural_support_own. -/
@[clause "23.6" 13]
theorem result_23_6_structural_support_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (i : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ∑ j : Fin N,
          G.x t j * MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) =
        MindFormal.currentGain G.data (G.input t) (DFunLike.coe G.state t) *
          ((OfNat.ofNat 1 - G.data.β) * (G.e t i - ∑ l : Fin N, G.W t i l * G.x t l) * ∑ j : Fin N, G.p t j * G.x t j +
            G.data.β * G.x t i * (∑ j : Fin N, G.p t j * G.x t j - ∑ j : Fin N, G.W t i j * G.x t j)) :=
  @MindFormal.Transactions.structural_support_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `z`, `z'`, `other`, `g`, `hz`, `hother`,
`increase`, `active`. Existing source: FourReads.own_support_strict. -/
@[clause "23.6" 14]
theorem result_23_6_own_support_strict
    {z z' other g : ℝ} (hz : OfNat.ofNat 0 ≤ z)
      (hother : OfNat.ofNat 0 < other) (increase : z < z') (active : g < z / (z + other)) :
    Max.max (z / (z + other) - g) (OfNat.ofNat 0) < Max.max (z' / (z' + other) - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.own_support_strict z z' other g hz hother increase active

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `z`, `P`, `P'`, `g`, `hz`, `hP`, `increase`.
Existing source: FourReads.other_support_antitone. -/
@[clause "23.6" 15]
theorem result_23_6_other_support_antitone
    {z P P' g : ℝ} (hz : OfNat.ofNat 0 ≤ z) (hP : OfNat.ofNat 0 < P)
      (increase : P ≤ P') :
    Max.max (z / P' - g) (OfNat.ofNat 0) ≤ Max.max (z / P - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.other_support_antitone z P P' g hz hP increase

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `z`, `P`, `P'`, `g`, `hz`, `hP`, `increase`,
`active`. Existing source: FourReads.floor_support_strict. -/
@[clause "23.6" 16]
theorem result_23_6_floor_support_strict
    {z P P' g : ℝ} (hz : OfNat.ofNat 0 < z) (hP : OfNat.ofNat 0 < P)
      (increase : P < P') (active : g < z / P') :
    Max.max (z / P' - g) (OfNat.ofNat 0) < Max.max (z / P - g) (OfNat.ofNat 0) :=
  @MindFormal.FourReads.floor_support_strict z P P' g hz hP increase active

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `arrive`, `depart`, `hne`, `harrive`, `hdepart`. Existing
source: Transactions.pulse_handoff_own. -/
@[clause "23.6" 17]
theorem result_23_6_pulse_handoff_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : NNReal) (arrive depart : Fin N) (hne : arrive ≠ depart)
      (harrive : (E.supportHistory ω).pulse t.toReal arrive = OfNat.ofNat 0)
      (hdepart : (E.supportHistory ω).pulse t.toReal depart = OfNat.ofNat 1) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have q' : (a : Fin N) → ℝ :=
        Function.update (Function.update (G.pulse t.toReal) depart (OfNat.ofNat 0)) arrive (OfNat.ofNat 1);
      have z : (i : Fin N) → ℝ := G.J t.toReal;
      have z' : (i : Fin N) → ℝ := MindFormal.assembledInputs G.data (G.input t.toReal) q' (DFunLike.coe G.state t.toReal);
      z arrive / MindFormal.pool G.data.activity.σ z ≤ z' arrive / MindFormal.pool G.data.activity.σ z' ∧
        z' depart / MindFormal.pool G.data.activity.σ z' ≤ z depart / MindFormal.pool G.data.activity.σ z ∧
          ∀ (j : Fin N),
            j ≠ arrive →
              j ≠ depart →
                z' j / MindFormal.pool G.data.activity.σ z' - z j / MindFormal.pool G.data.activity.σ z =
                  -(z j * (MindFormal.pool G.data.activity.σ z' - MindFormal.pool G.data.activity.σ z)) /
                    (MindFormal.pool G.data.activity.σ z * MindFormal.pool G.data.activity.σ z') :=
  @MindFormal.Transactions.pulse_handoff_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t arrive depart hne harrive hdepart

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `u'`, `i`, `b`, `a`. Existing source:
Transactions.delivery_contribution_own. -/
@[clause "23.6" 18]
theorem result_23_6_delivery_contribution_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (u' : Fin N → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      MindFormal.assembledDrift G.data u' (G.pulse t) (DFunLike.coe G.state t) (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
            (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) =
        G.p t i * G.data.η b *
          (G.data.response
              (fun (b' : Fin n) =>
                MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a b' +
                  (G.data.reward u' b' - G.data.reward (G.input t) b'))
              b -
            G.data.response (MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a) b) :=
  @MindFormal.Transactions.delivery_contribution_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t u' i b a

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate.  Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `J`, `I`, `M2`, `u`,
`q`, `s`. Existing source: gain_write_change. -/
@[clause "23.6" 19]
theorem result_23_6_gain_write_change
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ] {J : Type u_3}
      (I : MindFormal.EquationInstance N n T Λ J) (M2 : (T → Fin n → ℝ) → ℝ) (u q : Fin N → ℝ)
      (s : MindFormal.MindState (Fin N) n T Λ) :
    (∀ (i j : Fin N),
          MindFormal.assembledDrift (I.withRates M2 I.η).drift u q s (Sum.inl (i, j)) -
              MindFormal.assembledDrift I.drift u q s (Sum.inl (i, j)) =
            ((M2 fun (a : T) (b : Fin n) => |MindFormal.assembledResidual I.drift u s a b|) -
                MindFormal.currentGain I.drift u s) *
              MindFormal.structuralBracket I.drift u q s i j) ∧
        ∀ (k : Fin N ⊕ Fin N × Fin n × T ⊕ Fin N × Λ),
          MindFormal.assembledDrift (I.withRates M2 I.η).drift u q s (Sum.inr k) =
            MindFormal.assembledDrift I.drift u q s (Sum.inr k) :=
  @MindFormal.gain_write_change N n T Λ _inst J I M2 u q s

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. This is the coefficient-zero equivalence at the selected state. It neither
constructs a persistent regime nor identifies noisy stationarity with pointwise drift zero.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `t`. Existing source: Judgment.pointwise_balance_own. -/
@[clause "23.6" 20]
theorem result_23_6_pointwise_balance_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have s : MindFormal.MindState (Fin N) n T Λ := DFunLike.coe G.state t;
      MindFormal.assembledDrift E.mind.drift (G.input t) (G.pulse t) s = OfNat.ofNat 0 ↔
        (∀ (i : Fin N),
            MindFormal.mindActivity s i =
              MindFormal.normalizedTarget E.mind.activity.σ E.mind.activity.g
                (MindFormal.assembledInputs E.mind.drift (G.input t) (G.pulse t) s) i) ∧
          (∀ (i : Fin N) (l : Λ), MindFormal.mindTrace s i l = MindFormal.mindActivity s i) ∧
            (∀ (i j : Fin N), MindFormal.structuralBracket E.mind.drift (G.input t) (G.pulse t) s i j = OfNat.ofNat 0) ∧
              ∀ (i : Fin N) (b : Fin n) (a : T),
                E.mind.presence (MindFormal.mindTrace s i) *
                    E.mind.response
                      (fun (b' : Fin n) =>
                        E.mind.drift.reward (G.input t) b' -
                          ∑ j : Fin N,
                            E.mind.presence (MindFormal.mindTrace s j) / E.mind.τ a * MindFormal.mindValue s j b' a)
                      b =
                  OfNat.ofNat 0 :=
  @MindFormal.Judgment.pointwise_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate. E: beta is below one and receiver activity is positive. The full row remains and
gain cancels only at its zero. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`,
`q`, `s`, `i`, `hβ`, `hβ1`, `hx`, `hS`. Existing source: FourReads.balanced_active_row. -/
@[clause "23.6" 21]
theorem result_23_6_balanced_active_row
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2}
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hβ : OfNat.ofNat 0 < d.β) (hβ1 : d.β < OfNat.ofNat 1) (hx : OfNat.ofNat 0 < MindFormal.mindActivity s i)
      (hS : OfNat.ofNat 0 ≤ MindFormal.presenceLoad d s) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        ∀ (j : Fin N),
          MindFormal.mindRelation s i j =
            ((OfNat.ofNat 1 - d.β) * d.drive (u i) (q i) (MindFormal.mindValue s i) + d.β * MindFormal.mindActivity s i) /
                (d.β * MindFormal.mindActivity s i + (OfNat.ofNat 1 - d.β) * MindFormal.presenceLoad d s) *
              d.presence (MindFormal.mindTrace s j) :=
  @MindFormal.FourReads.balanced_active_row N n T Λ d u q s i hβ hβ1 hx hS

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate. E: beta is below one and receiver activity is zero; no divided active formula is
used. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `i`, `hβ`, `hx`.
Existing source: FourReads.balanced_inactive_row. -/
@[clause "23.6" 22]
theorem result_23_6_balanced_inactive_row
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2}
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (i : Fin N)
      (hβ : d.β < OfNat.ofNat 1) (hx : MindFormal.mindActivity s i = OfNat.ofNat 0) :
    (∀ (j : Fin N), MindFormal.structuralBracket d u q s i j = OfNat.ofNat 0) ↔
        (∀ (j : Fin N), d.presence (MindFormal.mindTrace s j) = OfNat.ofNat 0) ∨
          ∑ l : Fin N, MindFormal.mindRelation s i l * MindFormal.mindActivity s l =
            d.drive (u i) (q i) (MindFormal.mindValue s i) :=
  @MindFormal.FourReads.balanced_inactive_row N n T Λ d u q s i hβ hx

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the displayed complete support vectors, physical state, primitive instance
data and coefficients specify a matched-state comparison. E: positive pools, active branches,
derivative and sign domains are retained exactly where named. This is an immediate target/write
direction; a later membership conclusion requires the complete continuation or finite
certificate. E: the vanishing presence velocity, nonzero presence, positive rate/horizon and
response-zero identification are retained; individual vector elements are not determined. Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `d`, `u`, `q`, `s`, `a`, `i`, `hrate`,
`hτ`, `hp`, `hη`, `hz`. Existing source: FourReads.balanced_forecast. -/
@[clause "23.6" 23]
theorem result_23_6_balanced_forecast
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ]
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (a : T)
      (i : Fin N) (hrate : ∀ (j : Fin N), MindFormal.assembledPresenceRate d s j = OfNat.ofNat 0)
      (hτ : d.τ a ≠ OfNat.ofNat 0) (hp : OfNat.ofNat 0 < d.presence (MindFormal.mindTrace s i))
      (hη : ∀ (b : Fin n), d.η b ≠ OfNat.ofNat 0)
      (hz : ∀ (z : Fin n → ℝ), d.response z = OfNat.ofNat 0 ↔ z = OfNat.ofNat 0) :
    (∀ (b : Fin n), MindFormal.assembledDrift d u q s (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) = OfNat.ofNat 0) ↔
        ∀ (b : Fin n),
          ∑ j : Fin N, d.presence (MindFormal.mindTrace s j) * MindFormal.mindValue s j b a = d.τ a * d.reward u b :=
  @MindFormal.FourReads.balanced_forecast N n T Λ _inst d u q s a i hrate hτ hp hη hz

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. P: c is the selected original coordinate, so the complete drift identity
specializes by unfolding its relation, value, trace or activity branch. E:
ht,h0,hdrift,hreflection,hstationary,hstationaryDrift and hmeanOwn are exactly section 4's
positive duration, moments, complete stationarity and explicitly stated mean-zero
innovation-integral holds. Products inside the drift remain inside expectations; neither a
stationary law nor its attraction is constructed. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `t`, `ht`, `c`, `h0`, `hdrift`,
`hreflection`, `hmeanOwn`, `hstationary`, `hstationaryDrift`. Existing source:
Judgment.stationary_drift_balance_own. -/
@[clause "23.6" 24]
theorem result_23_6_stationary_relation
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : NNReal) (ht : OfNat.ofNat 0 < t)
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ)
      (h0 : MeasureTheory.Integrable (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ)
      (hdrift :
        MeasureTheory.Integrable
          (fun (p : Ω × ℝ) =>
            MindFormal.assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
              ((E.supportHistory p.1).pulse p.2) (DFunLike.coe (E.supportHistory p.1).state p.2) c)
          (E.ground.μ.prod (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) t.toReal))))
      (hreflection :
        MeasureTheory.Integrable
          (fun (ω : Ω) =>
            ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ))
          E.ground.μ)
      (hmeanOwn : MindFormal.Judgment.OwnInnovationMeanZero E t c)
      (hstationary :
        ProbabilityTheory.IdentDistrib (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state t.toReal c)
          (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ E.ground.μ)
      (hstationaryDrift :
        ∀ s ∈ Set.Ioc (OfNat.ofNat 0) t.toReal,
          ProbabilityTheory.IdentDistrib
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
                ((E.supportHistory ω).pulse s) (DFunLike.coe (E.supportHistory ω).state s) c)
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
                ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0)) c)
            E.ground.μ E.ground.μ) :
    ∫ (ω : Ω),
            MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
              ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0))
              c ∂E.ground.μ +
          (∫ (ω : Ω),
              ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ) ∂E.ground.μ) /
            t.toReal =
        OfNat.ofNat 0 :=
  @MindFormal.Judgment.stationary_drift_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t ht c h0 hdrift hreflection hmeanOwn hstationary hstationaryDrift

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. P: c is the selected original coordinate, so the complete drift identity
specializes by unfolding its relation, value, trace or activity branch. E:
ht,h0,hdrift,hreflection,hstationary,hstationaryDrift and hmeanOwn are exactly section 4's
positive duration, moments, complete stationarity and explicitly stated mean-zero
innovation-integral holds. Products inside the drift remain inside expectations; neither a
stationary law nor its attraction is constructed. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `t`, `ht`, `c`, `h0`, `hdrift`,
`hreflection`, `hmeanOwn`, `hstationary`, `hstationaryDrift`. Existing source:
Judgment.stationary_drift_balance_own. -/
@[clause "23.6" 25]
theorem result_23_6_stationary_value
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : NNReal) (ht : OfNat.ofNat 0 < t)
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ)
      (h0 : MeasureTheory.Integrable (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ)
      (hdrift :
        MeasureTheory.Integrable
          (fun (p : Ω × ℝ) =>
            MindFormal.assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
              ((E.supportHistory p.1).pulse p.2) (DFunLike.coe (E.supportHistory p.1).state p.2) c)
          (E.ground.μ.prod (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) t.toReal))))
      (hreflection :
        MeasureTheory.Integrable
          (fun (ω : Ω) =>
            ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ))
          E.ground.μ)
      (hmeanOwn : MindFormal.Judgment.OwnInnovationMeanZero E t c)
      (hstationary :
        ProbabilityTheory.IdentDistrib (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state t.toReal c)
          (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ E.ground.μ)
      (hstationaryDrift :
        ∀ s ∈ Set.Ioc (OfNat.ofNat 0) t.toReal,
          ProbabilityTheory.IdentDistrib
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
                ((E.supportHistory ω).pulse s) (DFunLike.coe (E.supportHistory ω).state s) c)
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
                ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0)) c)
            E.ground.μ E.ground.μ) :
    ∫ (ω : Ω),
            MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
              ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0))
              c ∂E.ground.μ +
          (∫ (ω : Ω),
              ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ) ∂E.ground.μ) /
            t.toReal =
        OfNat.ofNat 0 :=
  @MindFormal.Judgment.stationary_drift_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t ht c h0 hdrift hreflection hmeanOwn hstationary hstationaryDrift

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. P: c is the selected original coordinate, so the complete drift identity
specializes by unfolding its relation, value, trace or activity branch. E:
ht,h0,hdrift,hreflection,hstationary,hstationaryDrift and hmeanOwn are exactly section 4's
positive duration, moments, complete stationarity and explicitly stated mean-zero
innovation-integral holds. Products inside the drift remain inside expectations; neither a
stationary law nor its attraction is constructed. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `t`, `ht`, `c`, `h0`, `hdrift`,
`hreflection`, `hmeanOwn`, `hstationary`, `hstationaryDrift`. Existing source:
Judgment.stationary_drift_balance_own. -/
@[clause "23.6" 26]
theorem result_23_6_stationary_trace
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : NNReal) (ht : OfNat.ofNat 0 < t)
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ)
      (h0 : MeasureTheory.Integrable (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ)
      (hdrift :
        MeasureTheory.Integrable
          (fun (p : Ω × ℝ) =>
            MindFormal.assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
              ((E.supportHistory p.1).pulse p.2) (DFunLike.coe (E.supportHistory p.1).state p.2) c)
          (E.ground.μ.prod (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) t.toReal))))
      (hreflection :
        MeasureTheory.Integrable
          (fun (ω : Ω) =>
            ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ))
          E.ground.μ)
      (hmeanOwn : MindFormal.Judgment.OwnInnovationMeanZero E t c)
      (hstationary :
        ProbabilityTheory.IdentDistrib (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state t.toReal c)
          (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ E.ground.μ)
      (hstationaryDrift :
        ∀ s ∈ Set.Ioc (OfNat.ofNat 0) t.toReal,
          ProbabilityTheory.IdentDistrib
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
                ((E.supportHistory ω).pulse s) (DFunLike.coe (E.supportHistory ω).state s) c)
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
                ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0)) c)
            E.ground.μ E.ground.μ) :
    ∫ (ω : Ω),
            MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
              ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0))
              c ∂E.ground.μ +
          (∫ (ω : Ω),
              ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ) ∂E.ground.μ) /
            t.toReal =
        OfNat.ofNat 0 :=
  @MindFormal.Judgment.stationary_drift_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t ht c h0 hdrift hreflection hmeanOwn hstationary hstationaryDrift

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. P: c is the selected original coordinate, so the complete drift identity
specializes by unfolding its relation, value, trace or activity branch. E:
ht,h0,hdrift,hreflection,hstationary,hstationaryDrift and hmeanOwn are exactly section 4's
positive duration, moments, complete stationarity and explicitly stated mean-zero
innovation-integral holds. Products inside the drift remain inside expectations; neither a
stationary law nor its attraction is constructed. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `t`, `ht`, `c`, `h0`, `hdrift`,
`hreflection`, `hmeanOwn`, `hstationary`, `hstationaryDrift`. Existing source:
Judgment.stationary_drift_balance_own. -/
@[clause "23.6" 27]
theorem result_23_6_stationary_activity
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (t : NNReal) (ht : OfNat.ofNat 0 < t)
      (c : MindFormal.CoordinateIndex (Fin N) n T Λ)
      (h0 : MeasureTheory.Integrable (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ)
      (hdrift :
        MeasureTheory.Integrable
          (fun (p : Ω × ℝ) =>
            MindFormal.assembledDrift (E.supportHistory p.1).data ((E.supportHistory p.1).input p.2)
              ((E.supportHistory p.1).pulse p.2) (DFunLike.coe (E.supportHistory p.1).state p.2) c)
          (E.ground.μ.prod (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) t.toReal))))
      (hreflection :
        MeasureTheory.Integrable
          (fun (ω : Ω) =>
            ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ))
          E.ground.μ)
      (hmeanOwn : MindFormal.Judgment.OwnInnovationMeanZero E t c)
      (hstationary :
        ProbabilityTheory.IdentDistrib (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state t.toReal c)
          (fun (ω : Ω) => DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0) c) E.ground.μ E.ground.μ)
      (hstationaryDrift :
        ∀ s ∈ Set.Ioc (OfNat.ofNat 0) t.toReal,
          ProbabilityTheory.IdentDistrib
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
                ((E.supportHistory ω).pulse s) (DFunLike.coe (E.supportHistory ω).state s) c)
            (fun (ω : Ω) =>
              MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
                ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0)) c)
            E.ground.μ E.ground.μ) :
    ∫ (ω : Ω),
            MindFormal.assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input (OfNat.ofNat 0))
              ((E.supportHistory ω).pulse (OfNat.ofNat 0)) (DFunLike.coe (E.supportHistory ω).state (OfNat.ofNat 0))
              c ∂E.ground.μ +
          (∫ (ω : Ω),
              ((match (generalizing := false) c with | .inr (.inl i) => (E.supportHistory ω).realPush t.toReal i | _ => 0) : ℝ) ∂E.ground.μ) /
            t.toReal =
        OfNat.ofNat 0 :=
  @MindFormal.Judgment.stationary_drift_balance_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E t ht c h0 hdrift hreflection hmeanOwn hstationary hstationaryDrift

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `H`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `D`, `bar`, `t`. Existing source:
Awareness.group_history_sign_set_additive_floor_corner. -/
@[clause "23.6"]
theorem result_23_6_group_sign_set
    {A : Type u_1} [_inst : Fintype A]
      [_inst_1 : Nonempty A] {H : ℝ} {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ)
      (t : (MindFormal.HorizonTime H).Elem) :
    MindFormal.Awareness.groupAware D bar t =
        {p : (a : A) × Fin (N a) | OfNat.ofNat 0 ≤ MindFormal.Awareness.groupHistoryMargin D bar t p} :=
  @MindFormal.Awareness.group_history_sign_set_additive_floor_corner A _inst _inst_1 H N n T Λ _inst_2 _inst_3 D bar t

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `H`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `D`, `bar`, `t`, `alignment`. Existing source:
Awareness.aligned_group_history_additive_floor_corner. -/
@[clause "23.6"]
theorem result_23_6_group_all
    {A : Type u_1} [_inst : Fintype A]
      [_inst_1 : Nonempty A] {H : ℝ} {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ)
      (t : (MindFormal.HorizonTime H).Elem) (alignment : (a : A) → Fin (N a)) :
    ((OfNat.ofNat 0 ≤
            Finset.univ.inf' Finset.univ_nonempty fun (a : A) =>
              MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, alignment a⟩ : (a : A) × Fin (N a))) ↔
          ∀ (a : A), (⟨a, alignment a⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) ∧
        ((OfNat.ofNat 0 ≤
            Finset.univ.sup' Finset.univ_nonempty fun (a : A) =>
              MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, alignment a⟩ : (a : A) × Fin (N a))) ↔
          ∃ (a : A), (⟨a, alignment a⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) :=
  @MindFormal.Awareness.aligned_group_history_additive_floor_corner A _inst _inst_1 H N n T Λ _inst_2 _inst_3 D bar t alignment

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `H`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `D`, `bar`, `t`, `alignment`. Existing source:
Awareness.aligned_group_history_additive_floor_corner. -/
@[clause "23.6"]
theorem result_23_6_group_any
    {A : Type u_1} [_inst : Fintype A]
      [_inst_1 : Nonempty A] {H : ℝ} {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ)
      (t : (MindFormal.HorizonTime H).Elem) (alignment : (a : A) → Fin (N a)) :
    ((OfNat.ofNat 0 ≤
            Finset.univ.inf' Finset.univ_nonempty fun (a : A) =>
              MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, alignment a⟩ : (a : A) × Fin (N a))) ↔
          ∀ (a : A), (⟨a, alignment a⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) ∧
        ((OfNat.ofNat 0 ≤
            Finset.univ.sup' Finset.univ_nonempty fun (a : A) =>
              MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, alignment a⟩ : (a : A) × Fin (N a))) ↔
          ∃ (a : A), (⟨a, alignment a⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) :=
  @MindFormal.Awareness.aligned_group_history_additive_floor_corner A _inst _inst_1 H N n T Λ _inst_2 _inst_3 D bar t alignment

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `Ω`, `J`, `_inst_4`, `_inst_5`, `E`, `deadline`, `b`, `G`, `hb`, `hG`, `hrow`.
Existing source: Awareness.constructed_group_numeric_enclosure. -/
@[clause "23.6"]
theorem result_23_6_group_numeric
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A]
      {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {Ω : Type u_4} {J : Type u_5} [_inst_4 : MeasurableSpace Ω] [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (deadline : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2) :
    E.ground.μ.real
          {ω : Ω |
            ¬∀ (t : (MindFormal.HorizonTime deadline.toReal).Elem) (a : A) (i : Fin (N a)),
                |MindFormal.mindActivity (DFunLike.coe (((E.data.globalData ω).toFinite deadline).path a) t).val i -
                      MindFormal.Awareness.groupTargetConvolution E ω a i t.val| ≤
                  OfNat.ofNat 2 * b a i} ≤
        ∑ a : A,
          ∑ i : Fin (N a),
            OfNat.ofNat 2 * Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * deadline.toReal))) :=
  @MindFormal.Awareness.constructed_group_numeric_enclosure A _inst _inst_1 N n T Λ _inst_2 _inst_3 Ω J _inst_4 _inst_5 E deadline b G hb hG hrow

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `Ω`, `J`, `_inst_4`, `_inst_5`, `E`, `deadline`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`.
Existing source: Awareness.constructed_group_enclosure. -/
@[clause "23.6"]
theorem result_23_6_group_sets
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A]
      {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {Ω : Type u_4} {J : Type u_5} [_inst_4 : MeasurableSpace Ω] [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (deadline : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) :
    E.ground.μ.real
          {ω : Ω |
            ¬∀ (t : (MindFormal.HorizonTime deadline.toReal).Elem),
                {p : (a : A) × Fin (N a) |
                      bar p.fst + OfNat.ofNat 2 * b p.fst p.snd ≤
                        MindFormal.Awareness.groupTargetConvolution E ω p.fst p.snd t.val} ⊆
                    MindFormal.Awareness.groupAware ((E.data.globalData ω).toFinite deadline) bar t ∧
                  MindFormal.Awareness.groupAware ((E.data.globalData ω).toFinite deadline) bar t ⊆
                    {p : (a : A) × Fin (N a) |
                      bar p.fst - OfNat.ofNat 2 * b p.fst p.snd ≤
                        MindFormal.Awareness.groupTargetConvolution E ω p.fst p.snd t.val}} ≤
        ∑ a : A,
          ∑ i : Fin (N a),
            OfNat.ofNat 2 * Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * deadline.toReal))) :=
  @MindFormal.Awareness.constructed_group_enclosure A _inst _inst_1 N n T Λ _inst_2 _inst_3 Ω J _inst_4 _inst_5 E deadline b G hb hG hrow bar

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `Ω`, `J`, `_inst_4`, `_inst_5`, `E`, `ω`, `a`, `i`, `t`, `ht`, `lo`, `hi`, `hlo`,
`hhi`, `targetBounds`. Existing source: Awareness.group_target_convolution_enclosure. -/
@[clause "23.6"]
theorem result_23_6_group_targets
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A]
      {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {Ω : Type u_4} {J : Type u_5} [_inst_4 : MeasurableSpace Ω] [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (ω : Ω) (a : A) (i : Fin (N a)) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) t)
      (hhi : IntervalIntegrable hi MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) t)
      (targetBounds :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          lo s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
            ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi s) :
    MindFormal.Awareness.groupEnvelopeConvolution E ω a i lo t ≤ MindFormal.Awareness.groupTargetConvolution E ω a i t ∧
        MindFormal.Awareness.groupTargetConvolution E ω a i t ≤ MindFormal.Awareness.groupEnvelopeConvolution E ω a i hi t :=
  @MindFormal.Awareness.group_target_convolution_enclosure A _inst _inst_1 N n T Λ _inst_2 _inst_3 Ω J _inst_4 _inst_5 E ω a i t ht lo hi hlo hhi targetBounds

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: the existing finite nonempty heterogeneous PhysicalGroupData or
AdmittedGroup supplies its actual jointly constructed histories; every member retains its own
dimensions, reads, rate, pool and declared alignment. E: the displayed horizon, positive
tolerances, constant row bounds, complete integrable target envelopes, exceptional-set mass and
other finite margins are the stated comparison holds. The stochastic application is the existing
constant-loading group, so this theorem is entry-only for the universal several-mind Claim.
Named parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `Ω`, `J`, `_inst_4`, `_inst_5`, `E`, `deadline`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`,
`lo`, `hi`, `common`, `q`, `hcommon`, `targetBounds`. Existing source:
Awareness.constructed_group_target_enclosure. -/
@[clause "23.6"]
theorem result_23_6_group_envelope
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A]
      {N n : A → ℕ} {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {Ω : Type u_4} {J : Type u_5} [_inst_4 : MeasurableSpace Ω] [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (deadline : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) deadline.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) deadline.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) deadline.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s) :
    E.ground.μ.real
          {ω : Ω |
            ¬∀ (t : (MindFormal.HorizonTime deadline.toReal).Elem),
                {p : (a : A) × Fin (N a) |
                      bar p.fst + OfNat.ofNat 2 * b p.fst p.snd ≤
                        MindFormal.Awareness.groupEnvelopeConvolution E ω p.fst p.snd (lo ω p.fst p.snd) t.val} ⊆
                    MindFormal.Awareness.groupAware ((E.data.globalData ω).toFinite deadline) bar t ∧
                  MindFormal.Awareness.groupAware ((E.data.globalData ω).toFinite deadline) bar t ⊆
                    {p : (a : A) × Fin (N a) |
                      bar p.fst - OfNat.ofNat 2 * b p.fst p.snd ≤
                        MindFormal.Awareness.groupEnvelopeConvolution E ω p.fst p.snd (hi ω p.fst p.snd) t.val}} ≤
        q +
          ∑ a : A,
            ∑ i : Fin (N a),
              OfNat.ofNat 2 *
                Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * deadline.toReal))) :=
  @MindFormal.Awareness.constructed_group_target_enclosure A _inst _inst_1 N n T Λ _inst_2 _inst_3 Ω J _inst_4 _inst_5 E deadline b G hb hG hrow bar lo hi common q hcommon targetBounds

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: mu is a probability on one ground, A a finite member index and E the
declared measurable member-awareness events. The conclusion is the abstract joint-event bound
itself and assumes no independence or product law. E: hE is their measurability; native
construction is a separate statement. Set inclusion also clips each probability into zero
through one. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `μ`,
`_inst_extra_5`, `E`, `hE`. Existing source: awareness_frechet. -/
@[clause "23.6" 35]
theorem result_23_6_joint_probability_lower
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure μ] (E : A → Set Ω)
      (hE : ∀ (a : A), MeasurableSet (E a)) :
    ∑ a : A, μ.real (E a) - ((Fintype.card A).cast - OfNat.ofNat 1) ≤ μ.real (⋂ (a : A), E a) ∧
        (∀ (a : A), μ.real (⋂ (b : A), E b) ≤ μ.real (E a)) ∧
          (∀ (a : A), μ.real (E a) ≤ μ.real (⋃ (b : A), E b)) ∧ μ.real (⋃ (a : A), E a) ≤ ∑ a : A, μ.real (E a) :=
  @MindFormal.awareness_frechet Ω A _inst _inst_1 μ _inst_extra_5 E hE

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: mu is a probability on one ground, A a finite member index and E the
declared measurable member-awareness events. The conclusion is the abstract joint-event bound
itself and assumes no independence or product law. E: hE is their measurability; native
construction is a separate statement. Set inclusion also clips each probability into zero
through one. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `μ`,
`_inst_extra_5`, `E`, `hE`. Existing source: awareness_frechet. -/
@[clause "23.6" 36]
theorem result_23_6_joint_probability_upper
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure μ] (E : A → Set Ω)
      (hE : ∀ (a : A), MeasurableSet (E a)) :
    ∑ a : A, μ.real (E a) - ((Fintype.card A).cast - OfNat.ofNat 1) ≤ μ.real (⋂ (a : A), E a) ∧
        (∀ (a : A), μ.real (⋂ (b : A), E b) ≤ μ.real (E a)) ∧
          (∀ (a : A), μ.real (E a) ≤ μ.real (⋃ (b : A), E b)) ∧ μ.real (⋃ (a : A), E a) ≤ ∑ a : A, μ.real (E a) :=
  @MindFormal.awareness_frechet Ω A _inst _inst_1 μ _inst_extra_5 E hE

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: mu is a probability on one ground, A a finite member index and E the
declared measurable member-awareness events. The conclusion is the abstract joint-event bound
itself and assumes no independence or product law. E: hE is their measurability; native
construction is a separate statement. Set inclusion also clips each probability into zero
through one. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `μ`,
`_inst_extra_5`, `E`, `hE`. Existing source: awareness_frechet. -/
@[clause "23.6" 37]
theorem result_23_6_any_probability_lower
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure μ] (E : A → Set Ω)
      (hE : ∀ (a : A), MeasurableSet (E a)) :
    ∑ a : A, μ.real (E a) - ((Fintype.card A).cast - OfNat.ofNat 1) ≤ μ.real (⋂ (a : A), E a) ∧
        (∀ (a : A), μ.real (⋂ (b : A), E b) ≤ μ.real (E a)) ∧
          (∀ (a : A), μ.real (E a) ≤ μ.real (⋃ (b : A), E b)) ∧ μ.real (⋃ (a : A), E a) ≤ ∑ a : A, μ.real (E a) :=
  @MindFormal.awareness_frechet Ω A _inst _inst_1 μ _inst_extra_5 E hE

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: mu is a probability on one ground, A a finite member index and E the
declared measurable member-awareness events. The conclusion is the abstract joint-event bound
itself and assumes no independence or product law. E: hE is their measurability; native
construction is a separate statement. Set inclusion also clips each probability into zero
through one. Named parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `μ`,
`_inst_extra_5`, `E`, `hE`. Existing source: awareness_frechet. -/
@[clause "23.6" 38]
theorem result_23_6_any_probability_upper
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A]
      (μ : MeasureTheory.Measure Ω) [_inst_extra_5 : MeasureTheory.IsProbabilityMeasure μ] (E : A → Set Ω)
      (hE : ∀ (a : A), MeasurableSet (E a)) :
    ∑ a : A, μ.real (E a) - ((Fintype.card A).cast - OfNat.ofNat 1) ≤ μ.real (⋂ (a : A), E a) ∧
        (∀ (a : A), μ.real (⋂ (b : A), E b) ≤ μ.real (E a)) ∧
          (∀ (a : A), μ.real (E a) ≤ μ.real (⋃ (b : A), E b)) ∧ μ.real (⋃ (a : A), E a) ≤ ∑ a : A, μ.real (E a) :=
  @MindFormal.awareness_frechet Ω A _inst _inst_1 μ _inst_extra_5 E hE

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: E is any original admitted StateExperiment with its completed Brownian
ground, causal received stream, primitive start and solver data; omega, coordinates and times
select its complete native history. E: nonnegative/order/horizon conditions are exactly those
displayed. Its ordinary floor, full pool, traces, both writers, vector values, focus and act
returns remain. P: B,C,bar are the existing own-box, complete-load comparison and declared read
bar. E: hH and every coefficient/input/clock/error margin remain explicit; one event pays the
full bill. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `bar`. Existing source:
Judgment.threshold_own_floor. -/
@[clause "23.6"]
theorem result_23_6_threshold_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                {i : Fin N | bar + C.activityError i t ≤ C.reference i t} ⊆ E.aware ω t bar ∧
                  E.aware ω t bar ⊆ {i : Fin N | bar - C.activityError i t ≤ C.reference i t} :=
  @MindFormal.Judgment.threshold_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: G is any complete original PhysicalGlobalData realization, t,alpha the time
and bar. Nonnegative actual activities prove this finite count inequality; it does not replace
activity by target. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`,
`G`, `t`, `α`. Existing source: FourReads.aware_count_own. -/
@[clause "23.6" 40]
theorem result_23_6_aware_count_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G : MindFormal.PhysicalGlobalData N n T Λ) (t α : ℝ) :
    (Finset.univ.filter (fun (i : Fin N) => α ≤ G.x t i)).card.cast * α ≤ ∑ i : Fin N, G.x t i :=
  @MindFormal.FourReads.aware_count_own N n T Λ _inst _inst_1 G t α

end

section
attribute [local instance] Classical.propDecidable
/-- 23.6; ORDER L33. P: G,H,t,b describe any original realized complete continuation and coordinate
allowances. E: ht places t in the horizon, noise is the declared all-time actual innovation
bound. The bound retains the discounted initial total and charges twice each raw innovation
allowance. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `G`, `H`,
`t`, `ht`, `b`, `noise`. Existing source: FourReads.activity_sum_own. -/
@[clause "23.6" 41]
theorem result_23_6_activity_sum_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G : MindFormal.PhysicalGlobalData N n T Λ) {H t : ℝ} (ht : t ∈ Set.Icc (OfNat.ofNat 0) H)
      (b : Fin N → ℝ)
      (noise :
        ∀ (i : Fin N), ∀ s ∈ Set.Icc (OfNat.ofNat 0) H, |DFunLike.coe G.driver s.toNNReal (Sum.inr (Sum.inl i))| ≤ b i) :
    ∑ i : Fin N, G.x t i ≤
        Real.exp (-G.data.activity.ν * t) * ∑ i : Fin N, G.x (OfNat.ofNat 0) i +
            MindFormal.LoadRegions.rise G.data.activity.ν t * (OfNat.ofNat 1 - G.data.activity.g) +
          OfNat.ofNat 2 * ∑ i : Fin N, b i :=
  @MindFormal.FourReads.activity_sum_own N n T Λ _inst _inst_1 G H t ht b noise

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `t`, `ht`, `cue`,
`carriers`. Existing source: Awareness.meaning_reads_own. -/
@[clause "23.7" 1]
theorem result_23_7_seen
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar : ℝ) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (cue : Fin N)
      (carriers : Finset (Fin N)) :
    (OfNat.ofNat 0 ≤
            MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.cue cue carriers
              (MindFormal.Awareness.margin E ω bar t) ↔
          cue ∈ E.aware ω t bar) ∧
        (OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.meaning cue carriers
                (MindFormal.Awareness.margin E ω bar t) ↔
            ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
          (OfNat.ofNat 0 ≤
                MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.recognized cue carriers
                  (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
            (MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∀ i ∈ carriers, i ∉ E.aware ω t bar) :=
  @MindFormal.Awareness.meaning_reads_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar t ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `t`, `ht`, `cue`,
`carriers`. Existing source: Awareness.meaning_reads_own. -/
@[clause "23.7" 2]
theorem result_23_7_meaning
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar : ℝ) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (cue : Fin N)
      (carriers : Finset (Fin N)) :
    (OfNat.ofNat 0 ≤
            MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.cue cue carriers
              (MindFormal.Awareness.margin E ω bar t) ↔
          cue ∈ E.aware ω t bar) ∧
        (OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.meaning cue carriers
                (MindFormal.Awareness.margin E ω bar t) ↔
            ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
          (OfNat.ofNat 0 ≤
                MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.recognized cue carriers
                  (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
            (MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∀ i ∈ carriers, i ∉ E.aware ω t bar) :=
  @MindFormal.Awareness.meaning_reads_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar t ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `t`, `ht`, `cue`,
`carriers`. Existing source: Awareness.meaning_reads_own. -/
@[clause "23.7" 3]
theorem result_23_7_recognized
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar : ℝ) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (cue : Fin N)
      (carriers : Finset (Fin N)) :
    (OfNat.ofNat 0 ≤
            MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.cue cue carriers
              (MindFormal.Awareness.margin E ω bar t) ↔
          cue ∈ E.aware ω t bar) ∧
        (OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.meaning cue carriers
                (MindFormal.Awareness.margin E ω bar t) ↔
            ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
          (OfNat.ofNat 0 ≤
                MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.recognized cue carriers
                  (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
            (MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∀ i ∈ carriers, i ∉ E.aware ω t bar) :=
  @MindFormal.Awareness.meaning_reads_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar t ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `bar`, `t`, `ht`, `cue`,
`carriers`. Existing source: Awareness.meaning_reads_own. -/
@[clause "23.7" 4]
theorem result_23_7_unrecognized
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (bar : ℝ) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (cue : Fin N)
      (carriers : Finset (Fin N)) :
    (OfNat.ofNat 0 ≤
            MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.cue cue carriers
              (MindFormal.Awareness.margin E ω bar t) ↔
          cue ∈ E.aware ω t bar) ∧
        (OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.meaning cue carriers
                (MindFormal.Awareness.margin E ω bar t) ↔
            ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
          (OfNat.ofNat 0 ≤
                MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.recognized cue carriers
                  (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∃ i ∈ carriers, i ∈ E.aware ω t bar) ∧
            (MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar t) ↔
              cue ∈ E.aware ω t bar ∧ ∀ i ∈ carriers, i ∉ E.aware ω t bar) :=
  @MindFormal.Awareness.meaning_reads_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω bar t ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: cue,carriers,m are an arbitrary declared finite carrier instrument and its
current margins. The iff retains both the empty carrier alternative and the nonempty
all-negative alternative; no acquisition or permanent-ignorance conclusion follows. Named
parameters and hypotheses: `C`, `cue`, `carriers`, `m`. Existing source:
Awareness.unrecognized_cases. -/
@[clause "23.7" 5]
theorem result_23_7_unrecognized_cases
    {C : Type u_1} (cue : C) (carriers : Finset C) (m : C → ℝ) :
    MindFormal.Awareness.unrecognized cue carriers m ↔
        OfNat.ofNat 0 ≤ m cue ∧ (carriers = ∅ ∨ carriers.Nonempty ∧ ∀ i ∈ carriers, m i < OfNat.ofNat 0) :=
  @MindFormal.Awareness.unrecognized_cases C cue carriers m

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `role`, `cue`, `carriers`, `bar`.
Existing source: Awareness.firstRole_stopping. -/
@[clause "23.7" 6]
theorem result_23_7_firstRole_stopping
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (role : MindFormal.Awareness.Role) (cue : Fin N)
      (carriers : Finset (Fin N)) (bar : ℝ) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Awareness.firstRole E role cue carriers bar) :=
  @MindFormal.Awareness.firstRole_stopping Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E role cue carriers bar

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `role`, `cue`, `carriers`, `bar`, `ω`,
`H`. Existing source: Awareness.firstRole_le_iff. -/
@[clause "23.7" 7]
theorem result_23_7_firstRole_le_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (role : MindFormal.Awareness.Role) (cue : Fin N)
      (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) (H : NNReal) :
    MindFormal.Awareness.firstRole E role cue carriers bar ω ≤ WithTop.some H ↔
        ∃ t ≤ H,
          OfNat.ofNat 0 ≤ MindFormal.Awareness.roleMargin role cue carriers (MindFormal.Awareness.margin E ω bar t.toReal) :=
  @MindFormal.Awareness.firstRole_le_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E role cue carriers bar ω H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `role`, `cue`, `carriers`, `bar`, `ω`,
`t`, `ht`. Existing source: Awareness.firstRole_attained. -/
@[clause "23.7" 8]
theorem result_23_7_firstRole_attained
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (role : MindFormal.Awareness.Role) (cue : Fin N)
      (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) {t : NNReal}
      (ht : MindFormal.Awareness.firstRole E role cue carriers bar ω = WithTop.some t) :
    OfNat.ofNat 0 ≤ MindFormal.Awareness.roleMargin role cue carriers (MindFormal.Awareness.margin E ω bar t.toReal) :=
  @MindFormal.Awareness.firstRole_attained Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E role cue carriers bar ω t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `role`, `cue`, `carriers`, `bar`, `H`.
Existing source: Awareness.firstRole_event_measurable. -/
@[clause "23.7" 9]
theorem result_23_7_firstRole_event_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (role : MindFormal.Awareness.Role) (cue : Fin N)
      (carriers : Finset (Fin N)) (bar : ℝ) (H : NNReal) :
    MeasurableSet
        {ω : Ω |
          ∃ t ≤ H,
            OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin role cue carriers (MindFormal.Awareness.margin E ω bar t.toReal)} :=
  @MindFormal.Awareness.firstRole_event_measurable Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E role cue carriers bar H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `cue`, `carriers`, `bar`, `ω`.
Existing source: Awareness.firstMeaning_minimum. -/
@[clause "23.7" 10]
theorem result_23_7_firstMeaning_minimum
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (cue : Fin N) (carriers : Finset (Fin N)) (bar : ℝ) (ω : Ω) :
    MindFormal.Awareness.firstRole E MindFormal.Awareness.Role.meaning cue carriers bar ω =
        Finset.univ.inf fun (i : ↥carriers) =>
          MindFormal.levelHit (fun (t : NNReal) (ω : Ω) => (E.supportHistory ω).x t.toReal i.val - bar) (OfNat.ofNat 0) ω :=
  @MindFormal.Awareness.firstMeaning_minimum Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E cue carriers bar ω

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `bar`, `cue`, `carriers`, `a`, `b`.
Existing source: Awareness.unrecognized_interval_measurable_own. -/
@[clause "23.7" 11]
theorem result_23_7_unrecognized_interval_measurable_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (bar : ℝ) (cue : Fin N) (carriers : Finset (Fin N)) (a b : NNReal) :
    MeasurableSet
        {ω : Ω |
          ∀ t ∈ Set.Icc a b, MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar t.toReal)} :=
  @MindFormal.Awareness.unrecognized_interval_measurable_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E bar cue carriers a b

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: B,C are the existing complete box and load-family
certificate. E: hH places the full read window inside E.horizon and every box/input/noise margin
is explicit. Sufficient absence uses strictly negative upper meaning margins; an interval pays
the common bill once. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `bar`, `role`, `cue`, `carriers`.
Existing source: Awareness.firstRole_bracket_event. -/
@[clause "23.7"]
theorem result_23_7_time_bracket
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : Ω → MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) (role : MindFormal.Awareness.Role) (cue : Fin N)
      (carriers : Finset (Fin N)) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              Min.min (MindFormal.Awareness.comparisonFirstRole C bar Bool.true role cue carriers ω) (WithTop.some H) ≤
                  Min.min (MindFormal.Awareness.firstRole E role cue carriers bar ω) (WithTop.some H) ∧
                Min.min (MindFormal.Awareness.firstRole E role cue carriers bar ω) (WithTop.some H) ≤
                    Min.min (MindFormal.Awareness.comparisonFirstRole C bar Bool.false role cue carriers ω)
                      (WithTop.some H) ∧
                  (MindFormal.Awareness.firstRole E role cue carriers bar ω ≤ WithTop.some H →
                      MindFormal.Awareness.comparisonFirstRole C bar Bool.true role cue carriers ω ≤
                        MindFormal.Awareness.firstRole E role cue carriers bar ω) ∧
                    (MindFormal.Awareness.comparisonFirstRole C bar Bool.false role cue carriers ω ≤ WithTop.some H →
                      MindFormal.Awareness.firstRole E role cue carriers bar ω ≤
                        MindFormal.Awareness.comparisonFirstRole C bar Bool.false role cue carriers ω) :=
  @MindFormal.Awareness.firstRole_bracket_event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar role cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: B,C are the existing complete box and load-family
certificate. E: hH places the full read window inside E.horizon and every box/input/noise margin
is explicit. Sufficient absence uses strictly negative upper meaning margins; an interval pays
the common bill once. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `bar`. Existing source:
Awareness.meaning_enclosure_own. -/
@[clause "23.7"]
theorem result_23_7_meaning_enclosure
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : Ω → MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 - B.errorProbability ≤ E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                ∀ (i : Fin N),
                  (C ω).reference i t - (C ω).activityError i t - bar ≤ MindFormal.Awareness.margin E ω bar t i ∧
                    MindFormal.Awareness.margin E ω bar t i ≤ (C ω).reference i t + (C ω).activityError i t - bar :=
  @MindFormal.Awareness.meaning_enclosure_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: B,C are the existing complete box and load-family
certificate. E: hH places the full read window inside E.horizon and every box/input/noise margin
is explicit. Sufficient absence uses strictly negative upper meaning margins; an interval pays
the common bill once. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `bar`, `I`, `time`, `ht`, `cue`,
`carriers`. Existing source: Awareness.unrecognized_probability_own. -/
@[clause "23.7"]
theorem result_23_7_unrecognized_lower
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : Ω → MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) {I : Type u_5} (time : I → ℝ)
      (ht : ∀ (k : I), time k ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (cue : Fin N) (carriers : Finset (Fin N)) :
    have lower : Set Ω :=
        {ω : Ω |
          ∀ (k : I),
            OfNat.ofNat 0 ≤ (C ω).reference cue (time k) - (C ω).activityError cue (time k) - bar ∧
              ∀ i ∈ carriers, (C ω).reference i (time k) + (C ω).activityError i (time k) - bar < OfNat.ofNat 0};
      have upper : Set Ω :=
        {ω : Ω |
          ∀ (k : I),
            OfNat.ofNat 0 ≤ (C ω).reference cue (time k) + (C ω).activityError cue (time k) - bar ∧
              ∀ i ∈ carriers, (C ω).reference i (time k) - (C ω).activityError i (time k) - bar < OfNat.ofNat 0};
      have actual : Set Ω :=
        {ω : Ω | ∀ (k : I), MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar (time k))};
      Max.max (OfNat.ofNat 0) (E.ground.μ.real lower - B.errorProbability) ≤ E.ground.μ.real actual ∧
        E.ground.μ.real actual ≤ Min.min (OfNat.ofNat 1) (E.ground.μ.real upper + B.errorProbability) :=
  @MindFormal.Awareness.unrecognized_probability_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar I time ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: B,C are the existing complete box and load-family
certificate. E: hH places the full read window inside E.horizon and every box/input/noise margin
is explicit. Sufficient absence uses strictly negative upper meaning margins; an interval pays
the common bill once. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `H`, `B`, `C`, `hH`, `bar`, `I`, `time`, `ht`, `cue`,
`carriers`. Existing source: Awareness.unrecognized_probability_own. -/
@[clause "23.7"]
theorem result_23_7_unrecognized_upper
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {E : MindFormal.StateExperiment Ω N n T Λ J} {H : NNReal} (B : MindFormal.OwnBox E H)
      (C : Ω → MindFormal.LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) {I : Type u_5} (time : I → ℝ)
      (ht : ∀ (k : I), time k ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (cue : Fin N) (carriers : Finset (Fin N)) :
    have lower : Set Ω :=
        {ω : Ω |
          ∀ (k : I),
            OfNat.ofNat 0 ≤ (C ω).reference cue (time k) - (C ω).activityError cue (time k) - bar ∧
              ∀ i ∈ carriers, (C ω).reference i (time k) + (C ω).activityError i (time k) - bar < OfNat.ofNat 0};
      have upper : Set Ω :=
        {ω : Ω |
          ∀ (k : I),
            OfNat.ofNat 0 ≤ (C ω).reference cue (time k) + (C ω).activityError cue (time k) - bar ∧
              ∀ i ∈ carriers, (C ω).reference i (time k) - (C ω).activityError i (time k) - bar < OfNat.ofNat 0};
      have actual : Set Ω :=
        {ω : Ω | ∀ (k : I), MindFormal.Awareness.unrecognized cue carriers (MindFormal.Awareness.margin E ω bar (time k))};
      Max.max (OfNat.ofNat 0) (E.ground.μ.real lower - B.errorProbability) ≤ E.ground.μ.real actual ∧
        E.ground.μ.real actual ≤ Min.min (OfNat.ofNat 1) (E.ground.μ.real upper + B.errorProbability) :=
  @MindFormal.Awareness.unrecognized_probability_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E H B C hH bar I time ht cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: iso supplies the original isolated own-noise
experiments on the same underlying measurable space, with their separate preparations and reads.
This theorem is about the minimum of isolated times and constructs no interacting group. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`,
`_inst_3`, `J`, `_inst_4`, `iso`, `bar`, `role`, `cue`, `carriers`, `ω`, `H`. Existing source:
Awareness.soloTime_le_iff. -/
@[clause "23.7" 16]
theorem result_23_7_soloTime_le_iff
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A]
      {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_4 : Fintype J]
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J) (bar : A → ℝ)
      (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω)
      (H : NNReal) :
    MindFormal.Awareness.soloTime iso bar role cue carriers ω ≤ WithTop.some H ↔
        ∃ (a : A),
          ∃ t ≤ H,
            OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                (MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal) :=
  @MindFormal.Awareness.soloTime_le_iff Ω A _inst _inst_1 N n T Λ _inst_2 _inst_3 J _inst_4 iso bar role cue carriers ω H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: E is an arbitrary existing own-noise StateExperiment with its completed
ground, causal world and entering preparation; role,cue,carriers,bar and the indicated times
specify the declared instrument. E: the carrier correspondence is valid at each selected read;
fixed carriers are retained throughout first-entry and interval tests, with the displayed
nonnegative/horizon conditions. All native writers, vector values, clocks, races and actual act
returns continue at the ordinary floor. P: runs are the original own-noise experiments.
Different members may witness their entries at different times; the conclusion asserts prior
visits and does not replace concurrent awareness. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`, `_inst_3`, `J`, `_inst_4`, `runs`, `bar`,
`role`, `cue`, `carriers`, `ω`, `H`. Existing source: Awareness.everyone_role_entered_iff. -/
@[clause "23.7" 17]
theorem result_23_7_everyone_role_entered_iff
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4} [_inst_2 : (a : A) → Fintype (T a)]
      [_inst_3 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_4 : Fintype J]
      (runs : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J) (bar : A → ℝ)
      (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω)
      (H : NNReal) :
    (Finset.univ.sup fun (a : A) => MindFormal.Awareness.firstRole (runs a) role (cue a) (carriers a) (bar a) ω) ≤
          WithTop.some H ↔
        ∀ (a : A),
          ∃ t ≤ H,
            OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                (MindFormal.Awareness.margin (runs a) ω (bar a) t.toReal) :=
  @MindFormal.Awareness.everyone_role_entered_iff Ω A _inst _inst_1 N n T Λ _inst_2 _inst_3 J _inst_4 runs bar role cue carriers ω H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`, `_inst_3`,
`H`, `D`, `bar`, `t`, `a`, `cue`, `carriers`. Existing source: Awareness.meaning_reads_group. -/
@[clause "23.7"]
theorem result_23_7_group_reads
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A] {N n : A → ℕ}
      {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)] [_inst_3 : (a : A) → Fintype (Λ a)] {H : ℝ}
      (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : (MindFormal.HorizonTime H).Elem) (a : A)
      (cue : Fin (N a)) (carriers : Finset (Fin (N a))) :
    have m : (i : Fin (N a)) → ℝ := fun (i : Fin (N a)) =>
        MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, i⟩ : (a : A) × Fin (N a));
      (OfNat.ofNat 0 ≤ MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.cue cue carriers m ↔
          (⟨a, cue⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) ∧
        (OfNat.ofNat 0 ≤ MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.meaning cue carriers m ↔
            ∃ i ∈ carriers, (⟨a, i⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) ∧
          (OfNat.ofNat 0 ≤ MindFormal.Awareness.roleMargin MindFormal.Awareness.Role.recognized cue carriers m ↔
            (⟨a, cue⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t ∧
              ∃ i ∈ carriers, (⟨a, i⟩ : (a : A) × Fin (N a)) ∈ MindFormal.Awareness.groupAware D bar t) :=
  @MindFormal.Awareness.meaning_reads_group A _inst _inst_1 N n T Λ _inst_2 _inst_3 H D bar t a cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`, `_inst_3`,
`H`, `D`, `bar`, `t`, `role`, `cue`, `carriers`. Existing source: Awareness.group_role_table. -/
@[clause "23.7"]
theorem result_23_7_group_all_roles
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A] {N n : A → ℕ}
      {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)] [_inst_3 : (a : A) → Fintype (Λ a)] {H : ℝ}
      (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : (MindFormal.HorizonTime H).Elem)
      (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    have m : (a : A) → WithBot ℝ := fun (a : A) =>
        MindFormal.Awareness.roleMargin role (cue a) (carriers a) fun (i : Fin (N a)) =>
          MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, i⟩ : (a : A) × Fin (N a));
      (OfNat.ofNat 0 ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ (a : A), OfNat.ofNat 0 ≤ m a) ∧
        (Finset.univ.sup' Finset.univ_nonempty m < OfNat.ofNat 0 ↔ ∀ (a : A), m a < OfNat.ofNat 0) ∧
          (OfNat.ofNat 0 ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ (a : A), OfNat.ofNat 0 ≤ m a) :=
  @MindFormal.Awareness.group_role_table A _inst _inst_1 N n T Λ _inst_2 _inst_3 H D bar t role cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`, `_inst_3`,
`H`, `D`, `bar`, `t`, `role`, `cue`, `carriers`. Existing source: Awareness.group_role_table. -/
@[clause "23.7"]
theorem result_23_7_group_no_role
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A] {N n : A → ℕ}
      {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)] [_inst_3 : (a : A) → Fintype (Λ a)] {H : ℝ}
      (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : (MindFormal.HorizonTime H).Elem)
      (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    have m : (a : A) → WithBot ℝ := fun (a : A) =>
        MindFormal.Awareness.roleMargin role (cue a) (carriers a) fun (i : Fin (N a)) =>
          MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, i⟩ : (a : A) × Fin (N a));
      (OfNat.ofNat 0 ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ (a : A), OfNat.ofNat 0 ≤ m a) ∧
        (Finset.univ.sup' Finset.univ_nonempty m < OfNat.ofNat 0 ↔ ∀ (a : A), m a < OfNat.ofNat 0) ∧
          (OfNat.ofNat 0 ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ (a : A), OfNat.ofNat 0 ≤ m a) :=
  @MindFormal.Awareness.group_role_table A _inst _inst_1 N n T Λ _inst_2 _inst_3 H D bar t role cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `A`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`, `_inst_2`, `_inst_3`,
`H`, `D`, `bar`, `t`, `role`, `cue`, `carriers`. Existing source: Awareness.group_role_table. -/
@[clause "23.7"]
theorem result_23_7_group_any_role
    {A : Type u_1} [_inst : Fintype A] [_inst_1 : Nonempty A] {N n : A → ℕ}
      {T : A → Type u_2} {Λ : A → Type u_3} [_inst_2 : (a : A) → Fintype (T a)] [_inst_3 : (a : A) → Fintype (Λ a)] {H : ℝ}
      (D : MindFormal.PhysicalGroupData A H N n T Λ) (bar : A → ℝ) (t : (MindFormal.HorizonTime H).Elem)
      (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    have m : (a : A) → WithBot ℝ := fun (a : A) =>
        MindFormal.Awareness.roleMargin role (cue a) (carriers a) fun (i : Fin (N a)) =>
          MindFormal.Awareness.groupHistoryMargin D bar t (⟨a, i⟩ : (a : A) × Fin (N a));
      (OfNat.ofNat 0 ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ (a : A), OfNat.ofNat 0 ≤ m a) ∧
        (Finset.univ.sup' Finset.univ_nonempty m < OfNat.ofNat 0 ↔ ∀ (a : A), m a < OfNat.ofNat 0) ∧
          (OfNat.ofNat 0 ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ (a : A), OfNat.ofNat 0 ≤ m a) :=
  @MindFormal.Awareness.group_role_table A _inst _inst_1 N n T Λ _inst_2 _inst_3 H D bar t role cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `bar`, `role`, `cue`, `carriers`, `ω`, `H`. Existing
source: Awareness.groupAnyTime_le_iff. -/
@[clause "23.7"]
theorem result_23_7_group_any_time
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ) (role : MindFormal.Awareness.Role)
      (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : NNReal) :
    MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some H ↔
        ∃ t ≤ H,
          ∃ (a : A),
            OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                (MindFormal.Awareness.groupActivityMargin E bar t ω a) :=
  @MindFormal.Awareness.groupAnyTime_le_iff Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E bar role cue carriers ω H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `bar`, `role`, `cue`, `carriers`, `ω`, `H`. Existing
source: Awareness.groupAllTime_le_iff. -/
@[clause "23.7"]
theorem result_23_7_group_all_time
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ) (role : MindFormal.Awareness.Role)
      (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : NNReal) :
    MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some H ↔
        ∃ t ≤ H,
          ∀ (a : A),
            OfNat.ofNat 0 ≤
              MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                (MindFormal.Awareness.groupActivityMargin E bar t ω a) :=
  @MindFormal.Awareness.groupAllTime_le_iff Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E bar role cue carriers ω H

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `iso`, `bar`, `role`, `cue`, `carriers`, `ω`.
Existing source: Awareness.group_earlier_iff. -/
@[clause "23.7"]
theorem result_23_7_earlier_any
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (bar : A → ℝ) (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a)))
      (ω : Ω) :
    (MindFormal.Awareness.groupAnyTime E bar role cue carriers ω <
            MindFormal.Awareness.soloTime iso bar role cue carriers ω ↔
          ∃ (t : NNReal),
            WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω ∧
              ∃ (a : A),
                OfNat.ofNat 0 ≤
                  MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                    (MindFormal.Awareness.groupActivityMargin E bar t ω a)) ∧
        (MindFormal.Awareness.groupAllTime E bar role cue carriers ω <
            MindFormal.Awareness.soloTime iso bar role cue carriers ω ↔
          ∃ (t : NNReal),
            WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω ∧
              ∀ (a : A),
                OfNat.ofNat 0 ≤
                  MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                    (MindFormal.Awareness.groupActivityMargin E bar t ω a)) :=
  @MindFormal.Awareness.group_earlier_iff Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E iso bar role cue carriers ω

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `iso`, `bar`, `role`, `cue`, `carriers`, `ω`.
Existing source: Awareness.group_earlier_iff. -/
@[clause "23.7"]
theorem result_23_7_earlier_all
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (bar : A → ℝ) (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a)))
      (ω : Ω) :
    (MindFormal.Awareness.groupAnyTime E bar role cue carriers ω <
            MindFormal.Awareness.soloTime iso bar role cue carriers ω ↔
          ∃ (t : NNReal),
            WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω ∧
              ∃ (a : A),
                OfNat.ofNat 0 ≤
                  MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                    (MindFormal.Awareness.groupActivityMargin E bar t ω a)) ∧
        (MindFormal.Awareness.groupAllTime E bar role cue carriers ω <
            MindFormal.Awareness.soloTime iso bar role cue carriers ω ↔
          ∃ (t : NNReal),
            WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω ∧
              ∀ (a : A),
                OfNat.ofNat 0 ≤
                  MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                    (MindFormal.Awareness.groupActivityMargin E bar t ω a)) :=
  @MindFormal.Awareness.group_earlier_iff Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E iso bar role cue carriers ω

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `iso`, `hμ`, `B`, `C`, `hH`. Existing source:
Awareness.coupled_isolated_margin_event. -/
@[clause "23.7"]
theorem result_23_7_joint_margin_event
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (hμ : ∀ (a : A), (iso a).ground.μ = E.ground.μ) (B : (a : A) → MindFormal.OwnBox (iso a) H)
      (C : (a : A) → Ω → MindFormal.LoadComparison (B a)) (hH : ∀ (a : A), H ≤ (iso a).horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                      ∑ a : A,
                        ∑ i : Fin (N a),
                          OfNat.ofNat 2 *
                            Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal))) +
                    ∑ a : A, (B a).errorProbability) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ t ≤ H,
                  ∀ (a : A) (i : Fin (N a)),
                    (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a i ≤
                          MindFormal.Awareness.groupActivityMargin E bar t ω a i ∧
                        MindFormal.Awareness.groupActivityMargin E bar t ω a i ≤
                          MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω t.toReal a i) ∧
                      MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.false t.toReal i ≤
                          MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ∧
                        MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ≤
                          MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true t.toReal i) ∧
                ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                  (∀ t ≤ H,
                      (∀ s ≤ t,
                          ∀ (a : A),
                            MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                (MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true s.toReal) <
                              OfNat.ofNat 0) →
                        ((∀ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω) ∧
                          ((∃ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω)) ∧
                    ((∀ s ≤ H,
                        ∀ (a : A),
                          MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                              (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                            OfNat.ofNat 0) →
                      WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω) :=
  @MindFormal.Awareness.coupled_isolated_margin_event Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds iso hμ B C hH

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `iso`, `hμ`, `B`, `C`, `hH`. Existing source:
Awareness.coupled_isolated_margin_event. -/
@[clause "23.7"]
theorem result_23_7_earlier_all_certificate
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (hμ : ∀ (a : A), (iso a).ground.μ = E.ground.μ) (B : (a : A) → MindFormal.OwnBox (iso a) H)
      (C : (a : A) → Ω → MindFormal.LoadComparison (B a)) (hH : ∀ (a : A), H ≤ (iso a).horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                      ∑ a : A,
                        ∑ i : Fin (N a),
                          OfNat.ofNat 2 *
                            Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal))) +
                    ∑ a : A, (B a).errorProbability) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ t ≤ H,
                  ∀ (a : A) (i : Fin (N a)),
                    (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a i ≤
                          MindFormal.Awareness.groupActivityMargin E bar t ω a i ∧
                        MindFormal.Awareness.groupActivityMargin E bar t ω a i ≤
                          MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω t.toReal a i) ∧
                      MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.false t.toReal i ≤
                          MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ∧
                        MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ≤
                          MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true t.toReal i) ∧
                ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                  (∀ t ≤ H,
                      (∀ s ≤ t,
                          ∀ (a : A),
                            MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                (MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true s.toReal) <
                              OfNat.ofNat 0) →
                        ((∀ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω) ∧
                          ((∃ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω)) ∧
                    ((∀ s ≤ H,
                        ∀ (a : A),
                          MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                              (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                            OfNat.ofNat 0) →
                      WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω) :=
  @MindFormal.Awareness.coupled_isolated_margin_event Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds iso hμ B C hH

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `iso`, `hμ`, `B`, `C`, `hH`. Existing source:
Awareness.coupled_isolated_margin_event. -/
@[clause "23.7"]
theorem result_23_7_earlier_any_certificate
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (hμ : ∀ (a : A), (iso a).ground.μ = E.ground.μ) (B : (a : A) → MindFormal.OwnBox (iso a) H)
      (C : (a : A) → Ω → MindFormal.LoadComparison (B a)) (hH : ∀ (a : A), H ≤ (iso a).horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                      ∑ a : A,
                        ∑ i : Fin (N a),
                          OfNat.ofNat 2 *
                            Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal))) +
                    ∑ a : A, (B a).errorProbability) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ t ≤ H,
                  ∀ (a : A) (i : Fin (N a)),
                    (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a i ≤
                          MindFormal.Awareness.groupActivityMargin E bar t ω a i ∧
                        MindFormal.Awareness.groupActivityMargin E bar t ω a i ≤
                          MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω t.toReal a i) ∧
                      MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.false t.toReal i ≤
                          MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ∧
                        MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ≤
                          MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true t.toReal i) ∧
                ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                  (∀ t ≤ H,
                      (∀ s ≤ t,
                          ∀ (a : A),
                            MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                (MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true s.toReal) <
                              OfNat.ofNat 0) →
                        ((∀ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω) ∧
                          ((∃ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω)) ∧
                    ((∀ s ≤ H,
                        ∀ (a : A),
                          MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                              (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                            OfNat.ofNat 0) →
                      WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω) :=
  @MindFormal.Awareness.coupled_isolated_margin_event Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds iso hμ B C hH

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`. Existing source: Awareness.group_absence_certificate. -/
@[clause "23.7"]
theorem result_23_7_group_absence
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                    ∑ a : A,
                      ∑ i : Fin (N a),
                        OfNat.ofNat 2 *
                          Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal)))) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                (∀ s ≤ H,
                    ∀ (a : A),
                      MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                          (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                        OfNat.ofNat 0) →
                  WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω :=
  @MindFormal.Awareness.group_absence_certificate Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `I`, `time`, `recipients`, `cue`, `carriers`. Existing
source: Awareness.unrecognized_probability_group. -/
@[clause "23.7"]
theorem result_23_7_group_unrecognized_lower
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      {I : Type u_6} (time : I → (MindFormal.HorizonTime H.toReal).Elem) (recipients : Finset A) (cue : (a : A) → Fin (N a))
      (carriers : (a : A) → Finset (Fin (N a))) :
    have price : ℝ :=
        q +
          ∑ a : A,
            ∑ i : Fin (N a),
              OfNat.ofNat 2 * Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal)));
      have lower : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              OfNat.ofNat 0 ≤ MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω (time k).val a (cue a) ∧
                ∀ i ∈ carriers a,
                  MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω (time k).val a i < OfNat.ofNat 0};
      have upper : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              OfNat.ofNat 0 ≤ MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω (time k).val a (cue a) ∧
                ∀ i ∈ carriers a,
                  MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω (time k).val a i < OfNat.ofNat 0};
      have actual : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              MindFormal.Awareness.unrecognized (cue a) (carriers a) fun (i : Fin (N a)) =>
                MindFormal.mindActivity (DFunLike.coe (((E.data.globalData ω).toFinite H).path a) (time k)).val i - bar a};
      Max.max (OfNat.ofNat 0) (E.ground.μ.real lower - price) ≤ E.ground.μ.real actual ∧
        E.ground.μ.real actual ≤ Min.min (OfNat.ofNat 1) (E.ground.μ.real upper + price) :=
  @MindFormal.Awareness.unrecognized_probability_group Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds I time recipients cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `I`, `time`, `recipients`, `cue`, `carriers`. Existing
source: Awareness.unrecognized_probability_group. -/
@[clause "23.7"]
theorem result_23_7_group_unrecognized_upper
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      {I : Type u_6} (time : I → (MindFormal.HorizonTime H.toReal).Elem) (recipients : Finset A) (cue : (a : A) → Fin (N a))
      (carriers : (a : A) → Finset (Fin (N a))) :
    have price : ℝ :=
        q +
          ∑ a : A,
            ∑ i : Fin (N a),
              OfNat.ofNat 2 * Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal)));
      have lower : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              OfNat.ofNat 0 ≤ MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω (time k).val a (cue a) ∧
                ∀ i ∈ carriers a,
                  MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω (time k).val a i < OfNat.ofNat 0};
      have upper : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              OfNat.ofNat 0 ≤ MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω (time k).val a (cue a) ∧
                ∀ i ∈ carriers a,
                  MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω (time k).val a i < OfNat.ofNat 0};
      have actual : Set Ω :=
        {ω : Ω |
          ∀ a ∈ recipients,
            ∀ (k : I),
              MindFormal.Awareness.unrecognized (cue a) (carriers a) fun (i : Fin (N a)) =>
                MindFormal.mindActivity (DFunLike.coe (((E.data.globalData ω).toFinite H).path a) (time k)).val i - bar a};
      Max.max (OfNat.ofNat 0) (E.ground.μ.real lower - price) ≤ E.ground.μ.real actual ∧
        E.ground.μ.real actual ≤ Min.min (OfNat.ofNat 1) (E.ground.μ.real upper + price) :=
  @MindFormal.Awareness.unrecognized_probability_group Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds I time recipients cue carriers

end

section
attribute [local instance] Classical.propDecidable
/-- 23.7; ORDER L33. P: the existing finite nonempty heterogeneous group, original member reads,
valid cue/meaning correspondences, probability ground and selected observation/deadline define
the instrument. E: every displayed positive loading allowance, integrable complete target
envelope, common exceptional-set price, fixed carrier interval, isolated experiment/measure
identification and own-box horizon is retained. Strict negative upper margins are required for
absence; first simultaneous entry uses one actual common time. This is the constructed
constant-loading group and is entry-only for the Claim's universal several-mind assertion. Named
parameters and hypotheses: `Ω`, `_inst`, `J`, `_inst_1`, `A`, `_inst_2`, `_inst_3`, `Ns`, `ns`,
`Ts`, `Λs`, `_inst_4`, `_inst_5`, `E`, `bar`, `cue`, `carriers`, `recipients`, `a`, `b`.
Existing source: Awareness.unrecognized_interval_measurable_group. -/
@[clause "23.7"]
theorem result_23_7_group_interval_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      {J : Type u_2} [_inst_1 : Fintype J] {A : Type u_3} [_inst_2 : Fintype A] [_inst_3 : Nonempty A] {Ns ns : A → ℕ}
      {Ts : A → Type u_4} {Λs : A → Type u_5} [_inst_4 : (a : A) → Fintype (Ts a)] [_inst_5 : (a : A) → Fintype (Λs a)]
      (E : MindFormal.AdmittedGroup Ω A Ns ns Ts Λs J) (bar : A → ℝ) (cue : (a : A) → Fin (Ns a))
      (carriers : (a : A) → Finset (Fin (Ns a))) (recipients : Finset A) (a b : NNReal) :
    MeasurableSet
        {ω : Ω |
          ∀ k ∈ recipients,
            ∀ t ∈ Set.Icc a b,
              MindFormal.Awareness.unrecognized (cue k) (carriers k) (MindFormal.Awareness.groupActivityMargin E bar t ω k)} :=
  @MindFormal.Awareness.unrecognized_interval_measurable_group Ω _inst J _inst_1 A _inst_2 _inst_3 Ns ns Ts Λs _inst_4 _inst_5 E bar cue carriers recipients a b

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `G`, `i`, `b`, `t`,
`ht`, `d`. Existing source: ProjectedHistory.vector_equation. -/
@[clause "23.10" 1]
theorem result_23_10_vector_equation
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} (G : MindFormal.PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ)
      {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (d : D) :
    (MindFormal.ProjectedHistory.vector G i b t).ofLp d =
        ((MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)).ofLp d +
            ∫ (s : ℝ) in OfNat.ofNat 0..t,
              (MindFormal.ProjectedHistory.vectorForcing G i b s).ofLp d -
                MindFormal.ProjectedHistory.loss G i s * (MindFormal.ProjectedHistory.vector G i b s).ofLp d) +
          (MindFormal.ProjectedHistory.vectorNoise G i b t).ofLp d :=
  @MindFormal.ProjectedHistory.vector_equation N n T Λ _inst _inst_1 D G i b t ht d

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `G`, `i`, `b`, `t`.
Existing source: ProjectedHistory.vectorForcing_eq. -/
@[clause "23.10" 2]
theorem result_23_10_vectorForcing_eq
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} (G : MindFormal.PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ)
      (t : ℝ) :
    MindFormal.ProjectedHistory.vectorForcing G i b t =
        (G.gain t * ((OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i)) •
          MindFormal.ProjectedHistory.presenceVector G b t :=
  @MindFormal.ProjectedHistory.vectorForcing_eq N n T Λ _inst _inst_1 D G i b t

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `G`, `i`,
`b`, `t`, `ht`. Existing source: ProjectedHistory.vector_history. -/
@[clause "23.10" 3]
theorem result_23_10_vector_history
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] (G : MindFormal.PhysicalGlobalData N n T Λ) (i : Fin N)
      (b : D → Fin N → ℝ) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) :
    MindFormal.ProjectedHistory.vector G i b t =
        (MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t •
              MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0) +
            ∫ (s : ℝ) in OfNat.ofNat 0..t,
              MindFormal.doseKernel (MindFormal.ProjectedHistory.loss G i) t s •
                MindFormal.ProjectedHistory.vectorForcing G i b s) +
          (MindFormal.ProjectedHistory.vectorNoise G i b t -
            ∫ (s : ℝ) in OfNat.ofNat 0..t,
              (MindFormal.doseKernel (MindFormal.ProjectedHistory.loss G i) t s * MindFormal.ProjectedHistory.loss G i s) •
                MindFormal.ProjectedHistory.vectorNoise G i b s) :=
  @MindFormal.ProjectedHistory.vector_history N n T Λ _inst _inst_1 D _inst_2 G i b t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`,
`_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`, `allowance`, `ht`, `hb`. Existing source:
ProjectedHistory.vector_bill_own. -/
@[clause "23.10" 4]
theorem result_23_10_vector_bill_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vector G i b t‖ ≤
        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
              ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ +
            MindFormal.forcingBill (MindFormal.ProjectedHistory.loss G i) (MindFormal.ProjectedHistory.vectorForcing G i b)
              t +
          OfNat.ofNat 2 * allowance :=
  @MindFormal.ProjectedHistory.vector_bill_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance ht hb

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`,
`_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`. Existing source:
ProjectedHistory.own_forcing_norm. -/
@[clause "23.10" 5]
theorem result_23_10_own_forcing_norm
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vectorForcing G i b t‖ =
        G.gain t * |(OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i| *
          ‖MindFormal.ProjectedHistory.presenceVector G b t‖ :=
  @MindFormal.ProjectedHistory.own_forcing_norm N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`,
`_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`, `allowance`, `ℓ`, `ht`, `hb`, `hf`. Existing
source: ProjectedHistory.vector_approx_own. -/
@[clause "23.10" 6]
theorem result_23_10_vector_approx_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance ℓ : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hf :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          |(OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i s + G.data.β * G.x s i| *
              ‖MindFormal.ProjectedHistory.presenceVector G b s‖ ≤
            G.data.β * G.x s i * ℓ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vector G i b t‖ ≤
        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
              ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ +
            ℓ * (OfNat.ofNat 1 - MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t) +
          OfNat.ofNat 2 * allowance :=
  @MindFormal.ProjectedHistory.vector_approx_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance ℓ ht hb hf

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `Ω`, `J`, `_inst_2`,
`_inst_3`, `E`, `ω`, `i`, `t`, `α`, `ht`, `hα`. Existing source:
ProjectedHistory.residence_dose_own. -/
@[clause "23.10" 7]
theorem result_23_10_residence_dose_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {Ω : Type u_3} {J : Type u_4} [_inst_2 : MeasurableSpace Ω] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) {t α : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hα : OfNat.ofNat 0 < α) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      E.mind.β * E.mind.gain (OfNat.ofNat 0) * α * MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t ≤
        ∫ (s : ℝ) in OfNat.ofNat 0..t, MindFormal.ProjectedHistory.loss G i s :=
  @MindFormal.ProjectedHistory.residence_dose_own N n T Λ _inst _inst_1 Ω J _inst_2 _inst_3 E ω i t α ht hα

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant.  Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`,
`_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`, `α`, `allowance`, `ht`, `hα`, `hb`. Existing
source: ProjectedHistory.residence_ceiling_own. -/
@[clause "23.10" 8]
theorem result_23_10_residence_ceiling_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t α allowance : ℝ} (ht : OfNat.ofNat 0 ≤ t) (hα : OfNat.ofNat 0 < α)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vector G i b t‖ ≤
        Real.exp
                (-(E.mind.β * E.mind.gain (OfNat.ofNat 0) * α) *
                  MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t) *
              ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ +
            MindFormal.forcingBill (MindFormal.ProjectedHistory.loss G i) (MindFormal.ProjectedHistory.vectorForcing G i b)
              t +
          OfNat.ofNat 2 * allowance :=
  @MindFormal.ProjectedHistory.residence_ceiling_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t α allowance ht hα hb

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: the
forcing ceiling plus twice the allowance is strictly below need; the positive-initial and
zero-initial branches are kept separately. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`,
`_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`,
`α`, `allowance`, `force`, `need`, `ht`, `hα`, `hb`, `hf`, `hg`. Existing source:
ProjectedHistory.survival_conditions_own. -/
@[clause "23.10" 9]
theorem result_23_10_survival
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t α allowance force need : ℝ} (ht : OfNat.ofNat 0 ≤ t) (hα : OfNat.ofNat 0 < α)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hf :
        MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i)
            (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) i b) t ≤
          force)
      (hg : force + OfNat.ofNat 2 * allowance < need) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have c : ℝ := E.mind.β * E.mind.gain (OfNat.ofNat 0) * α;
      have o : ℝ := MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t;
      have initial : ℝ := ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖;
      (OfNat.ofNat 0 < initial →
          need ≤ ‖MindFormal.ProjectedHistory.vector G i b t‖ →
            o ≤ Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) / c) ∧
        (OfNat.ofNat 0 < initial →
            Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) < OfNat.ofNat 0 →
              ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) ∧
          (initial = OfNat.ofNat 0 → ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) :=
  @MindFormal.ProjectedHistory.survival_conditions_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t α allowance force need ht hα hb hf hg

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: the
forcing ceiling plus twice the allowance is strictly below need; the positive-initial and
zero-initial branches are kept separately. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`,
`_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`,
`α`, `allowance`, `force`, `need`, `ht`, `hα`, `hb`, `hf`, `hg`. Existing source:
ProjectedHistory.survival_conditions_own. -/
@[clause "23.10" 10]
theorem result_23_10_negative_log
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t α allowance force need : ℝ} (ht : OfNat.ofNat 0 ≤ t) (hα : OfNat.ofNat 0 < α)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hf :
        MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i)
            (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) i b) t ≤
          force)
      (hg : force + OfNat.ofNat 2 * allowance < need) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have c : ℝ := E.mind.β * E.mind.gain (OfNat.ofNat 0) * α;
      have o : ℝ := MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t;
      have initial : ℝ := ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖;
      (OfNat.ofNat 0 < initial →
          need ≤ ‖MindFormal.ProjectedHistory.vector G i b t‖ →
            o ≤ Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) / c) ∧
        (OfNat.ofNat 0 < initial →
            Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) < OfNat.ofNat 0 →
              ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) ∧
          (initial = OfNat.ofNat 0 → ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) :=
  @MindFormal.ProjectedHistory.survival_conditions_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t α allowance force need ht hα hb hf hg

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: the
forcing ceiling plus twice the allowance is strictly below need; the positive-initial and
zero-initial branches are kept separately. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`,
`_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`,
`α`, `allowance`, `force`, `need`, `ht`, `hα`, `hb`, `hf`, `hg`. Existing source:
ProjectedHistory.survival_conditions_own. -/
@[clause "23.10" 11]
theorem result_23_10_zero_initial
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t α allowance force need : ℝ} (ht : OfNat.ofNat 0 ≤ t) (hα : OfNat.ofNat 0 < α)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hf :
        MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i)
            (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) i b) t ≤
          force)
      (hg : force + OfNat.ofNat 2 * allowance < need) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have c : ℝ := E.mind.β * E.mind.gain (OfNat.ofNat 0) * α;
      have o : ℝ := MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t;
      have initial : ℝ := ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖;
      (OfNat.ofNat 0 < initial →
          need ≤ ‖MindFormal.ProjectedHistory.vector G i b t‖ →
            o ≤ Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) / c) ∧
        (OfNat.ofNat 0 < initial →
            Real.log (initial / (need - (force + OfNat.ofNat 2 * allowance))) < OfNat.ofNat 0 →
              ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) ∧
          (initial = OfNat.ofNat 0 → ‖MindFormal.ProjectedHistory.vector G i b t‖ < need) :=
  @MindFormal.ProjectedHistory.survival_conditions_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t α allowance force need ht hα hb hf hg

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. The
hypothesis hn names the requested actual recovered norm in this necessary-condition implication,
not an assumed derivation of recovery. Named parameters and hypotheses: `N`, `n`, `T`, `Λ`,
`_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`, `_inst_4`, `E`, `ω`, `i`, `b`, `t`,
`allowance`, `need`, `ht`, `hb`, `hn`. Existing source: ProjectedHistory.vector_necessary_own. -/
@[clause "23.10" 12]
theorem result_23_10_vector_necessary_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hn : need ≤ ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) i b t‖) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      Max.max (OfNat.ofNat 0)
          (need -
              MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
                ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ -
            OfNat.ofNat 2 * allowance) ≤
        MindFormal.forcingBill (MindFormal.ProjectedHistory.loss G i) (MindFormal.ProjectedHistory.vectorForcing G i b) t :=
  @MindFormal.ProjectedHistory.vector_necessary_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance need ht hb hn

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: S is any deterministic submodule of the finite Euclidean content space.
This is the abstract coordinate-existence assertion, including zero rank; it assumes no learned
rank or future co-occurrence. Named parameters and hypotheses: `C`, `_inst`, `S`. Existing
source: orthogonal_projection_coordinates_exists. -/
@[clause "23.10" 13]
theorem result_23_10_orthogonal_projection_coordinates_exists
    {C : Type u_1} [_inst : Fintype C]
      (S : Submodule ℝ (EuclideanSpace ℝ C)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ ↥Sᗮ)) ℝ ↥Sᗮ),
        ∀ (z : EuclideanSpace ℝ C),
          ‖WithLp.toLp (OfNat.ofNat 2) fun (d : Fin (Module.finrank ℝ ↥Sᗮ)) =>
                ∑ j : C, (DFunLike.coe b d).val.ofLp j * z.ofLp j‖ =
            ‖DFunLike.coe Sᗮ.orthogonalProjectionOnto z‖ :=
  @MindFormal.orthogonal_projection_coordinates_exists C _inst S

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: H is
within the original horizon, the positive allowance and stopped combined loading bound are
explicit. A zero combined loading has zero tail price even with nonzero original coordinate
loadings. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `a`, `H`, `hH`, `allowance`, `σ`, `ha`. Existing source:
StateExperiment.linearNoise_tail. -/
@[clause "23.10" 14]
theorem result_23_10_linearNoise_tail
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (a : MindFormal.CoordinateIndex (Fin N) n T Λ → ℝ) {H : NNReal}
      (hH : H ≤ E.horizon) {allowance σ : ℝ} (ha : OfNat.ofNat 0 < allowance) :
    E.ground.μ.real {ω : Ω | (∃ t ≤ H, allowance ≤ |E.linearNoise a t ω|) ∧ E.LinearLoadingBound a H σ ω} ≤
        MindFormal.ItoFiltration.projectedNoisePrice allowance σ H :=
  @MindFormal.StateExperiment.linearNoise_tail Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E a H hH allowance σ ha

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: the
measurable enclosure has the stated unconditional probability; every requested row loading bound
holds there, every allowance is positive, and H is within the original horizon. No independence
or conditioning on enclosure success is used. Named parameters and hypotheses: `N`, `n`, `T`,
`Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `R`, `_inst_3`, `_inst_4`, `_inst_5`, `E`,
`receiver`, `b`, `H`, `hH`, `allowance`, `σ`, `ha`, `enclosure`, `hm`, `ε`, `he`, `hl`. Existing
source: ProjectedHistory.vector_allowance_event_own. -/
@[clause "23.10" 15]
theorem result_23_10_vector_allowance_event_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} {R : Type u_6}
      [_inst_3 : MeasurableSpace Ω] [_inst_4 : Fintype J] [_inst_5 : Fintype R] (E : MindFormal.StateExperiment Ω N n T Λ J)
      (receiver : R → Fin N) (b : R → D → Fin N → ℝ) {H : NNReal} (hH : H ≤ E.horizon) (allowance σ : R → D → ℝ)
      (ha : ∀ (r : R) (d : D), OfNat.ofNat 0 < allowance r d) (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
      (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      (hl :
        ∀ ω ∈ enclosure,
          ∀ (r : R) (d : D),
            E.LinearLoadingBound (MindFormal.ProjectedHistory.rowFunctional (receiver r) (b r d)) H (σ r d) ω) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 -
                  Min.min (OfNat.ofNat 1)
                    (ε + ∑ rd : R × D, MindFormal.ItoFiltration.projectedNoisePrice (allowance rd.1 rd.2) (σ rd.1 rd.2) H) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ (r : R),
                  ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                    ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) (receiver r) (b r) t‖ ≤
                        √(∑ d : D, allowance r d ^ OfNat.ofNat 2) ∧
                      ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) (receiver r) (b r) t‖ ≤
                        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (E.supportHistory ω) (receiver r)) t *
                              ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) (receiver r) (b r) (OfNat.ofNat 0)‖ +
                            MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) (receiver r))
                              (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) (receiver r) (b r)) t +
                          OfNat.ofNat 2 * √(∑ d : D, allowance r d ^ OfNat.ofNat 2) :=
  @MindFormal.ProjectedHistory.vector_allowance_event_own N n T Λ _inst _inst_1 D _inst_2 Ω J R _inst_3 _inst_4 _inst_5 E receiver b H hH allowance σ ha enclosure hm ε he hl

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: same
instance, ground, world and horizon; h0/h1 are the entry's common deterministic additive
innovation loading, starts differ only in the specified transverse rows and the first actual
activity stays in S. Agreement includes actual inputs, focus, regulators and both native
histories. These matched innovations are the Claim's own scope, not an added corner. Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `Ω`, `J`, `_inst_2`,
`_inst_3`, `E`, `E'`, `hm`, `hg`, `hH`, `hworld`, `w`, `hs`, `S`, `hw`, `f`, `h0`, `h1`.
Existing source: SilentTwin.silent_twin_own. -/
@[clause "23.10" 16]
theorem result_23_10_silent_twin_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {Ω : Type u_3} {J : Type u_4} [_inst_2 : MeasurableSpace Ω] [_inst_3 : Fintype J]
      (E E' : MindFormal.StateExperiment Ω N n T Λ J) (hm : E'.mind = E.mind) (hg : E'.ground = E.ground)
      (hH : E'.horizon = E.horizon) (hworld : E'.world.world = E.world.world) (w : Ω → Fin N → Fin N → ℝ)
      (hs : ∀ (ω : Ω), (E'.start.state ω).val = MindFormal.ProjectedWriter.shift (E.start.state ω).val (w ω))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hw : ∀ (ω : Ω) (i : Fin N), WithLp.toLp (OfNat.ofNat 2) (w ω i) ∈ Sᗮ)
      (f :
        MindFormal.CoordinateIndex (Fin N) n T Λ →
          J →
            ↥(MeasureTheory.Lp ℝ (OfNat.ofNat 2)
                (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) E.horizon.toReal))))
      (h0 :
        ∀ (c : MindFormal.CoordinateIndex (Fin N) n T Λ) (j : J),
          ∀ᵐ (ω : Ω) ∂E.ground.μ,
            ∀ᵐ (s : NNReal) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
              E.ownLoading ω s.toReal c j = (f c j).val.cast s.toReal)
      (h1 :
        ∀ (c : MindFormal.CoordinateIndex (Fin N) n T Λ) (j : J),
          ∀ᵐ (ω : Ω) ∂E.ground.μ,
            ∀ᵐ (s : NNReal) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
              E'.ownLoading ω s.toReal c j = (f c j).val.cast s.toReal) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (H : NNReal),
          (∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal, WithLp.toLp (OfNat.ofNat 2) ((E.supportHistory ω).x t) ∈ S) →
            MindFormal.SilentTwin.Agreement (E.supportHistory ω) (E'.supportHistory ω) H (w ω) :=
  @MindFormal.SilentTwin.silent_twin_own N n T Λ _inst _inst_1 Ω J _inst_2 _inst_3 E E' hm hg hH hworld w hs S hw f h0 h1

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: E is the original own-noise StateExperiment, or G its complete original
physical realization, with its native preparation, causal returns, ordinary floor and all
writers and races; the deterministic subspace and fixed finite projection coordinates select a
comparison, including a zero-dimensional complement. E: the displayed nonnegative time, positive
awareness bar, projected-noise allowance and forcing conditions are exactly the entry's named
conditions for this conclusion. No presences, values, gains or acts are held constant. E: h is
the complete silent agreement established by silent_twin_own, ht is the stated interval
membership. This directly reads the row component from the already proved agreement. Named
parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `G`, `G'`, `H`, `w`, `h`,
`t`, `ht`, `i`, `j`. Existing source: SilentTwin.Agreement.row. -/
@[clause "23.10" 17]
theorem result_23_10_row
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ]
      {G G' : MindFormal.PhysicalGlobalData N n T Λ} {H : NNReal} {w : Fin N → Fin N → ℝ}
      (h : MindFormal.SilentTwin.Agreement G G' H w) {t : ℝ} (ht : t ∈ Set.Icc (OfNat.ofNat 0) H.toReal) (i j : Fin N) :
    MindFormal.mindRelation (DFunLike.coe G'.state t) i j - MindFormal.mindRelation (DFunLike.coe G.state t) i j =
        Real.exp (-∫ (s : ℝ) in OfNat.ofNat 0..t, G.gain s * (G.data.β * G.x s i)) * w i j :=
  @MindFormal.SilentTwin.Agreement.row N n T Λ _inst _inst_1 G G' H w h t ht i j

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: c is a nonzero prepared contrast and G,hG the existing completed
probability ground of the explicit admitted three-content instance. Its matched positive
innovations, causal world, ordinary floor, vector values and native races are the constructed
example; the subspace and records are conclusions, not assumptions. E: nonnegative or strictly
positive times are used exactly as displayed. This is a prepared distinction, with no
acquisition claim. Named parameters and hypotheses: `Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing
source: SilentExample.prepared_silent_loss. -/
@[clause "23.10" 18]
theorem result_23_10_prepared_subspace
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        (∀ (t : ℝ),
            OfNat.ofNat 0 ≤ t →
              WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).x t) ∈
                  MindFormal.SilentExample.senderSpace ∧
                WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).p t) ∈
                  MindFormal.SilentExample.senderSpace) ∧
          (∀ (H : NNReal),
              MindFormal.SilentTwin.Agreement ((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω)
                ((MindFormal.SilentExample.experiment c G hG).supportHistory ω) H
                (MindFormal.SilentExample.preparation c)) ∧
            ∀ (t : ℝ),
              OfNat.ofNat 0 ≤ t →
                have R : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω;
                have R' : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment c G hG).supportHistory ω;
                have contrast : ℝ :=
                  MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (1 : Fin 3) -
                    MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (2 : Fin 3);
                contrast =
                    OfNat.ofNat 2 * c *
                      Real.exp
                        (-∫ (s : ℝ) in OfNat.ofNat 0..t,
                            MindFormal.ProjectedHistory.loss R (0 : Fin 3) s) ∧
                  (OfNat.ofNat 0 < t → |contrast| < |OfNat.ofNat 2 * c|) :=
  @MindFormal.SilentExample.prepared_silent_loss Ω _inst c hc G hG

/-- 23.10; ORDER L33. P: c is a nonzero prepared contrast and G,hG the existing completed
probability ground of the explicit admitted three-content instance. Its matched positive
innovations, causal world, ordinary floor, vector values and native races are the constructed
example; the subspace and records are conclusions, not assumptions. E: nonnegative or strictly
positive times are used exactly as displayed. This is a prepared distinction, with no
acquisition claim. Named parameters and hypotheses: `Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing
source: SilentExample.prepared_silent_loss. -/
@[clause "23.10" 19]
theorem result_23_10_prepared_presence
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        (∀ (t : ℝ),
            OfNat.ofNat 0 ≤ t →
              WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).x t) ∈
                  MindFormal.SilentExample.senderSpace ∧
                WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).p t) ∈
                  MindFormal.SilentExample.senderSpace) ∧
          (∀ (H : NNReal),
              MindFormal.SilentTwin.Agreement ((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω)
                ((MindFormal.SilentExample.experiment c G hG).supportHistory ω) H
                (MindFormal.SilentExample.preparation c)) ∧
            ∀ (t : ℝ),
              OfNat.ofNat 0 ≤ t →
                have R : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω;
                have R' : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment c G hG).supportHistory ω;
                have contrast : ℝ :=
                  MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (1 : Fin 3) -
                    MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (2 : Fin 3);
                contrast =
                    OfNat.ofNat 2 * c *
                      Real.exp
                        (-∫ (s : ℝ) in OfNat.ofNat 0..t,
                            MindFormal.ProjectedHistory.loss R (0 : Fin 3) s) ∧
                  (OfNat.ofNat 0 < t → |contrast| < |OfNat.ofNat 2 * c|) :=
  @MindFormal.SilentExample.prepared_silent_loss Ω _inst c hc G hG

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: c is a nonzero prepared contrast and G,hG the existing completed
probability ground of the explicit admitted three-content instance. Its matched positive
innovations, causal world, ordinary floor, vector values and native races are the constructed
example; the subspace and records are conclusions, not assumptions. E: nonnegative or strictly
positive times are used exactly as displayed. This is a prepared distinction, with no
acquisition claim. Named parameters and hypotheses: `Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing
source: SilentExample.prepared_silent_loss. -/
@[clause "23.10" 20]
theorem result_23_10_prepared_records
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        (∀ (t : ℝ),
            OfNat.ofNat 0 ≤ t →
              WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).x t) ∈
                  MindFormal.SilentExample.senderSpace ∧
                WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).p t) ∈
                  MindFormal.SilentExample.senderSpace) ∧
          (∀ (H : NNReal),
              MindFormal.SilentTwin.Agreement ((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω)
                ((MindFormal.SilentExample.experiment c G hG).supportHistory ω) H
                (MindFormal.SilentExample.preparation c)) ∧
            ∀ (t : ℝ),
              OfNat.ofNat 0 ≤ t →
                have R : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω;
                have R' : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment c G hG).supportHistory ω;
                have contrast : ℝ :=
                  MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (1 : Fin 3) -
                    MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (2 : Fin 3);
                contrast =
                    OfNat.ofNat 2 * c *
                      Real.exp
                        (-∫ (s : ℝ) in OfNat.ofNat 0..t,
                            MindFormal.ProjectedHistory.loss R (0 : Fin 3) s) ∧
                  (OfNat.ofNat 0 < t → |contrast| < |OfNat.ofNat 2 * c|) :=
  @MindFormal.SilentExample.prepared_silent_loss Ω _inst c hc G hG

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: c is a nonzero prepared contrast and G,hG the existing completed
probability ground of the explicit admitted three-content instance. Its matched positive
innovations, causal world, ordinary floor, vector values and native races are the constructed
example; the subspace and records are conclusions, not assumptions. E: nonnegative or strictly
positive times are used exactly as displayed. This is a prepared distinction, with no
acquisition claim. Named parameters and hypotheses: `Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing
source: SilentExample.prepared_silent_loss. -/
@[clause "23.10" 21]
theorem result_23_10_prepared_contrast
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        (∀ (t : ℝ),
            OfNat.ofNat 0 ≤ t →
              WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).x t) ∈
                  MindFormal.SilentExample.senderSpace ∧
                WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).p t) ∈
                  MindFormal.SilentExample.senderSpace) ∧
          (∀ (H : NNReal),
              MindFormal.SilentTwin.Agreement ((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω)
                ((MindFormal.SilentExample.experiment c G hG).supportHistory ω) H
                (MindFormal.SilentExample.preparation c)) ∧
            ∀ (t : ℝ),
              OfNat.ofNat 0 ≤ t →
                have R : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω;
                have R' : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment c G hG).supportHistory ω;
                have contrast : ℝ :=
                  MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (1 : Fin 3) -
                    MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (2 : Fin 3);
                contrast =
                    OfNat.ofNat 2 * c *
                      Real.exp
                        (-∫ (s : ℝ) in OfNat.ofNat 0..t,
                            MindFormal.ProjectedHistory.loss R (0 : Fin 3) s) ∧
                  (OfNat.ofNat 0 < t → |contrast| < |OfNat.ofNat 2 * c|) :=
  @MindFormal.SilentExample.prepared_silent_loss Ω _inst c hc G hG

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: c is a nonzero prepared contrast and G,hG the existing completed
probability ground of the explicit admitted three-content instance. Its matched positive
innovations, causal world, ordinary floor, vector values and native races are the constructed
example; the subspace and records are conclusions, not assumptions. E: nonnegative or strictly
positive times are used exactly as displayed. This is a prepared distinction, with no
acquisition claim. Named parameters and hypotheses: `Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing
source: SilentExample.prepared_silent_loss. -/
@[clause "23.10" 22]
theorem result_23_10_prepared_strict_loss
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        (∀ (t : ℝ),
            OfNat.ofNat 0 ≤ t →
              WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).x t) ∈
                  MindFormal.SilentExample.senderSpace ∧
                WithLp.toLp (OfNat.ofNat 2)
                    (((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω).p t) ∈
                  MindFormal.SilentExample.senderSpace) ∧
          (∀ (H : NNReal),
              MindFormal.SilentTwin.Agreement ((MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω)
                ((MindFormal.SilentExample.experiment c G hG).supportHistory ω) H
                (MindFormal.SilentExample.preparation c)) ∧
            ∀ (t : ℝ),
              OfNat.ofNat 0 ≤ t →
                have R : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment (OfNat.ofNat 0) G hG).supportHistory ω;
                have R' : MindFormal.PhysicalGlobalData (OfNat.ofNat 3) (OfNat.ofNat 1) Unit Unit :=
                  (MindFormal.SilentExample.experiment c G hG).supportHistory ω;
                have contrast : ℝ :=
                  MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (1 : Fin 3) -
                    MindFormal.mindRelation (DFunLike.coe R'.state t) (0 : Fin 3)
                      (2 : Fin 3);
                contrast =
                    OfNat.ofNat 2 * c *
                      Real.exp
                        (-∫ (s : ℝ) in OfNat.ofNat 0..t,
                            MindFormal.ProjectedHistory.loss R (0 : Fin 3) s) ∧
                  (OfNat.ofNat 0 < t → |contrast| < |OfNat.ofNat 2 * c|) :=
  @MindFormal.SilentExample.prepared_silent_loss Ω _inst c hc G hG

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: c is the nonzero prepared sender contrast, and G,hG the existing completed
ground of the same admitted positive-noise example. Its full native continuation supplies this
time ordering; no holding of its gain or activity is assumed. Named parameters and hypotheses:
`Ω`, `_inst`, `c`, `hc`, `G`, `hG`. Existing source: SilentExample.prepared_contrast_antitone. -/
@[clause "23.10" 23]
theorem result_23_10_prepared_contrast_antitone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] (c : ℝ)
      (hc : c ≠ OfNat.ofNat 0) (G : MindFormal.EquationGround Ω Unit) (hG : MindFormal.CompletedEquationGround G) :
    ∀ᵐ (ω : Ω) ∂G.μ,
        AntitoneOn
          (fun (t : ℝ) =>
            |MindFormal.mindRelation (DFunLike.coe ((MindFormal.SilentExample.experiment c G hG).supportHistory ω).state t)
                  (0 : Fin 3) (1 : Fin 3) -
                MindFormal.mindRelation
                  (DFunLike.coe ((MindFormal.SilentExample.experiment c G hG).supportHistory ω).state t)
                  (0 : Fin 3) (2 : Fin 3)|)
          (Set.Ici (OfNat.ofNat 0)) :=
  @MindFormal.SilentExample.prepared_contrast_antitone Ω _inst c hc G hG

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants. E: the stored-row norm bound is the indicated complete certificate at this
target step; probe_from_learning supplies it from the original learning run. Named parameters
and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `G`, `G'`, `hd`, `S`, `R`, `W`, `K`,
`other`, `z`, `Z`, `t`, `hz`, `hZ`, `hK`, `inputs`, `Lψ`, `hψ`, `hI`, `hbill`, `i`. Existing
source: ProjectedProbe.target_bound. -/
@[clause "23.10" 24]
theorem result_23_10_target_bound
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G G' : MindFormal.PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N)) (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ)
      (z : EuclideanSpace ℝ (Fin N)) {Z t : ℝ} (hz : z ∈ Sᗮ) (hZ : ‖z‖ ≤ Z)
      (hK : ∀ (j : Fin N), ‖DFunLike.coe Sᗮ.orthogonalProjectionOnto (WithLp.toLp (OfNat.ofNat 2) (W j))‖ ≤ K j)
      (inputs : Set ℝ) (Lψ : NNReal) (hψ : LipschitzOnWith Lψ G.data.transform.ψ inputs)
      (hI : ∀ (j : Fin N), MindFormal.ProjectedProbe.raw G t j ∈ inputs ∧ MindFormal.ProjectedProbe.raw G' t j ∈ inputs)
      (hbill :
        ∀ (j : Fin N),
          |MindFormal.ProjectedProbe.raw G t j - MindFormal.ProjectedProbe.raw G' t j -
                  Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) (W j)) z -
                ∑ k : ↥R, W j k.val * (G.x t k.val - G'.x t k.val)| ≤
            other j)
      (i : Fin N) :
    |G.target i t - G'.target i t| ≤
        Lψ.toReal / G.data.activity.σ * (Z * ∑ j : Fin N, K j + ∑ j : Fin N, other j) +
          (Lψ.toReal / G.data.activity.σ * ∑ j : Fin N, ∑ k : ↥R, |W j k.val|) *
            ‖fun (k : ↥R) => G.x t k.val - G'.x t k.val‖ :=
  @MindFormal.ProjectedProbe.target_bound N n T Λ _inst _inst_1 G G' hd S R W K other z Z t hz hZ hK inputs Lψ hψ hI hbill i

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants.  Named parameters and hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`,
`G`, `G'`, `hd`, `S`, `R`, `W`, `K`, `other`, `a`, `H`, `Z`, `d₀`, `ha`, `hH`, `hd₀`, `z`, `hz`,
`hZ`, `hK`, `inputs`, `Lψ`, `hψ`, `hI`, `hbill`, `hdriver`, `hstart`, `s`. Existing source:
ProjectedProbe.probe_comparison. -/
@[clause "23.10" 25]
theorem result_23_10_probe_comparison
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] (G G' : MindFormal.PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : Finset (Fin N)) (W : Fin N → Fin N → ℝ) (K other : Fin N → ℝ)
      {a H Z d₀ : ℝ} (ha : OfNat.ofNat 0 ≤ a) (hH : OfNat.ofNat 0 ≤ H) (hd₀ : OfNat.ofNat 0 ≤ d₀)
      (z : (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin N))
      (hz : ∀ (s : (MindFormal.HorizonTime H).Elem), z s ∈ Sᗮ) (hZ : ∀ (s : (MindFormal.HorizonTime H).Elem), ‖z s‖ ≤ Z)
      (hK : ∀ (j : Fin N), ‖DFunLike.coe Sᗮ.orthogonalProjectionOnto (WithLp.toLp (OfNat.ofNat 2) (W j))‖ ≤ K j)
      (inputs : Set ℝ) (Lψ : NNReal) (hψ : LipschitzOnWith Lψ G.data.transform.ψ inputs)
      (hI :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          MindFormal.ProjectedProbe.raw G (a + s.val) j ∈ inputs ∧ MindFormal.ProjectedProbe.raw G' (a + s.val) j ∈ inputs)
      (hbill :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          |MindFormal.ProjectedProbe.raw G (a + s.val) j - MindFormal.ProjectedProbe.raw G' (a + s.val) j -
                  Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) (W j)) (z s) -
                ∑ k : ↥R, W j k.val * (G.x (a + s.val) k.val - G'.x (a + s.val) k.val)| ≤
            other j)
      (hdriver :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (i : ↥R),
          DFunLike.coe G.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G.driver a.toNNReal (Sum.inr (Sum.inl i.val)) =
            DFunLike.coe G'.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G'.driver a.toNNReal (Sum.inr (Sum.inl i.val)))
      (hstart : ‖fun (i : ↥R) => G.x a i.val - G'.x a i.val‖ ≤ d₀) (s : (MindFormal.HorizonTime H).Elem) :
    ‖fun (i : ↥R) => G.x (a + s.val) i.val - G'.x (a + s.val) i.val‖ ≤
        d₀ *
            Real.exp
              (G.data.activity.ν * (MindFormal.ProjectedProbe.feedback Lψ.toReal G.data.activity.σ R W - OfNat.ofNat 1) *
                s.val) +
          MindFormal.ProjectedProbe.offset Lψ.toReal G.data.activity.σ Z K other *
            MindFormal.probeFactor G.data.activity.ν (MindFormal.ProjectedProbe.feedback Lψ.toReal G.data.activity.σ R W)
              s.val :=
  @MindFormal.ProjectedProbe.probe_comparison N n T Λ _inst _inst_1 G G' hd S R W K other a H Z d₀ ha hH hd₀ z hz hZ hK inputs Lψ hψ hI hbill hdriver hstart s

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: x,y,bound,alpha,mu are the actual compared scalar read and requested
margin. E: hb is the already established difference estimate and hm the entry's strict bound
below twice the margin. This is an exclusion implication, not a supplied noise or dynamics law.
Named parameters and hypotheses: `x`, `y`, `bound`, `α`, `μ`, `hb`, `hmargin`. Existing source:
ProjectedProbe.selective_exclusion. -/
@[clause "23.10" 26]
theorem result_23_10_selective_exclusion
    {x y bound α μ : ℝ} (hb : |x - y| ≤ bound)
      (hmargin : bound < OfNat.ofNat 2 * μ) :
    ¬(α + μ ≤ x ∧ y ≤ α - μ) :=
  @MindFormal.ProjectedProbe.selective_exclusion x y bound α μ hb hmargin

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants.  Named parameters and hypotheses: `Ω`, `D`, `J`, `_inst`, `_inst_1`,
`_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `E`, `ω`, `G`, `G'`, `hd`, `hdata`, `S`,
`b`, `R`, `allowance`, `other`, `a`, `H`, `Z`, `d₀`, `ha`, `hH`, `hd₀`, `hb`, `z`, `hz`, `hZ`,
`inputs`, `Lψ`, `hψ`, `hI`, `hbill`, `hdriver`, `hstart`, `s`. Existing source:
ProjectedProbe.probe_from_learning. -/
@[clause "23.10" 27]
theorem result_23_10_probe_from_learning
    {Ω : Type u_1} {D : Type u_2} {J : Type u_3}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype D] [_inst_2 : Fintype J] {N n : ℕ} {T : Type u_4} {Λ : Type u_5}
      [_inst_3 : Fintype T] [_inst_4 : Fintype Λ] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω)
      (G G' : MindFormal.PhysicalGlobalData N n T Λ) (hd : G'.data = G.data) (hdata : G.data = (E.supportHistory ω).data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ ↥Sᗮ) (R : Finset (Fin N))
      (allowance other : Fin N → ℝ) {a H Z d₀ : ℝ} (ha : OfNat.ofNat 0 ≤ a) (hH : OfNat.ofNat 0 ≤ H)
      (hd₀ : OfNat.ofNat 0 ≤ d₀)
      (hb :
        ∀ (j : Fin N),
          ∀ s ∈ Set.Icc (OfNat.ofNat 0) a,
            ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) j (fun (d : D) => (DFunLike.coe b d).val.ofLp)
                  s‖ ≤
              allowance j)
      (z : (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin N))
      (hz : ∀ (s : (MindFormal.HorizonTime H).Elem), z s ∈ Sᗮ) (hZ : ∀ (s : (MindFormal.HorizonTime H).Elem), ‖z s‖ ≤ Z)
      (inputs : Set ℝ) (Lψ : NNReal) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
      (hI :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          MindFormal.ProjectedProbe.raw G (a + s.val) j ∈ inputs ∧ MindFormal.ProjectedProbe.raw G' (a + s.val) j ∈ inputs)
      (hbill :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          |MindFormal.ProjectedProbe.raw G (a + s.val) j - MindFormal.ProjectedProbe.raw G' (a + s.val) j -
                  Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) ((E.supportHistory ω).W a j)) (z s) -
                ∑ k : ↥R, (E.supportHistory ω).W a j k.val * (G.x (a + s.val) k.val - G'.x (a + s.val) k.val)| ≤
            other j)
      (hdriver :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (i : ↥R),
          DFunLike.coe G.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G.driver a.toNNReal (Sum.inr (Sum.inl i.val)) =
            DFunLike.coe G'.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G'.driver a.toNNReal (Sum.inr (Sum.inl i.val)))
      (hstart : ‖fun (i : ↥R) => G.x a i.val - G'.x a i.val‖ ≤ d₀) (s : (MindFormal.HorizonTime H).Elem) :
    have L : ℝ := MindFormal.ProjectedProbe.feedback Lψ.toReal E.mind.activity.σ R ((E.supportHistory ω).W a);
      have Δ : ℝ :=
        MindFormal.ProjectedProbe.offset Lψ.toReal E.mind.activity.σ Z
          (MindFormal.ProjectedProbe.storedBill E ω (fun (d : D) => (DFunLike.coe b d).val.ofLp) allowance a) other;
      have bound : ℝ :=
        d₀ * Real.exp (E.mind.activity.ν * (L - OfNat.ofNat 1) * s.val) +
          Δ * MindFormal.probeFactor E.mind.activity.ν L s.val;
      ‖fun (i : ↥R) => G.x (a + s.val) i.val - G'.x (a + s.val) i.val‖ ≤ bound ∧
        ∀ (i : ↥R) (α μ : ℝ), bound < OfNat.ofNat 2 * μ → ¬(α + μ ≤ G.x (a + s.val) i.val ∧ G'.x (a + s.val) i.val ≤ α - μ) :=
  @MindFormal.ProjectedProbe.probe_from_learning Ω D J _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 E ω G G' hd hdata S b R allowance other a H Z d₀ ha hH hd₀ hb z hz hZ inputs Lψ hψ hI hbill hdriver hstart s

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants. E: the strict 2*mu test applies to each listed meaning receiver; semantic
correspondence and cue awareness remain the separately declared valid read. Named parameters and
hypotheses: `Ω`, `D`, `J`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`,
`_inst_4`, `E`, `ω`, `G`, `G'`, `hd`, `hdata`, `S`, `b`, `R`, `allowance`, `other`, `a`, `H`,
`Z`, `d₀`, `ha`, `hH`, `hd₀`, `hb`, `z`, `hz`, `hZ`, `inputs`, `Lψ`, `hψ`, `hI`, `hbill`,
`hdriver`, `hstart`, `s`. Existing source: ProjectedProbe.probe_from_learning. -/
@[clause "23.10" 28]
theorem result_23_10_learning_selective_exclusion
    {Ω : Type u_1} {D : Type u_2} {J : Type u_3}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype D] [_inst_2 : Fintype J] {N n : ℕ} {T : Type u_4} {Λ : Type u_5}
      [_inst_3 : Fintype T] [_inst_4 : Fintype Λ] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω)
      (G G' : MindFormal.PhysicalGlobalData N n T Λ) (hd : G'.data = G.data) (hdata : G.data = (E.supportHistory ω).data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ ↥Sᗮ) (R : Finset (Fin N))
      (allowance other : Fin N → ℝ) {a H Z d₀ : ℝ} (ha : OfNat.ofNat 0 ≤ a) (hH : OfNat.ofNat 0 ≤ H)
      (hd₀ : OfNat.ofNat 0 ≤ d₀)
      (hb :
        ∀ (j : Fin N),
          ∀ s ∈ Set.Icc (OfNat.ofNat 0) a,
            ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) j (fun (d : D) => (DFunLike.coe b d).val.ofLp)
                  s‖ ≤
              allowance j)
      (z : (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin N))
      (hz : ∀ (s : (MindFormal.HorizonTime H).Elem), z s ∈ Sᗮ) (hZ : ∀ (s : (MindFormal.HorizonTime H).Elem), ‖z s‖ ≤ Z)
      (inputs : Set ℝ) (Lψ : NNReal) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
      (hI :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          MindFormal.ProjectedProbe.raw G (a + s.val) j ∈ inputs ∧ MindFormal.ProjectedProbe.raw G' (a + s.val) j ∈ inputs)
      (hbill :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          |MindFormal.ProjectedProbe.raw G (a + s.val) j - MindFormal.ProjectedProbe.raw G' (a + s.val) j -
                  Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) ((E.supportHistory ω).W a j)) (z s) -
                ∑ k : ↥R, (E.supportHistory ω).W a j k.val * (G.x (a + s.val) k.val - G'.x (a + s.val) k.val)| ≤
            other j)
      (hdriver :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (i : ↥R),
          DFunLike.coe G.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G.driver a.toNNReal (Sum.inr (Sum.inl i.val)) =
            DFunLike.coe G'.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G'.driver a.toNNReal (Sum.inr (Sum.inl i.val)))
      (hstart : ‖fun (i : ↥R) => G.x a i.val - G'.x a i.val‖ ≤ d₀) (s : (MindFormal.HorizonTime H).Elem) :
    have L : ℝ := MindFormal.ProjectedProbe.feedback Lψ.toReal E.mind.activity.σ R ((E.supportHistory ω).W a);
      have Δ : ℝ :=
        MindFormal.ProjectedProbe.offset Lψ.toReal E.mind.activity.σ Z
          (MindFormal.ProjectedProbe.storedBill E ω (fun (d : D) => (DFunLike.coe b d).val.ofLp) allowance a) other;
      have bound : ℝ :=
        d₀ * Real.exp (E.mind.activity.ν * (L - OfNat.ofNat 1) * s.val) +
          Δ * MindFormal.probeFactor E.mind.activity.ν L s.val;
      ‖fun (i : ↥R) => G.x (a + s.val) i.val - G'.x (a + s.val) i.val‖ ≤ bound ∧
        ∀ (i : ↥R) (α μ : ℝ), bound < OfNat.ofNat 2 * μ → ¬(α + μ ≤ G.x (a + s.val) i.val ∧ G'.x (a + s.val) i.val ≤ α - μ) :=
  @MindFormal.ProjectedProbe.probe_from_learning Ω D J _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 E ω G G' hd hdata S b R allowance other a H Z d₀ ha hH hd₀ hb z hz hZ inputs Lψ hψ hI hbill hdriver hstart s

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants. E: h0/h1 specify equal deterministic receiver loadings on the same ground and
horizon. Other coordinates retain their original own noise; no driver equality is assumed as a
primitive. Named parameters and hypotheses: `Ω`, `J`, `_inst`, `_inst_1`, `N`, `n`, `T`, `Λ`,
`_inst_2`, `_inst_3`, `E`, `E'`, `hg`, `hH`, `R`, `f`, `h0`, `h1`. Existing source:
ProjectedProbe.matched_receivers_own. -/
@[clause "23.10" 29]
theorem result_23_10_matched_receivers_own
    {Ω : Type u_1} {J : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype J] {N n : ℕ} {T : Type u_3} {Λ : Type u_4} [_inst_2 : Fintype T] [_inst_3 : Fintype Λ]
      (E E' : MindFormal.StateExperiment Ω N n T Λ J) (hg : E'.ground = E.ground) (hH : E'.horizon = E.horizon)
      (R : Finset (Fin N))
      (f :
        ↥R →
          J →
            ↥(MeasureTheory.Lp ℝ (OfNat.ofNat 2)
                (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (OfNat.ofNat 0) E.horizon.toReal))))
      (h0 :
        ∀ (i : ↥R) (j : J),
          ∀ᵐ (ω : Ω) ∂E.ground.μ,
            ∀ᵐ (s : NNReal) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
              E.ownLoading ω s.toReal (Sum.inr (Sum.inl i.val)) j = (f i j).val.cast s.toReal)
      (h1 :
        ∀ (i : ↥R) (j : J),
          ∀ᵐ (ω : Ω) ∂E.ground.μ,
            ∀ᵐ (s : NNReal) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
              E'.ownLoading ω s.toReal (Sum.inr (Sum.inl i.val)) j = (f i j).val.cast s.toReal) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (a t : NNReal) (i : ↥R),
          DFunLike.coe (E.supportHistory ω).driver t (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe (E.supportHistory ω).driver a (Sum.inr (Sum.inl i.val)) =
            DFunLike.coe (E'.supportHistory ω).driver t (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe (E'.supportHistory ω).driver a (Sum.inr (Sum.inl i.val)) :=
  @MindFormal.ProjectedProbe.matched_receivers_own Ω J _inst _inst_1 N n T Λ _inst_2 _inst_3 E E' hg hH R f h0 h1

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants. E: hH places learning within the original horizon; enclosure measurability,
unconditional mass, projected loading bounds and every full probe bill hold exactly as
displayed. Zero projected loading is free and the common enclosure is charged once. Named
parameters and hypotheses: `Ω`, `D`, `J`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `E`, `G`, `G'`, `hd`, `hdata`, `S`, `b`, `R`, `allowance`, `σ`, `ha`,
`other`, `a`, `hlearn`, `H`, `Z`, `d₀`, `hH`, `hd₀`, `enclosure`, `hm`, `ε`, `he`, `hl`, `z`,
`hz`, `hZ`, `inputs`, `Lψ`, `hψ`, `hI`, `hbill`, `hdriver`, `hstart`. Existing source:
ProjectedProbe.probe_certificate. -/
@[clause "23.10" 30]
theorem result_23_10_probe_certificate
    {Ω : Type u_1} {D : Type u_2} {J : Type u_3} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype D] [_inst_2 : Fintype J] {N n : ℕ} {T : Type u_4} {Λ : Type u_5} [_inst_3 : Fintype T]
      [_inst_4 : Fintype Λ] (E : MindFormal.StateExperiment Ω N n T Λ J) (G G' : Ω → MindFormal.PhysicalGlobalData N n T Λ)
      (hd : ∀ (ω : Ω), (G' ω).data = (G ω).data) (hdata : ∀ (ω : Ω), (G ω).data = (E.supportHistory ω).data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ ↥Sᗮ) (R : Finset (Fin N))
      (allowance σ : Fin N → D → ℝ) (ha : ∀ (j : Fin N) (d : D), OfNat.ofNat 0 < allowance j d) (other : Fin N → ℝ)
      (a : NNReal) (hlearn : a ≤ E.horizon) {H Z d₀ : ℝ} (hH : OfNat.ofNat 0 ≤ H) (hd₀ : OfNat.ofNat 0 ≤ d₀)
      (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ} (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      (hl :
        ∀ ω ∈ enclosure,
          ∀ (j : Fin N) (d : D),
            E.LinearLoadingBound (MindFormal.ProjectedHistory.rowFunctional j (DFunLike.coe b d).val.ofLp) a (σ j d) ω)
      (z : Ω → (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin N))
      (hz : ∀ ω ∈ enclosure, ∀ (s : (MindFormal.HorizonTime H).Elem), z ω s ∈ Sᗮ)
      (hZ : ∀ ω ∈ enclosure, ∀ (s : (MindFormal.HorizonTime H).Elem), ‖z ω s‖ ≤ Z) (inputs : Set ℝ) (Lψ : NNReal)
      (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
      (hI :
        ∀ ω ∈ enclosure,
          ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
            MindFormal.ProjectedProbe.raw (G ω) (a.toReal + s.val) j ∈ inputs ∧
              MindFormal.ProjectedProbe.raw (G' ω) (a.toReal + s.val) j ∈ inputs)
      (hbill :
        ∀ ω ∈ enclosure,
          ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
            |MindFormal.ProjectedProbe.raw (G ω) (a.toReal + s.val) j -
                      MindFormal.ProjectedProbe.raw (G' ω) (a.toReal + s.val) j -
                    Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) ((E.supportHistory ω).W a.toReal j)) (z ω s) -
                  ∑ k : ↥R,
                    (E.supportHistory ω).W a.toReal j k.val *
                      ((G ω).x (a.toReal + s.val) k.val - (G' ω).x (a.toReal + s.val) k.val)| ≤
              other j)
      (hdriver :
        ∀ ω ∈ enclosure,
          ∀ (s : (MindFormal.HorizonTime H).Elem) (i : ↥R),
            DFunLike.coe (G ω).driver (a.toReal + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
                DFunLike.coe (G ω).driver a (Sum.inr (Sum.inl i.val)) =
              DFunLike.coe (G' ω).driver (a.toReal + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
                DFunLike.coe (G' ω).driver a (Sum.inr (Sum.inl i.val)))
      (hstart : ∀ ω ∈ enclosure, ‖fun (i : ↥R) => (G ω).x a.toReal i.val - (G' ω).x a.toReal i.val‖ ≤ d₀) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 -
                  Min.min (OfNat.ofNat 1)
                    (ε +
                      ∑ jd : Fin N × D,
                        MindFormal.ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                (∀ (j : Fin N),
                    ∀ t ∈ Set.Icc (OfNat.ofNat 0) a.toReal,
                      ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) j
                            (fun (d : D) => (DFunLike.coe b d).val.ofLp) t‖ ≤
                        √(∑ d : D, allowance j d ^ OfNat.ofNat 2)) ∧
                  ∀ (s : (MindFormal.HorizonTime H).Elem),
                    have L : ℝ :=
                      MindFormal.ProjectedProbe.feedback Lψ.toReal E.mind.activity.σ R ((E.supportHistory ω).W a.toReal);
                    have K : (j : Fin N) → ℝ :=
                      MindFormal.ProjectedProbe.storedBill E ω (fun (d : D) => (DFunLike.coe b d).val.ofLp)
                        (fun (j : Fin N) => √(∑ d : D, allowance j d ^ OfNat.ofNat 2)) a.toReal;
                    have Δ : ℝ := MindFormal.ProjectedProbe.offset Lψ.toReal E.mind.activity.σ Z K other;
                    have bound : ℝ :=
                      d₀ * Real.exp (E.mind.activity.ν * (L - OfNat.ofNat 1) * s.val) +
                        Δ * MindFormal.probeFactor E.mind.activity.ν L s.val;
                    ‖fun (i : ↥R) => (G ω).x (a.toReal + s.val) i.val - (G' ω).x (a.toReal + s.val) i.val‖ ≤ bound ∧
                      ∀ (i : ↥R) (α μ : ℝ),
                        bound < OfNat.ofNat 2 * μ →
                          ¬(α + μ ≤ (G ω).x (a.toReal + s.val) i.val ∧ (G' ω).x (a.toReal + s.val) i.val ≤ α - μ) :=
  @MindFormal.ProjectedProbe.probe_certificate Ω D J _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 E G G' hd hdata S b R allowance σ ha other a hlearn H Z d₀ hH hd₀ enclosure hm ε he hl z hz hZ inputs Lψ hψ hI hbill hdriver hstart

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the original learning experiment and original two probe continuations,
fixed deterministic subspace, receiver set, actual learned W(a), raw-input enclosure and
Lipschitz transform bound define the read. E: same instance, the entry's matched additive
receiver innovations, complete other-route bill at every probe time, source projection/norm
bounds and entering receiver difference are retained. The feedback coefficient is nu*(L-1);
learned row ceilings are computed from the full forcing and projected-noise bill, not supplied
as free constants. E: hgamma,ho,hgap and the complete forcing, differential-presence, residence
and raw-input certificates are retained. Positive and zero stored-score branches remain as in
the existing theorem; this is occupied time, not a physical first-recognition solution. Named
parameters and hypotheses: `Ω`, `D`, `J`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `E`, `ω`, `G`, `G'`, `hd`, `hdata`, `S`, `b`, `R`, `allowance`, `other`,
`α`, `K`, `rem`, `a`, `H`, `Z`, `d₀`, `γ`, `o`, `L`, `ha`, `hH`, `hd₀`, `hγ`, `ho`, `hα`,
`hγcap`, `hres`, `hK`, `hrem`, `hb`, `z`, `hz`, `hZ`, `inputs`, `Lψ`, `hψ`, `hI`, `hbill`,
`hdriver`, `hstart`, `hfeedback`, `s`. Existing source:
ProjectedProbe.probe_residence_exclusion. -/
@[clause "23.10" 31]
theorem result_23_10_probe_residence_exclusion
    {Ω : Type u_1} {D : Type u_2} {J : Type u_3}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype D] [_inst_2 : Fintype J] {N n : ℕ} {T : Type u_4} {Λ : Type u_5}
      [_inst_3 : Fintype T] [_inst_4 : Fintype Λ] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω)
      (G G' : MindFormal.PhysicalGlobalData N n T Λ) (hd : G'.data = G.data) (hdata : G.data = (E.supportHistory ω).data)
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ ↥Sᗮ) (R : Finset (Fin N))
      (allowance other α K rem : Fin N → ℝ) {a H Z d₀ γ o L : ℝ} (ha : OfNat.ofNat 0 ≤ a) (hH : OfNat.ofNat 0 ≤ H)
      (hd₀ : OfNat.ofNat 0 ≤ d₀) (hγ : OfNat.ofNat 0 < γ) (ho : OfNat.ofNat 0 ≤ o) (hα : ∀ (j : Fin N), OfNat.ofNat 0 < α j)
      (hγcap : ∀ (j : Fin N), γ ≤ E.mind.β * E.mind.gain (OfNat.ofNat 0) * α j)
      (hres : ∀ (j : Fin N), o ≤ MindFormal.awarenessResidence (fun (s : ℝ) => (E.supportHistory ω).x s j) (α j) a)
      (hK :
        ∀ (j : Fin N),
          ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) j (fun (d : D) => (DFunLike.coe b d).val.ofLp)
                (OfNat.ofNat 0)‖ ≤
            K j)
      (hrem :
        ∀ (j : Fin N),
          MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) j)
                (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) j fun (d : D) =>
                  (DFunLike.coe b d).val.ofLp)
                a +
              OfNat.ofNat 2 * allowance j ≤
            rem j)
      (hb :
        ∀ (j : Fin N),
          ∀ s ∈ Set.Icc (OfNat.ofNat 0) a,
            ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) j (fun (d : D) => (DFunLike.coe b d).val.ofLp)
                  s‖ ≤
              allowance j)
      (z : (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin N))
      (hz : ∀ (s : (MindFormal.HorizonTime H).Elem), z s ∈ Sᗮ) (hZ : ∀ (s : (MindFormal.HorizonTime H).Elem), ‖z s‖ ≤ Z)
      (inputs : Set ℝ) (Lψ : NNReal) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
      (hI :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          MindFormal.ProjectedProbe.raw G (a + s.val) j ∈ inputs ∧ MindFormal.ProjectedProbe.raw G' (a + s.val) j ∈ inputs)
      (hbill :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (j : Fin N),
          |MindFormal.ProjectedProbe.raw G (a + s.val) j - MindFormal.ProjectedProbe.raw G' (a + s.val) j -
                  Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) ((E.supportHistory ω).W a j)) (z s) -
                ∑ k : ↥R, (E.supportHistory ω).W a j k.val * (G.x (a + s.val) k.val - G'.x (a + s.val) k.val)| ≤
            other j)
      (hdriver :
        ∀ (s : (MindFormal.HorizonTime H).Elem) (i : ↥R),
          DFunLike.coe G.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G.driver a.toNNReal (Sum.inr (Sum.inl i.val)) =
            DFunLike.coe G'.driver (a + s.val).toNNReal (Sum.inr (Sum.inl i.val)) -
              DFunLike.coe G'.driver a.toNNReal (Sum.inr (Sum.inl i.val)))
      (hstart : ‖fun (i : ↥R) => G.x a i.val - G'.x a i.val‖ ≤ d₀)
      (hfeedback : MindFormal.ProjectedProbe.feedback Lψ.toReal E.mind.activity.σ R ((E.supportHistory ω).W a) ≤ L)
      (s : (MindFormal.HorizonTime H).Elem) :
    have stored : ℝ := Lψ.toReal / E.mind.activity.σ * (Z * ∑ j : Fin N, K j);
      have otherBill : ℝ := MindFormal.ProjectedProbe.offset Lψ.toReal E.mind.activity.σ Z rem other;
      have F : ℝ := MindFormal.probeFactor E.mind.activity.ν L s.val;
      have startBill : ℝ := d₀ * Real.exp (E.mind.activity.ν * (L - OfNat.ofNat 1) * s.val);
      ‖fun (i : ↥R) => G.x (a + s.val) i.val - G'.x (a + s.val) i.val‖ ≤
          startBill + F * (Real.exp (-γ * o) * stored + otherBill) ∧
        ∀ (μ : ℝ),
          have gap : ℝ := OfNat.ofNat 2 * μ - startBill - F * otherBill;
          OfNat.ofNat 0 < s.val →
            OfNat.ofNat 0 < gap →
              stored = OfNat.ofNat 0 ∨
                  OfNat.ofNat 0 < stored ∧ Real.log (F * stored / gap) / γ < o ∨
                    OfNat.ofNat 0 < stored ∧ Real.log (F * stored / gap) < OfNat.ofNat 0 →
                ∀ (i : ↥R) (bar : ℝ), ¬(bar + μ ≤ G.x (a + s.val) i.val ∧ G'.x (a + s.val) i.val ≤ bar - μ) :=
  @MindFormal.ProjectedProbe.probe_residence_exclusion Ω D J _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 E ω G G' hd hdata S b R allowance other α K rem a H Z d₀ γ o L ha hH hd₀ hγ ho hα hγcap hres hK hrem hb z hz hZ inputs Lψ hψ hI hbill hdriver hstart hfeedback s

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `J`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`,
`T`, `Λ`, `_inst_4`, `_inst_5`, `E`, `D`, `_inst_6`, `b`, `H`, `allowance`, `σ`, `ha`, `hrow`,
`enclosure`, `hm`, `ε`, `he`, `Q`, `hQ`. Existing source: ProjectedGroup.joint_event. -/
@[clause "23.10"]
theorem result_23_10_group_rows
    {Ω : Type u_1} {A : Type u_2} {J : Type u_3} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : Fintype J] {N n : A → ℕ} {T : A → Type u_4} {Λ : A → Type u_5}
      [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)] (E : MindFormal.AdmittedGroup Ω A N n T Λ J)
      (D : A → Type u_6) [_inst_6 : (a : A) → Fintype (D a)] (b : (a : A) → D a → Fin (N a) → ℝ) (H : NNReal)
      (allowance σ : (a : A) → Fin (N a) → D a → ℝ)
      (ha : ∀ (a : A) (i : Fin (N a)) (d : D a), OfNat.ofNat 0 < allowance a i d)
      (hrow :
        ∀ (a : A) (i : Fin (N a)) (d : D a),
          ∑ j : J, MindFormal.ProjectedGroup.loading E a i (b a d) j ^ OfNat.ofNat 2 ≤ σ a i d ^ OfNat.ofNat 2)
      (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ} (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      {Q : Ω → Prop} (hQ : ∀ᵐ (ω : Ω) ∂E.ground.μ, Q ω) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 -
                  Min.min (OfNat.ofNat 1)
                    (ε +
                      ∑ p : (a : A) × Fin (N a) × D a,
                        MindFormal.ItoFiltration.projectedNoisePrice (allowance p.fst p.snd.1 p.snd.2)
                          (σ p.fst p.snd.1 p.snd.2) H) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                Q ω ∧
                  (∀ (a : A) (K : NNReal),
                      (fun (c : Bool) => ((E.data.globalData ω).toFinite K).history (a, c)) =
                          ((MindFormal.ProjectedGroup.memberRun E ω a).toFinite K).coupledHistory ∧
                        ((E.data.globalData ω).toFinite K).path a =
                          ((MindFormal.ProjectedGroup.memberRun E ω a).toFinite K).coupledPath) ∧
                    ∀ (a : A) (i : Fin (N a)),
                      ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                        ‖MindFormal.ProjectedHistory.vectorNoise (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) t‖ ≤
                            √(∑ d : D a, allowance a i d ^ OfNat.ofNat 2) ∧
                          ‖MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) t‖ ≤
                            MindFormal.ProjectedGroup.bill E ω a (b a)
                              (fun (i : Fin (N a)) => √(∑ d : D a, allowance a i d ^ OfNat.ofNat 2)) t i :=
  @MindFormal.ProjectedGroup.joint_event Ω A J _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 E D _inst_6 b H allowance σ ha hrow enclosure hm ε he Q hQ

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `J`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`,
`T`, `Λ`, `_inst_4`, `_inst_5`, `E`, `E'`, `hg`, `hl`. Existing source:
ProjectedGroup.matched_protocols. -/
@[clause "23.10"]
theorem result_23_10_group_matched
    {Ω : Type u_1} {A : Type u_2} {J : Type u_3} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : Fintype J] {N n : A → ℕ} {T : A → Type u_4} {Λ : A → Type u_5}
      [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)] (E E' : MindFormal.AdmittedGroup Ω A N n T Λ J)
      (hg : E'.ground = E.ground) (hl : ∀ (a : A), (E'.constant a).matrix = (E.constant a).matrix) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (a : A) (s t : NNReal) (c : MindFormal.CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)),
          DFunLike.coe (MindFormal.ProjectedGroup.memberRun E ω a).driver t c -
              DFunLike.coe (MindFormal.ProjectedGroup.memberRun E ω a).driver s c =
            DFunLike.coe (MindFormal.ProjectedGroup.memberRun E' ω a).driver t c -
              DFunLike.coe (MindFormal.ProjectedGroup.memberRun E' ω a).driver s c :=
  @MindFormal.ProjectedGroup.matched_protocols Ω A J _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 E E' hg hl

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `J`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`,
`T`, `Λ`, `_inst_4`, `_inst_5`, `E`, `D`, `_inst_extra_14`, `b`, `hl`. Existing source:
ProjectedGroup.zero_transverse_retention. -/
@[clause "23.10"]
theorem result_23_10_group_retention
    {Ω : Type u_1} {A : Type u_2} {J : Type u_3}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : Fintype J] {N n : A → ℕ}
      {T : A → Type u_4} {Λ : A → Type u_5} [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (D : A → Type u_6) [_inst_extra_14 : ∀ (a : A), Finite (D a)]
      (b : (a : A) → D a → Fin (N a) → ℝ)
      (hl : ∀ (a : A) (i : Fin (N a)) (d : D a) (j : J), MindFormal.ProjectedGroup.loading E a i (b a d) j = OfNat.ofNat 0) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (a : A) (i : Fin (N a)) (t : ℝ),
          OfNat.ofNat 0 ≤ t →
            (∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
                MindFormal.ProjectedHistory.vectorForcing (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) s =
                  OfNat.ofNat 0) →
              MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) t =
                MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (MindFormal.ProjectedGroup.memberRun E ω a) i)
                    t •
                  MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) (OfNat.ofNat 0) :=
  @MindFormal.ProjectedGroup.zero_transverse_retention Ω A J _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 E D _inst_extra_14 b hl

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `J`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`,
`T`, `Λ`, `_inst_4`, `_inst_5`, `E`, `E'`, `hg`, `D`, `_inst_extra_15`, `b`, `hl`, `hl'`.
Existing source: ProjectedGroup.zero_transverse_two_protocols. -/
@[clause "23.10"]
theorem result_23_10_group_factor
    {Ω : Type u_1} {A : Type u_2} {J : Type u_3}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : Fintype J] {N n : A → ℕ}
      {T : A → Type u_4} {Λ : A → Type u_5} [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)]
      (E E' : MindFormal.AdmittedGroup Ω A N n T Λ J) (hg : E'.ground = E.ground) (D : A → Type u_6)
      [_inst_extra_15 : ∀ (a : A), Finite (D a)] (b : (a : A) → D a → Fin (N a) → ℝ)
      (hl : ∀ (a : A) (i : Fin (N a)) (d : D a) (j : J), MindFormal.ProjectedGroup.loading E a i (b a d) j = OfNat.ofNat 0)
      (hl' :
        ∀ (a : A) (i : Fin (N a)) (d : D a) (j : J), MindFormal.ProjectedGroup.loading E' a i (b a d) j = OfNat.ofNat 0) :
    ∀ᵐ (ω : Ω) ∂E.ground.μ,
        ∀ (a : A) (i : Fin (N a)) (t : ℝ),
          OfNat.ofNat 0 ≤ t →
            (∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
                MindFormal.ProjectedHistory.vectorForcing (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) s =
                  OfNat.ofNat 0) →
              (∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
                  MindFormal.ProjectedHistory.vectorForcing (MindFormal.ProjectedGroup.memberRun E' ω a) i (b a) s =
                    OfNat.ofNat 0) →
                MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E' ω a) i (b a) (OfNat.ofNat 0) =
                    MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) (OfNat.ofNat 0) →
                  MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E' ω a) i (b a) t =
                    Real.exp
                        (-((∫ (s : ℝ) in OfNat.ofNat 0..t,
                              MindFormal.ProjectedHistory.loss (MindFormal.ProjectedGroup.memberRun E' ω a) i s) -
                            ∫ (s : ℝ) in OfNat.ofNat 0..t,
                              MindFormal.ProjectedHistory.loss (MindFormal.ProjectedGroup.memberRun E ω a) i s)) •
                      MindFormal.ProjectedHistory.vector (MindFormal.ProjectedGroup.memberRun E ω a) i (b a) t :=
  @MindFormal.ProjectedGroup.zero_transverse_two_protocols Ω A J _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 E E' hg D _inst_extra_15 b hl hl'

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `J`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`, `N`, `n`,
`T`, `Λ`, `_inst_4`, `_inst_5`, `E`, `E₀`, `E₁`, `hg₀`, `hg₁`, `hload`, `hmind₀`, `hmind₁`, `D`,
`_inst_6`, `S`, `b`, `t₀`, `H`, `hH`, `allowance`, `σ`, `ha`, `hrow`, `R`, `other`, `Z`, `d₀`,
`hd₀`, `z`, `inputs`, `Lψ`, `hψ`, `enclosure`, `hm`, `ε`, `he`, `hz`, `hZ`, `hI`, `hbill`,
`hstart`. Existing source: ProjectedGroup.joint_probe_event. -/
@[clause "23.10"]
theorem result_23_10_group_probe
    {Ω : Type u_1} {A : Type u_2} {J : Type u_3} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] [_inst_3 : Fintype J] {N n : A → ℕ} {T : A → Type u_4} {Λ : A → Type u_5}
      [_inst_4 : (a : A) → Fintype (T a)] [_inst_5 : (a : A) → Fintype (Λ a)]
      (E E₀ E₁ : MindFormal.AdmittedGroup Ω A N n T Λ J) (hg₀ : E₀.ground = E.ground) (hg₁ : E₁.ground = E₀.ground)
      (hload : ∀ (a : A), (E₁.constant a).matrix = (E₀.constant a).matrix) (hmind₀ : E₀.mind = E.mind)
      (hmind₁ : E₁.mind = E₀.mind) (D : A → Type u_6) [_inst_6 : (a : A) → Fintype (D a)]
      (S : (a : A) → Submodule ℝ (EuclideanSpace ℝ (Fin (N a)))) (b : (a : A) → OrthonormalBasis (D a) ℝ ↥(S a)ᗮ)
      (t₀ : NNReal) {H : ℝ} (hH : OfNat.ofNat 0 ≤ H) (allowance σ : (a : A) → Fin (N a) → D a → ℝ)
      (ha : ∀ (a : A) (i : Fin (N a)) (d : D a), OfNat.ofNat 0 < allowance a i d)
      (hrow :
        ∀ (a : A) (i : Fin (N a)) (d : D a),
          ∑ j : J, MindFormal.ProjectedGroup.loading E a i (DFunLike.coe (b a) d).val.ofLp j ^ OfNat.ofNat 2 ≤
            σ a i d ^ OfNat.ofNat 2)
      (R : (a : A) → Finset (Fin (N a))) (other : (a : A) → Fin (N a) → ℝ) (Z d₀ : A → ℝ)
      (hd₀ : ∀ (a : A), OfNat.ofNat 0 ≤ d₀ a)
      (z : Ω → (a : A) → (MindFormal.HorizonTime H).Elem → EuclideanSpace ℝ (Fin (N a))) (inputs : A → Set ℝ)
      (Lψ : A → NNReal) (hψ : ∀ (a : A), LipschitzOnWith (Lψ a) (E.mind a).transform.ψ (inputs a)) (enclosure : Set Ω)
      (hm : MeasurableSet enclosure) {ε : ℝ} (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      (hz : ∀ ω ∈ enclosure, ∀ (a : A) (s : (MindFormal.HorizonTime H).Elem), z ω a s ∈ (S a)ᗮ)
      (hZ : ∀ ω ∈ enclosure, ∀ (a : A) (s : (MindFormal.HorizonTime H).Elem), ‖z ω a s‖ ≤ Z a)
      (hI :
        ∀ ω ∈ enclosure,
          ∀ (a : A) (s : (MindFormal.HorizonTime H).Elem) (j : Fin (N a)),
            MindFormal.ProjectedProbe.raw (MindFormal.ProjectedGroup.memberRun E₀ ω a) (t₀.toReal + s.val) j ∈ inputs a ∧
              MindFormal.ProjectedProbe.raw (MindFormal.ProjectedGroup.memberRun E₁ ω a) (t₀.toReal + s.val) j ∈ inputs a)
      (hbill :
        ∀ ω ∈ enclosure,
          ∀ (a : A) (s : (MindFormal.HorizonTime H).Elem) (j : Fin (N a)),
            |MindFormal.ProjectedProbe.raw (MindFormal.ProjectedGroup.memberRun E₀ ω a) (t₀.toReal + s.val) j -
                      MindFormal.ProjectedProbe.raw (MindFormal.ProjectedGroup.memberRun E₁ ω a) (t₀.toReal + s.val) j -
                    Inner.inner ℝ (WithLp.toLp (OfNat.ofNat 2) ((MindFormal.ProjectedGroup.memberRun E ω a).W t₀.toReal j))
                      (z ω a s) -
                  ∑ k : ↥(R a),
                    (MindFormal.ProjectedGroup.memberRun E ω a).W t₀.toReal j k.val *
                      ((MindFormal.ProjectedGroup.memberRun E₀ ω a).x (t₀.toReal + s.val) k.val -
                        (MindFormal.ProjectedGroup.memberRun E₁ ω a).x (t₀.toReal + s.val) k.val)| ≤
              other a j)
      (hstart :
        ∀ ω ∈ enclosure,
          ∀ (a : A),
            ‖fun (i : ↥(R a)) =>
                (MindFormal.ProjectedGroup.memberRun E₀ ω a).x t₀.toReal i.val -
                  (MindFormal.ProjectedGroup.memberRun E₁ ω a).x t₀.toReal i.val‖ ≤
              d₀ a) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 -
                  Min.min (OfNat.ofNat 1)
                    (ε +
                      ∑ p : (a : A) × Fin (N a) × D a,
                        MindFormal.ItoFiltration.projectedNoisePrice (allowance p.fst p.snd.1 p.snd.2)
                          (σ p.fst p.snd.1 p.snd.2) t₀) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ (a : A) (s : (MindFormal.HorizonTime H).Elem),
                  have L : ℝ :=
                    MindFormal.ProjectedProbe.feedback (Lψ a).toReal (E.mind a).activity.σ (R a)
                      ((MindFormal.ProjectedGroup.memberRun E ω a).W t₀.toReal);
                  have K : (i : Fin (N a)) → ℝ :=
                    MindFormal.ProjectedGroup.bill E ω a (fun (d : D a) => (DFunLike.coe (b a) d).val.ofLp)
                      (fun (i : Fin (N a)) => √(∑ d : D a, allowance a i d ^ OfNat.ofNat 2)) t₀.toReal;
                  have bound : ℝ :=
                    d₀ a * Real.exp ((E.mind a).activity.ν * (L - OfNat.ofNat 1) * s.val) +
                      MindFormal.ProjectedProbe.offset (Lψ a).toReal (E.mind a).activity.σ (Z a) K (other a) *
                        MindFormal.probeFactor (E.mind a).activity.ν L s.val;
                  ‖fun (i : ↥(R a)) =>
                        (MindFormal.ProjectedGroup.memberRun E₀ ω a).x (t₀.toReal + s.val) i.val -
                          (MindFormal.ProjectedGroup.memberRun E₁ ω a).x (t₀.toReal + s.val) i.val‖ ≤
                      bound ∧
                    ∀ (i : ↥(R a)) (bar μ : ℝ),
                      bound < OfNat.ofNat 2 * μ →
                        ¬(bar + μ ≤ (MindFormal.ProjectedGroup.memberRun E₀ ω a).x (t₀.toReal + s.val) i.val ∧
                            (MindFormal.ProjectedGroup.memberRun E₁ ω a).x (t₀.toReal + s.val) i.val ≤ bar - μ) :=
  @MindFormal.ProjectedGroup.joint_probe_event Ω A J _inst _inst_1 _inst_2 _inst_3 N n T Λ _inst_4 _inst_5 E E₀ E₁ hg₀ hg₁ hload hmind₀ hmind₁ D _inst_6 S b t₀ H hH allowance σ ha hrow R other Z d₀ hd₀ z inputs Lψ hψ enclosure hm ε he hz hZ hI hbill hstart

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `iso`, `hμ`, `B`, `C`, `hH`. Existing source:
Awareness.coupled_isolated_margin_event. -/
@[clause "23.10"]
theorem result_23_10_group_earlier_all
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (hμ : ∀ (a : A), (iso a).ground.μ = E.ground.μ) (B : (a : A) → MindFormal.OwnBox (iso a) H)
      (C : (a : A) → Ω → MindFormal.LoadComparison (B a)) (hH : ∀ (a : A), H ≤ (iso a).horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                      ∑ a : A,
                        ∑ i : Fin (N a),
                          OfNat.ofNat 2 *
                            Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal))) +
                    ∑ a : A, (B a).errorProbability) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ t ≤ H,
                  ∀ (a : A) (i : Fin (N a)),
                    (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a i ≤
                          MindFormal.Awareness.groupActivityMargin E bar t ω a i ∧
                        MindFormal.Awareness.groupActivityMargin E bar t ω a i ≤
                          MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω t.toReal a i) ∧
                      MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.false t.toReal i ≤
                          MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ∧
                        MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ≤
                          MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true t.toReal i) ∧
                ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                  (∀ t ≤ H,
                      (∀ s ≤ t,
                          ∀ (a : A),
                            MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                (MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true s.toReal) <
                              OfNat.ofNat 0) →
                        ((∀ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω) ∧
                          ((∃ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω)) ∧
                    ((∀ s ≤ H,
                        ∀ (a : A),
                          MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                              (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                            OfNat.ofNat 0) →
                      WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω) :=
  @MindFormal.Awareness.coupled_isolated_margin_event Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds iso hμ B C hH

end

section
attribute [local instance] Classical.propDecidable
/-- 23.10; ORDER L33. P: the existing constructed finite nonempty heterogeneous group, original
causal member histories, own coefficients and declared subspaces/reads specify the comparison.
E: every displayed projected loading, forcing, common-ground, matched-probe, complete enclosure,
isolated-run and strict role-margin condition is retained; the common enclosure is charged once.
The group is constructed at constant loading; this is entry-only for the universal Claim. Named
parameters and hypotheses: `Ω`, `A`, `_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`,
`_inst_3`, `_inst_4`, `J`, `_inst_5`, `E`, `H`, `b`, `G`, `hb`, `hG`, `hrow`, `bar`, `lo`, `hi`,
`common`, `q`, `hcommon`, `targetBounds`, `iso`, `hμ`, `B`, `C`, `hH`. Existing source:
Awareness.coupled_isolated_margin_event. -/
@[clause "23.10"]
theorem result_23_10_group_earlier_any
    {Ω : Type u_1} {A : Type u_2} [_inst : MeasurableSpace Ω]
      [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3} {Λ : A → Type u_4}
      [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5} [_inst_5 : Fintype J]
      (E : MindFormal.AdmittedGroup Ω A N n T Λ J) (H : NNReal) (b G : (a : A) → Fin (N a) → ℝ)
      (hb : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < b a i) (hG : ∀ (a : A) (i : Fin (N a)), OfNat.ofNat 0 < G a i)
      (hrow :
        ∀ (a : A) (i : Fin (N a)),
          ∑ j : J, (E.constant a).matrix (Sum.inr (Sum.inl i)) j ^ OfNat.ofNat 2 ≤ G a i ^ OfNat.ofNat 2)
      (bar : A → ℝ) (lo hi : Ω → (a : A) → Fin (N a) → ℝ → ℝ) (common : Set Ω) (q : ℝ)
      (hcommon : E.ground.μ.real common ≤ q)
      (targetBounds :
        ∀ ω ∉ common,
          ∀ (a : A) (i : Fin (N a)),
            IntervalIntegrable (lo ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
              IntervalIntegrable (hi ω a i) MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) H.toReal ∧
                ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  lo ω a i s ≤ ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ∧
                    ((E.member a).data.toPhysicalBrownianData.globalData ω).target i s ≤ hi ω a i s)
      (iso : (a : A) → MindFormal.StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
      (hμ : ∀ (a : A), (iso a).ground.μ = E.ground.μ) (B : (a : A) → MindFormal.OwnBox (iso a) H)
      (C : (a : A) → Ω → MindFormal.LoadComparison (B a)) (hH : ∀ (a : A), H ≤ (iso a).horizon) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          OfNat.ofNat 1 -
                Min.min (OfNat.ofNat 1)
                  (q +
                      ∑ a : A,
                        ∑ i : Fin (N a),
                          OfNat.ofNat 2 *
                            Real.exp (-b a i ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (G a i ^ OfNat.ofNat 2 * H.toReal))) +
                    ∑ a : A, (B a).errorProbability) ≤
              E.ground.μ.real good ∧
            ∀ ω ∈ good,
              (∀ t ≤ H,
                  ∀ (a : A) (i : Fin (N a)),
                    (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a i ≤
                          MindFormal.Awareness.groupActivityMargin E bar t ω a i ∧
                        MindFormal.Awareness.groupActivityMargin E bar t ω a i ≤
                          MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω t.toReal a i) ∧
                      MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.false t.toReal i ≤
                          MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ∧
                        MindFormal.Awareness.margin (iso a) ω (bar a) t.toReal i ≤
                          MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true t.toReal i) ∧
                ∀ (role : MindFormal.Awareness.Role) (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))),
                  (∀ t ≤ H,
                      (∀ s ≤ t,
                          ∀ (a : A),
                            MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                (MindFormal.Awareness.comparisonMargin (C a ω) (bar a) Bool.true s.toReal) <
                              OfNat.ofNat 0) →
                        ((∀ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAllTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω) ∧
                          ((∃ (a : A),
                              OfNat.ofNat 0 ≤
                                MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                                  (MindFormal.Awareness.groupComparisonMargin E bar b lo Bool.false ω t.toReal a)) →
                            MindFormal.Awareness.groupAnyTime E bar role cue carriers ω ≤ WithTop.some t ∧
                              WithTop.some t < MindFormal.Awareness.soloTime iso bar role cue carriers ω)) ∧
                    ((∀ s ≤ H,
                        ∀ (a : A),
                          MindFormal.Awareness.roleMargin role (cue a) (carriers a)
                              (MindFormal.Awareness.groupComparisonMargin E bar b hi Bool.true ω s.toReal a) <
                            OfNat.ofNat 0) →
                      WithTop.some H < MindFormal.Awareness.groupAnyTime E bar role cue carriers ω) :=
  @MindFormal.Awareness.coupled_isolated_margin_event Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 E H b G hb hG hrow bar lo hi common q hcommon targetBounds iso hμ B C hH

end

end
end MindFormal


/-! L39b: L39's complete public clauses and their S303 scope readings. -/

noncomputable section
namespace MindFormal
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option linter.style.longLine false
set_option linter.style.whitespace false

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.1; ORDER L39, installed by L39b. occasional separating experience can preserve a distinction
under the complete writer's dose and signed forcing/innovation conditions, with timing as well as
amount relevant.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The full native projected row stays below the distinction ceiling under its dose, signed forcing and
innovation margins; exchanging equal positive joint/separation amounts changes the affine reference
by the strict printed timing term.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `b`, `H`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `ell`, `bill`, `noise`, `ceiling`, `D`, `F`, `z`, `hH`, `hD`, `hF`, `h_ell`, `h_noise`,
`h_signed`, `h_margin`.

`b` is an arbitrary fixed full-row projection; `ell` supplies the nominated binding reference
targets and `bill` the signed remainder budget. The complete forcing is the native projected
writer's full forcing, including the error-correction term. `h_ell,h_signed,h_noise,h_margin` are
exactly integrability, signed forcing, common-origin innovation and finite ceiling conditions, not
the desired preservation conclusion. The projection remains below the ceiling at every time. The
equal positive joint/separating amounts have two different orders, whose strict difference is
`(1-exp(-D))*(1-exp(-F))`. The row's actual other-writer/forcing errors are paid separately; no
recognition event is inferred from a bare relation sign.

S303 scope: The native full-row projection stays below the distinction ceiling under complete signed
forcing/dose/innovation margins. Equal positive joint/separating amounts in opposite orders differ
by (1-exp(-D))(1-exp(-F)) in the affine reference; no recognition event is inferred.

Source proof: MindFormal.separatingPractice_preservation. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 1]
theorem result_23_16_clause_1_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell bill : ℝ → ℝ)
    {H noise ceiling D F z : ℝ} (hH : 0 ≤ H) (hD : 0 < D) (hF : 0 < F)
    (h_ell : IntervalIntegrable (fun s ↦ ProjectedHistory.loss (E.supportHistory ω) i s*ell s) volume 0 H)
    (h_noise : ∀ s ∈ Icc 0 H, |ProjectedHistory.noise (E.supportHistory ω) i b s| ≤ noise)
    (h_signed : ∀ t ∈ Icc 0 H,
      (∫ s in (0 : ℝ)..t,doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
        (ProjectedHistory.forcing (E.supportHistory ω) i b s-
          ProjectedHistory.loss (E.supportHistory ω) i s*ell s)) ≤ bill t)
    (h_margin : ∀ t ∈ Icc 0 H,
      doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t*
          ProjectedHistory.row (E.supportHistory ω) i b 0+
        (∫ s in (0 : ℝ)..t,doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
          ProjectedHistory.loss (E.supportHistory ω) i s*ell s)+bill t+2*noise < ceiling) :
    (∀ t ∈ Icc 0 H, ProjectedHistory.row (E.supportHistory ω) i b t < ceiling) ∧
    bindingCycle D F z < 1-(1-z*Real.exp (-F))*Real.exp (-D) ∧
    (1-(1-z*Real.exp (-F))*Real.exp (-D))-bindingCycle D F z =
      (1-Real.exp (-D))*(1-Real.exp (-F)) := by
  exact @separatingPractice_preservation Ω _ N n T Λ J _ _ _ E ω i b ell bill H noise ceiling D F z
    hH hD hF h_ell h_noise h_signed h_margin

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.2; ORDER L39, installed by L39b. CD20.1.2 is the affine binding reference of the full native
contrast writer.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The full native writer decomposes exactly into its affine binding reference and both complete
remainder terms, and the two reference flows and one-cycle affine map are verified.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `j`, `[MeasurableSpace Ω]`, `[Fintype T]`, `[Fintype
Λ]`, `[Fintype J]`.

E: `scale`, `ell`, `D`, `F`, `z`, `h_scale`.

`scale` is a nonzero normalization of the full row contrast. The decomposition is an identity at
every time: binding loss times the reference error plus both complete remainder terms, including the
full other-predictor error-correction writer. The zero/one affine phase maps and their complete
one-cycle composition are evaluated; no native target or gain is frozen by this reference identity.

S303 scope: CD20.1.2 is the scaled full native writer decomposed into binding reference plus both
complete remainder terms. Derive both zero/one phase flows and their ordered map; the actual gain,
prediction writer, presence and acts remain live.

Source proof: MindFormal.separatingPractice_binding_reference. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 2]
theorem result_23_16_clause_2_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i j : Fin N)
    (scale ell D F z : ℝ) (h_scale : 0 < scale) :
    (∀ s : ℝ,
      assembledDrift E.mind.drift ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j))/scale =
      (ell-(E.supportHistory ω).W s i j/scale)*ProjectedHistory.loss (E.supportHistory ω) i s+
        (1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s j*
          actualError (E.supportHistory ω) i s/scale+
        ProjectedHistory.loss (E.supportHistory ω) i s*((E.supportHistory ω).p s j/scale-ell)) ∧
    (∀ d : ℝ, HasDerivAt (fun d ↦ 1-(1-z)*Real.exp (-d))
      (1-(1-(1-z)*Real.exp (-d))) d) ∧
    (∀ f : ℝ, HasDerivAt (fun f ↦ z*Real.exp (-f)) (-z*Real.exp (-f)) f) ∧
    Real.exp (-F)*(1-(1-z)*Real.exp (-D)) =
      Real.exp (-(D+F))*z+Real.exp (-F)*(1-Real.exp (-D)) := by
  exact @separatingPractice_binding_reference Ω _ N n T Λ J _ _ _ E ω i j scale ell D F z h_scale

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.3; ORDER L39, installed by L39b. CD20.1.5 gives the complete pathwise forcing and innovation
error relative to that binding reference.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

On any later phase the exact full projected writer differs from the affine binding reference by at
most its complete forcing bill plus twice the incremented projected innovation allowance.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `b`, `t0`, `t`, `[MeasurableSpace Ω]`, `[Fintype
T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `ell`, `noise`, `h0`, `ht`, `h_noise`.

`t0,t` are arbitrary nonnegative later-phase start and duration; `ell` is constant only in the
affine binding reference. The actual loss, full forcing and projected own innovation remain their
native histories. The innovation is explicitly incremented at `t0`, and its allowance costs twice
that increment allowance. The exact stable-kernel representation gives CD20.1.5's full forcing bill
plus `2*noise`.

S303 scope: On any later phase CD20.1.5 charges the complete forcing integral plus twice the
projected innovation increment from that phase's start. The nominated constant target belongs only
to the affine reference.

Source proof: MindFormal.separatingPractice_phase_error. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 3]
theorem result_23_16_clause_3_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell : ℝ) {t0 t noise : ℝ} (h0 : 0 ≤ t0) (ht : 0 ≤ t)
    (h_noise : ∀ s ∈ Icc 0 t, |ProjectedHistory.noise (E.supportHistory ω) i b (t0+s)-
      ProjectedHistory.noise (E.supportHistory ω) i b t0| ≤ noise) :
    let G := E.supportHistory ω
    let mu := fun s ↦ ProjectedHistory.loss G i (t0+s)
    let remainder := fun s ↦ ProjectedHistory.forcing G i b (t0+s)-mu s*ell
    |ProjectedHistory.row G i b (t0+t)-
      (ell+(ProjectedHistory.row G i b t0-ell)*doseRetention mu t)| ≤
        forcingBill mu remainder t+2*noise := by
  exact @separatingPractice_phase_error Ω _ N n T Λ J _ _ _ E ω i b ell t0 t noise h0 ht h_noise

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.4; ORDER L39, installed by L39b. under h_doses (the specified fixed repeated-cycle doses),
CD20.1.3 gives the reference repeated-cycle limits.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

For arbitrary fixed positive repeated-cycle doses, the exact finite iterate and both
joint/separation reference limits are proved.

P: `D`, `F`, `z0`.

E: `h_doses_joint`, `h_doses_separate`.

The entry's `h_doses` is split into the named positivity conditions `h_doses_joint,h_doses_separate`
on arbitrary fixed repeated-cycle doses `D,F`. The finite affine iterate and both reference limits
are proved for every entering `z0`; fixed physical durations or a held native gain are not added.

S303 scope: Arbitrary fixed positive D,F give the exact finite iterate and both CD20.1.3 limits from
every entering coordinate. These are affine-reference cycle limits, with no whole-mind
stationary-distribution conclusion.

Source proof: MindFormal.separatingPractice_cycle_limits. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 4]
theorem result_23_16_clause_4_l39 (D F z0 : ℝ)
    (h_doses_joint : 0 < D) (h_doses_separate : 0 < F) :
    (∀ m : ℕ, ((bindingCycle D F)^[m]) z0 =
      bindingSeparationLimit D F+Real.exp (-(D+F))^m*(z0-bindingSeparationLimit D F)) ∧
    Tendsto (fun m : ℕ ↦ ((bindingCycle D F)^[m]) z0) atTop
      (𝓝 (bindingSeparationLimit D F)) ∧
    Tendsto (fun m : ℕ ↦ 1-(1-((bindingCycle D F)^[m]) z0)*Real.exp (-D)) atTop
      (𝓝 (bindingJointLimit D F)) := by
  exact @separatingPractice_cycle_limits D F z0 h_doses_joint h_doses_separate

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.5; ORDER L39, installed by L39b. under h_doses (those fixed cycle doses), CD20.1.4 gives the
necessary and sufficient strict retention margins.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

For arbitrary fixed positive repeated-cycle doses, the two strict retention inequalities are each
equivalent to their printed logarithmic dose margin.

P: `D`, `F`, `z`.

E: `hD`, `hF`, `hz0`, `hz1`.

`hD,hF` are the specified positive fixed repeated-cycle doses, i.e. `h_doses`; `hz0,hz1` put the
requested fraction in `(0,1)`. Both strict iff margins are proved separately: the post-separation
threshold and the stronger end-of-joint/all-cycle threshold. Neither is replaced by a
sufficient-only inequality or interchanged with the other.

S303 scope: The two separate strict iff tests have exactly the logarithmic constants and
post-separation versus end-of-joint ordering required by the current label and L39 order. The
printed CD20.1.4 uses weak inequalities: those equality cases are not certified by this strict
theorem.

Source proof: MindFormal.separatingPractice_strict_cycle_margins. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 5]
theorem result_23_16_clause_5_l39 (D F z : ℝ)
    (hD : 0 < D) (hF : 0 < F) (hz0 : 0 < z) (hz1 : z < 1) :
    (bindingSeparationLimit D F < z ↔
      Real.log ((1-(1-z)*Real.exp (-D))/z) < F) ∧
    (bindingJointLimit D F < z ↔
      D < Real.log ((1-z*Real.exp (-F))/(1-z))) := by
  exact @separatingPractice_strict_cycle_margins D F z hD hF hz0 hz1

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.6; ORDER L39, installed by L39b. retaining fraction z of the homogeneous initial contrast
requires unweighted receiver exposure integral M x_i dt at most -log(z)/beta, with forcing and
innovations charged separately.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The exact full projected writer identity and forcing/innovation error hold with the iff between
retained homogeneous fraction z and unweighted integral M x_i dt at most -log z / beta.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `i`, `b`, `t`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `ell`, `noise`, `ht`, `h_noise`.

The native projected row has its exact kernel identity with full forcing and innovation and its
CD20.1.5 error bound. For every positive requested fraction the homogeneous factor is at least that
fraction iff the unweighted receiver exposure integral of the actual `gain*x_i` is at most
`-log(z)/beta`. Forcing and innovations are charged separately; the loss integral's beta is not
folded into the unweighted exposure.

S303 scope: The full projected native kernel retains forcing and innovations; homogeneous retention
of z is equivalent to unweighted integral M*x_i at most -log(z)/beta. Do not replace unweighted
receiver exposure by a gain-independent physical time.

Source proof: MindFormal.separatingPractice_complete_exposure. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 6]
theorem result_23_16_clause_6_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (b : Fin N → ℝ) (ell : ℝ) {t noise : ℝ} (ht : 0 ≤ t)
    (h_noise : ∀ s ∈ Icc 0 t, |ProjectedHistory.noise (E.supportHistory ω) i b s| ≤ noise) :
    let G := E.supportHistory ω
    let loss := ProjectedHistory.loss G i
    let forcing := ProjectedHistory.forcing G i b
    let xi := ProjectedHistory.noise G i b
    ProjectedHistory.row G i b t = doseRetention loss t*ProjectedHistory.row G i b 0+
      (∫ s in (0 : ℝ)..t,doseKernel loss t s*forcing s)+
      (xi t-∫ s in (0 : ℝ)..t,doseKernel loss t s*loss s*xi s) ∧
    |ProjectedHistory.row G i b t-(ell+(ProjectedHistory.row G i b 0-ell)*doseRetention loss t)| ≤
      forcingBill loss (fun s ↦ forcing s-loss s*ell) t+2*noise ∧
    ∀ z : ℝ, 0 < z →
      (z ≤ doseRetention loss t ↔
        (∫ s in (0 : ℝ)..t,G.gain s*G.x s i) ≤ -Real.log z/E.mind.β) := by
  exact @separatingPractice_complete_exposure Ω _ N n T Λ J _ _ _ E ω i b ell t noise ht h_noise

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.7; ORDER L39, installed by L39b. there is no uniform finite physical-time homogeneous-loss
guarantee as the binding fraction approaches zero.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

For every finite horizon and fraction, arbitrarily small positive binding fractions have explicit
admitted preimages with a homogeneous reference factor above that fraction; native forcing and
innovations remain separate.

P: `H`, `z`.

E: `hH`, `hz0`, `hz1`.

For every finite nonnegative physical horizon, requested fraction in `(0,1)` and positive radius,
the proof constructs rational positive beta below the radius, proves every admission field, and
gives a physical receiving state with the homogeneous reference factor above the requested fraction.
Both native writers are present in that admitted data. This is the printed reference limit, not a
particular constant-activity native experiment.

S303 scope: For every finite horizon and positive parameter radius, an admitted
interior-beta/physical-state preimage makes the evaluated homogeneous reference factor exceed z as
beta approaches zero. No native constant-gain path is asserted.

Source proof: MindFormal.separatingPractice_binding_limit. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 7]
theorem result_23_16_clause_7_l39 (H z : ℝ) (hH : 0 ≤ H)
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ radius : ℝ, 0 < radius → ∃ beta : ℚ, ∃ hb : (practiceDoseData beta).Admissible,
      0 < beta ∧ beta < 1 ∧ (beta : ℝ) < radius ∧
      InstanceAdmission ((practiceDoseData beta).toInstance hb 1) ∧
      PhysicalMindState (practiceDoseState (1/4)) ∧
      z < Real.exp (-(rowGain ((practiceDoseData beta).toInstance hb 1).drift
        (fun _ ↦ 1) (practiceDoseState (1/4)) *
          (((practiceDoseData beta).toInstance hb 1).drift.β*
            mindActivity (practiceDoseState (1/4)) 0))*H) := by
  exact @separatingPractice_binding_limit H z hH hz0 hz1

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 23.16.8; ORDER L39, installed by L39b. there is no uniform finite physical-time homogeneous-loss
guarantee as receiving activity approaches zero.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

At a fixed interior binding fraction, arbitrarily small positive receiving activities have explicit
physical admitted-state preimages with a homogeneous reference factor above the requested fraction.

P: `H`, `z`.

E: `hH`, `hz0`, `hz1`.

The binding fraction is fixed strictly inside `(0,1)`, and every positive radius contains a strictly
positive physical receiving activity below it. The admitted full writer's actual gain at this state
is evaluated, and its homogeneous reference factor stays above the requested fraction at every
nominated finite horizon. No scalar pair without an admitted preimage is used.

S303 scope: The corresponding admitted family has arbitrarily small positive receiving activity and
the same failure of a uniform finite homogeneous-loss time. Keep its actual evaluated state gain and
physical/admission preimage.

Source proof: MindFormal.separatingPractice_receiver_limit. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
@[clause "23.16" 8]
theorem result_23_16_clause_8_l39 (H z : ℝ) (hH : 0 ≤ H)
    (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ radius : ℝ, 0 < radius → ∃ a : ℝ,
      let hb := practiceDoseData_admissible (beta := 1/2) (by norm_num) (by norm_num)
      let M := (practiceDoseData (1/2)).toInstance hb 1
      0 < a ∧ a < radius ∧ a < 1/2 ∧ InstanceAdmission M ∧
      PhysicalMindState (practiceDoseState a) ∧
      z < Real.exp (-(rowGain M.drift (fun _ ↦ 1) (practiceDoseState a)*
        (M.drift.β*mindActivity (practiceDoseState a) 0))*H) := by
  exact @separatingPractice_receiver_limit H z hH hz0 hz1

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 21.18.1; ORDER L39, installed by L39b. a listener on the declared director task can first gaze at
the hidden match and then select the jointly visible object through the acquired inhibitory
perspective route under the complete gaze/selection/attention certificates.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

Full training creates the inhibitory link on one common own-noise event; general clipped-target
support yields the accumulated activity and full evolving value-score bill; its computed payment
margin is positive before the selection window, and complete event margins derive hidden gaze,
visible selection, its release and earlier-eligible exclusion.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `H`, `gaze`, `select`, `hidden`, `visible`, `cue`,
`[MeasurableSpace Ω]`, `[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `hH`, `R`, `stream`, `allowance`, `loading`, `mismatch`, `d0`, `L`, `delta`, `clearance`,
`h_allowance`, `h_stream`, `failure`, `h_mass`, `h_start`, `h_d0`, `h_L`, `h_delta`, `h_mismatch`,
`h_budget`, `h_drift`, `h_loading`, `h_clearance`, `Lg`, `Ug`, `Ls`, `Us`, `h_windows`,
`gaze_before`, `gaze_qualifies`, `gaze_dominates`, `select_before`, `select_qualifies`,
`select_dominates`, `mu`, `zeta`, `dc`, `ell`, `Lv`, `train`, `tc`, `w`, `hw`, `h_train`,
`h_training_before`, `h_tc`, `h_ell`, `h_mu`, `h_overprediction`, `h_training`, `h_enter`, `h_zeta`,
`h_support_coefficients`, `readDomain`, `h_read_domain`, `h_read_activity`, `h_read_value`,
`h_support_before`, `h_pay`.

Training and both V events use one arbitrary existing experiment and one derived measurable
own-noise event. The full enclosure/mismatch/loading/preparation conditions have the same meaning as
in EW19. `gaze_before,gaze_qualifies,gaze_dominates,select_before,select_qualifies,select_dominates`
are complete primitive guard/score inequalities on every physical state in the enclosure, not
supplied native events. The full II overprediction dose, both writer terms, actual gain and relation
innovation derive the acquired negative route. The general clipped support-coefficient inequality is
converted to the full target gap; it is not a supplied target-gap conclusion and imposes no
rectified positive-branch restriction on the general result. The zero-innovation reference then
obeys (2.4), and the read-domain lower activity slope plus full evolving value Lipschitz bill give
its complete score allowance. `h_support_before,h_pay` are the explicit numerical payment and timing
conditions; they give strictly positive computed support and value-adjusted score advantage at `Ls`,
before selection. The complete physical-ball event margins pay all state and score transfer errors
and exclude every eligible output up to the actual corrected selection. Native V induction derives
the gaze record, returned-stream next release and visible selection. IV focus is the original native
attention history throughout these enclosures; no focus history is supplied or held. Calibrated
object/motor/gaze labels are primitive task data, and the task's complete awareness, attention and
read margins remain application conditions.

S303 scope: On one own-noise event, full training and general clipped-support coefficients pay the
earlier deficit and evolving value-score bill before selection; primitive physical-ball guard/score
tests derive native V gaze, returned release and corrected selection. IV focus remains moving.

Source proof: MindFormal.perspective_complete_correction. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
theorem result_21_18_clause_1_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → LearningReference E.mind.drift H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (gaze select : Fin N) {Lg Ug Ls Us : ℝ}
    (h_windows : 0 ≤ Lg ∧ Lg ≤ Ug ∧ Ug+E.mind.pause false ≤ Ls ∧ Ls ≤ Us ∧ Us ≤ H)
    (gaze_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) < Lg →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (gaze_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze)
    (gaze_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Lg Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ gaze → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s gaze)
    (select_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      Lg+E.mind.pause false ≤ (t : ℝ) → (t : ℝ) < Ls →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (select_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s select)
    (select_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Ls Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ select → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s select ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s select)
    (hidden visible cue : Fin N) (mu zeta : Ω → ℝ → ℝ) (dc : Ω → ℝ)
    (ell Lv train tc w : ℝ) (hw : 0 < w)
    (h_train : train ∈ Icc (0 : ℝ) H) (h_training_before : train ≤ Lg)
    (h_tc : tc ∈ Icc (0 : ℝ) H) (h_ell : 0 ≤ ell)
    (h_mu : ∀ ω ∈ stream, IntervalIntegrable (fun s ↦ (1-E.mind.drift.β)*
      (E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s) volume 0 train)
    (h_overprediction : ∀ ω ∈ stream, ∀ s ∈ Icc (0 : ℝ) train,
      E.mind.drift.β*(E.supportHistory ω).x s hidden+(1-E.mind.drift.β)*mu ω s ≤
      (1-E.mind.drift.β)*((∑ l ∈ Finset.univ.erase cue,
        (E.supportHistory ω).W s hidden l*(E.supportHistory ω).x s l)-
        E.mind.drift.drive ((E.supportHistory ω).input s hidden)
          ((E.supportHistory ω).pulse s hidden) (mindValue ((E.supportHistory ω).state s) hidden)))
    (h_training : ∀ ω ∈ stream,
      doseRetention (nativeWriterLoss (E.supportHistory ω) hidden cue) train*
        (E.supportHistory ω).W 0 hidden cue+w+2*allowance (.inl (hidden,cue)) <
      ∫ s in (0 : ℝ)..train, doseKernel (nativeWriterLoss (E.supportHistory ω) hidden cue) train s*
        ((1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s))
    (h_enter : ∀ ω ∈ stream,
      mindActivity ((R ω).realPath tc).val visible-mindActivity ((R ω).realPath tc).val hidden = -dc ω)
    (h_zeta : ∀ ω ∈ stream, IntervalIntegrable (zeta ω) volume tc H)
    (h_support_coefficients : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      let d := E.mind.drift
      let s := ((R ω).realPath t).val
      let u := (R ω).input t
      let q := (R ω).mode t
      zeta ω t*pool d.activity.σ (assembledInputs d u q s) ≤
        max (assembledInputs d u q s visible-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0-
        max (assembledInputs d u q s hidden-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0)
    (readDomain : Set (NativeReadState n T))
    (h_read_domain : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      physicalReadState visible ((R ω).realPath t) ∈ readDomain ∧
      physicalReadState hidden ((R ω).realPath t) ∈ readDomain ∧
      (⟨(mindActivity ((R ω).realPath t).val hidden,
        mindValue ((R ω).realPath t).val visible),((R ω).realPath t).property.1 hidden⟩ :
          NativeReadState n T) ∈ readDomain)
    (h_read_activity : ∀ x y : ℝ≥0, y ≤ x → ∀ bank : Fin n → T → ℝ,
      (⟨((x : ℝ),bank),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((y : ℝ),bank),y.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      ell*((x : ℝ)-y) ≤ E.mind.reads.output ⟨((x : ℝ),bank),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((y : ℝ),bank),y.coe_nonneg⟩)
    (h_read_value : ∀ x : ℝ≥0, ∀ b c : Fin n → T → ℝ,
      (⟨((x : ℝ),b),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((x : ℝ),c),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      |E.mind.reads.output ⟨((x : ℝ),b),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((x : ℝ),c),x.coe_nonneg⟩| ≤ Lv*‖b-c‖)
    (h_support_before : tc ≤ Ls)
    (h_pay : ∀ ω ∈ stream,
      let paid := -dc ω*Real.exp (-E.mind.drift.activity.ν*(Ls-tc))+
        E.mind.drift.activity.ν*(∫ s in tc..Ls,
          Real.exp (-E.mind.drift.activity.ν*(Ls-s))*zeta ω s)
      0 < paid ∧ 0 < ell*paid-Lv*‖mindValue ((R ω).realPath Ls).val visible-
        mindValue ((R ω).realPath Ls).val hidden‖) :
    let support := fun ω t ↦ -dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
      E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (E.supportHistory ω).W train hidden cue < -w ∧
        (E.supportHistory ω).W train hidden cue < 0 ∧
        (∀ t ∈ Icc tc (H : ℝ), support ω t ≤
          mindActivity ((R ω).realPath t).val visible-mindActivity ((R ω).realPath t).val hidden ∧
          (0 ≤ support ω t →
            ell*support ω t-Lv*‖mindValue ((R ω).realPath t).val visible-
              mindValue ((R ω).realPath t).val hidden‖ ≤
            E.mind.reads.output (physicalReadState visible ((R ω).realPath t))-
              E.mind.reads.output (physicalReadState hidden ((R ω).realPath t)))) ∧
        (0 < support ω Ls ∧ 0 <
          E.mind.reads.output (physicalReadState visible ((R ω).realPath Ls))-
            E.mind.reads.output (physicalReadState hidden ((R ω).realPath Ls))) ∧
        ∃ tg ∈ Icc Lg Ug, ∃ ts ∈ Icc Ls Us,
          E.supportRecord H false 0 ω = (tg,Sum.inl gaze) ∧
          train ≤ tg ∧
          ((E.supportHistory ω).native H false).release 1 = tg+E.mind.pause false ∧
          E.supportRecord H false 1 ω = (ts,Sum.inl select) ∧
          ∀ s, ((E.supportHistory ω).native H false).release 1 ≤ s → s < ts →
            ∀ j, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath s) j < 0 := by
  exact @perspective_complete_correction Ω _ N n T Λ J _ _ _ E H hH R stream allowance loading
    mismatch d0 L delta clearance h_allowance h_stream failure h_mass h_start h_d0 h_L h_delta
    h_mismatch h_budget h_drift h_loading h_clearance gaze select Lg Ug Ls Us h_windows gaze_before
    gaze_qualifies gaze_dominates select_before select_qualifies select_dominates hidden visible cue
    mu zeta dc ell Lv train tc w hw h_train h_training_before h_tc h_ell h_mu h_overprediction
    h_training h_enter h_zeta h_support_coefficients readDomain h_read_domain h_read_activity
    h_read_value h_support_before h_pay

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 21.18.2; ORDER L39, installed by L39b. the full writer inequality 2.2 suffices to acquire the
required inhibitory route, retaining both writers, actual surprise, other predictors and innovation.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

The complete weighted overprediction dose, both native writers, actual gain and projected innovation
margin derive W_hidden,cue < -w < 0.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `ω`, `h`, `p`, `t`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `mu`, `w`, `noise`, `ht`, `hw`, `h_mu`, `h_overprediction`, `h_noise`, `h_training`.

`mu` is the full overprediction margin after all other predictors and the drive, multiplied by
actual gain and cue presence. `h_overprediction` retains the binding term, rather than discarding it
to obtain a negative sign. `h_training` is the printed strict weighted dose inequality (2.2), with
the full loss and the initial relation plus `w+2*noise`; `h_noise` is the common-origin native
relation innovation budget. The theorem derives the negative relation, including from a nonnegative
entering link.

S303 scope: The complete 2.2 overprediction and weighted-dose test derives the negative inhibitory
relation with both writers, actual gain/presence, all other predictors and twice the native
relation-innovation allowance.

Source proof: MindFormal.perspective_inhibitory_acquisition. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
theorem result_21_18_clause_2_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (h p : Fin N)
    (mu : ℝ → ℝ) {t w noise : ℝ} (ht : 0 ≤ t) (hw : 0 < w)
    (h_mu : IntervalIntegrable (fun s ↦ (1-E.mind.drift.β)*
      (E.supportHistory ω).gain s*(E.supportHistory ω).p s p*mu s) volume 0 t)
    (h_overprediction : ∀ s ∈ Icc 0 t,
      E.mind.drift.β*(E.supportHistory ω).x s h+
        (1-E.mind.drift.β)*mu s ≤
      (1-E.mind.drift.β)*((∑ l ∈ Finset.univ.erase p,
        (E.supportHistory ω).W s h l*(E.supportHistory ω).x s l)-
        E.mind.drift.drive ((E.supportHistory ω).input s h)
          ((E.supportHistory ω).pulse s h) (mindValue ((E.supportHistory ω).state s) h)))
    (h_noise : ∀ s ∈ Icc 0 t,
      |(E.supportHistory ω).driver s.toNNReal (.inl (h,p))| ≤ noise)
    (h_training : doseRetention (nativeWriterLoss (E.supportHistory ω) h p) t*
      (E.supportHistory ω).W 0 h p+w+2*noise <
      ∫ s in (0 : ℝ)..t, doseKernel (nativeWriterLoss (E.supportHistory ω) h p) t s*
        ((1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s p*mu s)) :
    (E.supportHistory ω).W t h p < -w ∧ (E.supportHistory ω).W t h p < 0 := by
  exact @perspective_inhibitory_acquisition Ω _ N n T Λ J _ _ _ E ω h p mu t w noise ht hw h_mu
    h_overprediction h_noise h_training

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 21.18.3; ORDER L39, installed by L39b. the complete support inequality 2.3 reverses the
hidden-versus-visible candidate advantage on its stated positive branches.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

On the stated rectified positive branches, exact decomposition of all native inputs gives (2.3), and
the full-pool strict coefficient margin reverses the target advantage.

P: `N`, `n`, `T`, `Λ`, `d`, `u`, `q`, `s`, `h`, `v`, `cue`.

E: `zeta`, `h_zeta`, `h_rectified`, `h_raw_hidden`, `h_raw_visible`, `h_positive_hidden`,
`h_positive_visible`, `h_margin`.

This is exactly (2.3)'s named sufficient positive branch: `h_rectified` is the rectified transform
shape and the two positive-branch tests are explicit. Both raw-input equalities retain the full
drive, residue, cue relation and every other relation. `h_margin` is the printed coefficient
inequality against the full positive pool, from which the complete target gap is derived. The full
native sequence uses the separate general clipped-target helper, so this sufficient branch is not
imposed on the whole director-task family.

S303 scope: The full native input decomposition gives 2.3 on its expressly rectified positive
branches, including both candidates and the complete pool. Keep these branches local to this clause,
not imposed on the general correction theorem.

Source proof: MindFormal.perspective_support_from_native_inputs. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
theorem result_21_18_clause_3_l39
    {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (h v cue : Fin N) (zeta : ℝ)
    (h_zeta : 0 < zeta)
    (h_rectified : ∀ z, d.transform.ψ z = max z 0)
    (h_raw_hidden : 0 ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) h)
    (h_raw_visible : 0 ≤ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j))
      (fun j ↦ d.residue (mindTrace s j)) (mindRelation s) (mindActivity s) v)
    (h_positive_hidden : d.activity.g < assembledInputs d u q s h/pool d.activity.σ (assembledInputs d u q s))
    (h_positive_visible : d.activity.g < assembledInputs d u q s v/pool d.activity.σ (assembledInputs d u q s))
    (h_margin : zeta*pool d.activity.σ (assembledInputs d u q s) ≤
      (mindRelation s v cue-mindRelation s h cue)*mindActivity s cue-
        (perspectiveOtherInput d u q s h cue-perspectiveOtherInput d u q s v cue)) :
    normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h =
      ((mindRelation s v cue-mindRelation s h cue)*mindActivity s cue-
        (perspectiveOtherInput d u q s h cue-perspectiveOtherInput d u q s v cue))/
          pool d.activity.σ (assembledInputs d u q s) ∧
    zeta ≤ normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h ∧
    0 < normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) v-
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q s) h := by
  exact @perspective_support_from_native_inputs N n T Λ d u q s h v cue zeta h_zeta h_rectified
    h_raw_hidden h_raw_visible h_positive_hidden h_positive_visible h_margin

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 21.18.4; ORDER L39, installed by L39b. the accumulated-support bound 2.4 pays the earlier wrong
accumulation before a wrong native selection can fire, with the full evolving value-score and event
margins retained.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

Full training creates the inhibitory link on one common own-noise event; general clipped-target
support yields the accumulated activity and full evolving value-score bill; its computed payment
margin is positive before the selection window, and complete event margins derive hidden gaze,
visible selection, its release and earlier-eligible exclusion.

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `H`, `gaze`, `select`, `hidden`, `visible`, `cue`,
`[MeasurableSpace Ω]`, `[Fintype T]`, `[Fintype Λ]`, `[Fintype J]`.

E: `hH`, `R`, `stream`, `allowance`, `loading`, `mismatch`, `d0`, `L`, `delta`, `clearance`,
`h_allowance`, `h_stream`, `failure`, `h_mass`, `h_start`, `h_d0`, `h_L`, `h_delta`, `h_mismatch`,
`h_budget`, `h_drift`, `h_loading`, `h_clearance`, `Lg`, `Ug`, `Ls`, `Us`, `h_windows`,
`gaze_before`, `gaze_qualifies`, `gaze_dominates`, `select_before`, `select_qualifies`,
`select_dominates`, `mu`, `zeta`, `dc`, `ell`, `Lv`, `train`, `tc`, `w`, `hw`, `h_train`,
`h_training_before`, `h_tc`, `h_ell`, `h_mu`, `h_overprediction`, `h_training`, `h_enter`, `h_zeta`,
`h_support_coefficients`, `readDomain`, `h_read_domain`, `h_read_activity`, `h_read_value`,
`h_support_before`, `h_pay`.

Training and both V events use one arbitrary existing experiment and one derived measurable
own-noise event. The full enclosure/mismatch/loading/preparation conditions have the same meaning as
in EW19. `gaze_before,gaze_qualifies,gaze_dominates,select_before,select_qualifies,select_dominates`
are complete primitive guard/score inequalities on every physical state in the enclosure, not
supplied native events. The full II overprediction dose, both writer terms, actual gain and relation
innovation derive the acquired negative route. The general clipped support-coefficient inequality is
converted to the full target gap; it is not a supplied target-gap conclusion and imposes no
rectified positive-branch restriction on the general result. The zero-innovation reference then
obeys (2.4), and the read-domain lower activity slope plus full evolving value Lipschitz bill give
its complete score allowance. `h_support_before,h_pay` are the explicit numerical payment and timing
conditions; they give strictly positive computed support and value-adjusted score advantage at `Ls`,
before selection. The complete physical-ball event margins pay all state and score transfer errors
and exclude every eligible output up to the actual corrected selection. Native V induction derives
the gaze record, returned-stream next release and visible selection. IV focus is the original native
attention history throughout these enclosures; no focus history is supplied or held. Calibrated
object/motor/gaze labels are primitive task data, and the task's complete awareness, attention and
read margins remain application conditions.

S303 scope: Derive 2.4's full support convolution and the read-domain activity slope minus evolving
value Lipschitz bill; its separate numerical payment at Ls precedes native selection. Keep the
complete early-wrong-output exclusions and native event margins.

Source proof: MindFormal.perspective_complete_correction. This declaration has the helper's complete
type; it invokes that proof without a new argument or interface. -/
theorem result_21_18_clause_4_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (R : Ω → LearningReference E.mind.drift H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing E.mind.drift H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (gaze select : Fin N) {Lg Ug Ls Us : ℝ}
    (h_windows : 0 ≤ Lg ∧ Lg ≤ Ug ∧ Ug+E.mind.pause false ≤ Ls ∧ Ls ≤ Us ∧ Us ≤ H)
    (gaze_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) < Lg →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (gaze_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze)
    (gaze_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Lg Ug →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ gaze → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s gaze ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s gaze)
    (select_before : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      Lg+E.mind.pause false ≤ (t : ℝ) → (t : ℝ) < Ls →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, (E.supportHistory ω).reads.guards false s j < 0)
    (select_qualifies : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) = Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      0 ≤ (E.supportHistory ω).reads.guards false s select)
    (select_dominates : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), (t : ℝ) ∈ Icc Ls Us →
      ∀ s : PhysicalState N n T Λ, ‖s.val-(R ω).path t‖ ≤ clearance →
      ∀ j, j ≠ select → 0 ≤ (E.supportHistory ω).reads.guards false s j →
      0 ≤ (E.supportHistory ω).reads.guards false s select ∧
      (E.supportHistory ω).reads.scores false s j < (E.supportHistory ω).reads.scores false s select)
    (hidden visible cue : Fin N) (mu zeta : Ω → ℝ → ℝ) (dc : Ω → ℝ)
    (ell Lv train tc w : ℝ) (hw : 0 < w)
    (h_train : train ∈ Icc (0 : ℝ) H) (h_training_before : train ≤ Lg)
    (h_tc : tc ∈ Icc (0 : ℝ) H) (h_ell : 0 ≤ ell)
    (h_mu : ∀ ω ∈ stream, IntervalIntegrable (fun s ↦ (1-E.mind.drift.β)*
      (E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s) volume 0 train)
    (h_overprediction : ∀ ω ∈ stream, ∀ s ∈ Icc (0 : ℝ) train,
      E.mind.drift.β*(E.supportHistory ω).x s hidden+(1-E.mind.drift.β)*mu ω s ≤
      (1-E.mind.drift.β)*((∑ l ∈ Finset.univ.erase cue,
        (E.supportHistory ω).W s hidden l*(E.supportHistory ω).x s l)-
        E.mind.drift.drive ((E.supportHistory ω).input s hidden)
          ((E.supportHistory ω).pulse s hidden) (mindValue ((E.supportHistory ω).state s) hidden)))
    (h_training : ∀ ω ∈ stream,
      doseRetention (nativeWriterLoss (E.supportHistory ω) hidden cue) train*
        (E.supportHistory ω).W 0 hidden cue+w+2*allowance (.inl (hidden,cue)) <
      ∫ s in (0 : ℝ)..train, doseKernel (nativeWriterLoss (E.supportHistory ω) hidden cue) train s*
        ((1-E.mind.drift.β)*(E.supportHistory ω).gain s*(E.supportHistory ω).p s cue*mu ω s))
    (h_enter : ∀ ω ∈ stream,
      mindActivity ((R ω).realPath tc).val visible-mindActivity ((R ω).realPath tc).val hidden = -dc ω)
    (h_zeta : ∀ ω ∈ stream, IntervalIntegrable (zeta ω) volume tc H)
    (h_support_coefficients : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      let d := E.mind.drift
      let s := ((R ω).realPath t).val
      let u := (R ω).input t
      let q := (R ω).mode t
      zeta ω t*pool d.activity.σ (assembledInputs d u q s) ≤
        max (assembledInputs d u q s visible-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0-
        max (assembledInputs d u q s hidden-d.activity.g*pool d.activity.σ (assembledInputs d u q s)) 0)
    (readDomain : Set (NativeReadState n T))
    (h_read_domain : ∀ ω ∈ stream, ∀ t ∈ Icc tc (H : ℝ),
      physicalReadState visible ((R ω).realPath t) ∈ readDomain ∧
      physicalReadState hidden ((R ω).realPath t) ∈ readDomain ∧
      (⟨(mindActivity ((R ω).realPath t).val hidden,
        mindValue ((R ω).realPath t).val visible),((R ω).realPath t).property.1 hidden⟩ :
          NativeReadState n T) ∈ readDomain)
    (h_read_activity : ∀ x y : ℝ≥0, y ≤ x → ∀ bank : Fin n → T → ℝ,
      (⟨((x : ℝ),bank),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((y : ℝ),bank),y.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      ell*((x : ℝ)-y) ≤ E.mind.reads.output ⟨((x : ℝ),bank),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((y : ℝ),bank),y.coe_nonneg⟩)
    (h_read_value : ∀ x : ℝ≥0, ∀ b c : Fin n → T → ℝ,
      (⟨((x : ℝ),b),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      (⟨((x : ℝ),c),x.coe_nonneg⟩ : NativeReadState n T) ∈ readDomain →
      |E.mind.reads.output ⟨((x : ℝ),b),x.coe_nonneg⟩-
        E.mind.reads.output ⟨((x : ℝ),c),x.coe_nonneg⟩| ≤ Lv*‖b-c‖)
    (h_support_before : tc ≤ Ls)
    (h_pay : ∀ ω ∈ stream,
      let paid := -dc ω*Real.exp (-E.mind.drift.activity.ν*(Ls-tc))+
        E.mind.drift.activity.ν*(∫ s in tc..Ls,
          Real.exp (-E.mind.drift.activity.ν*(Ls-s))*zeta ω s)
      0 < paid ∧ 0 < ell*paid-Lv*‖mindValue ((R ω).realPath Ls).val visible-
        mindValue ((R ω).realPath Ls).val hidden‖) :
    let support := fun ω t ↦ -dc ω*Real.exp (-E.mind.drift.activity.ν*(t-tc))+
      E.mind.drift.activity.ν*(∫ s in tc..t, Real.exp (-E.mind.drift.activity.ν*(t-s))*zeta ω s)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (E.supportHistory ω).W train hidden cue < -w ∧
        (E.supportHistory ω).W train hidden cue < 0 ∧
        (∀ t ∈ Icc tc (H : ℝ), support ω t ≤
          mindActivity ((R ω).realPath t).val visible-mindActivity ((R ω).realPath t).val hidden ∧
          (0 ≤ support ω t →
            ell*support ω t-Lv*‖mindValue ((R ω).realPath t).val visible-
              mindValue ((R ω).realPath t).val hidden‖ ≤
            E.mind.reads.output (physicalReadState visible ((R ω).realPath t))-
              E.mind.reads.output (physicalReadState hidden ((R ω).realPath t)))) ∧
        (0 < support ω Ls ∧ 0 <
          E.mind.reads.output (physicalReadState visible ((R ω).realPath Ls))-
            E.mind.reads.output (physicalReadState hidden ((R ω).realPath Ls))) ∧
        ∃ tg ∈ Icc Lg Ug, ∃ ts ∈ Icc Ls Us,
          E.supportRecord H false 0 ω = (tg,Sum.inl gaze) ∧
          train ≤ tg ∧
          ((E.supportHistory ω).native H false).release 1 = tg+E.mind.pause false ∧
          E.supportRecord H false 1 ω = (ts,Sum.inl select) ∧
          ∀ s, ((E.supportHistory ω).native H false).release 1 ≤ s → s < ts →
            ∀ j, (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath s) j < 0 := by
  exact @perspective_complete_correction Ω _ N n T Λ J _ _ _ E H hH R stream allowance loading
    mismatch d0 L delta clearance h_allowance h_stream failure h_mass h_start h_d0 h_L h_delta
    h_mismatch h_budget h_drift h_loading h_clearance gaze select Lg Ug Ls Us h_windows gaze_before
    gaze_qualifies gaze_dominates select_before select_qualifies select_dominates hidden visible cue
    mu zeta dc ell Lv train tc w hw h_train h_training_before h_tc h_ell h_mu h_overprediction
    h_training h_enter h_zeta h_support_coefficients readDomain h_read_domain h_read_activity
    h_read_value h_support_before h_pay

set_option maxHeartbeats 800000 in
-- The complete finite-index native statement needs this elaboration allowance.
/-- 21.18.5; ORDER L39, installed by L39b. under h_gap (held target gap) and h_scores (matched
value-score difference), diagnostic 2.5 gives the explicit correction lag.

P: primitive data/admission/question; E: the entry's own stated conditions. Every named parameter
and hypothesis is classified below. Supplied steps: none.

Only h_gap and h_scores impose the named diagnostic holds; the verified full reference has the exact
activity/score curve and unique equality lag (2.5).

P: `Ω`, `N`, `n`, `T`, `Λ`, `J`, `E`, `H`, `h`, `v`, `tc`, `[MeasurableSpace Ω]`, `[Fintype T]`,
`[Fintype Λ]`, `[Fintype J]`.

E: `R`, `dc`, `zeta`, `htc`, `hdc`, `hzeta`, `h_enter`, `h_gap`, `h_scores`.

`R` is an existing verified full moving reference. `h_enter` fixes the entering deficit;
`htc,hdc,hzeta` are its interval and nonnegative-deficit/positive-gap domain. Exactly the named
`h_gap` and `h_scores` impose the held target gap and matched value-score difference of (2.5). The
full activity/score curve, equality at the explicit logarithmic lag and its uniqueness are proved.
The equality has zero decision margin and is not asserted to be a native selection time or a mean
correction time.

## Stopped propositions

The following six are closed Lean propositions, checked by Lean using the existing interfaces. They
are statements of the missing conclusions, not axioms, declarations of witnesses or conditional
clause tags. Growth nonimplications ask for admitted complete reference histories; ending
nonimplications ask for the proof's particular native pair. P comprises the existing
admitted-mind/reference/experiment domains; the existential histories and witnesses are to be
constructed. E comprises the common finite horizon and preparation, equal scalar summary, positive
plateau/range conditions and actual native timing conditions explicitly written in each proposition.
U is precisely the one realization/transfer step stated below each, not an ordinary assumed premise.
No comparison-only pair is counted as an all-moving admitted pair.

For these displayed propositions the imports/openings are `import
MindFormal.Chapters.Ch04.NativeAnswers`, `open MindFormal Set MeasureTheory`, `open scoped NNReal`.
The type-checking source is
[.lake/l39/StoppedPropositions.lean](../../.lake/l39/StoppedPropositions.lean).

S303 scope: Only the diagnostic reference holds h_gap and h_scores; it derives the full
activity/score curve and unique equality lag log(1+dc/zeta)/nu on the interval. It is not a formula
for the actual noisy first-hit time or its mean.

Source proof: MindFormal.perspective_diagnostic_reference. This declaration has the helper's
complete type; it invokes that proof without a new argument or interface. -/
theorem result_21_18_clause_5_l39
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (R : LearningReference E.mind.drift H) (h v : Fin N)
    {tc dc zeta : ℝ} (htc : tc ∈ Icc (0 : ℝ) H) (hdc : 0 ≤ dc) (hzeta : 0 < zeta)
    (h_enter : mindActivity (R.realPath tc).val v-mindActivity (R.realPath tc).val h = -dc)
    (h_gap : ∀ s ∈ Icc tc (H : ℝ), R.target v s-R.target h s = zeta)
    (h_scores : ∀ s ∈ Icc tc (H : ℝ),
      E.mind.reads.output (physicalReadState v (R.realPath s))-
        E.mind.reads.output (physicalReadState h (R.realPath s)) =
      mindActivity (R.realPath s).val v-mindActivity (R.realPath s).val h) :
    let nu := E.mind.drift.activity.ν
    let lag := Real.log (1+dc/zeta)/nu
    0 ≤ lag ∧ ∀ t ∈ Icc tc (H : ℝ),
      mindActivity (R.realPath t).val v-mindActivity (R.realPath t).val h =
        zeta-(dc+zeta)*Real.exp (-nu*(t-tc)) ∧
      E.mind.reads.output (physicalReadState v (R.realPath t))-
        E.mind.reads.output (physicalReadState h (R.realPath t)) =
        zeta-(dc+zeta)*Real.exp (-nu*(t-tc)) ∧
      (mindActivity (R.realPath t).val v = mindActivity (R.realPath t).val h ↔ t-tc = lag) := by
  exact @perspective_diagnostic_reference Ω _ N n T Λ J _ _ _ E H R h v tc dc zeta htc hdc hzeta
    h_enter h_gap h_scores


end MindFormal
end
