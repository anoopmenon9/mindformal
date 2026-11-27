import MindFormal.Chapters.Ch12.Judgment
import MindFormal.Chapters.Ch13.Choice
import MindFormal.Chapters.Ch17.EquilibriumTests
import MindFormal.Chapters.Ch17.Settled
import MindFormal.Chapters.Ch10.Native
import MindFormal.Chapters.Ch13.Requirement
import MindFormal.Chapters.Ch13.Utility
import MindFormal.Chapters.Ch17.EquilibriumMap
import MindFormal.Run.ReadinessEvents
set_option linter.style.header false

/-! Native read instruments for L641; no calibration or equilibrium is a field. -/
namespace MindFormal.A640Standards.ReadObject
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Likelihood is a declared fixed-unit read of the same activity used by
awareness and the native races. It does not renormalize a selected menu. -/
def likelihood (x : ℝ → Fin N → ℝ) (χ t : ℝ) (i : Fin N) : ℝ :=
  x t i / χ

/-- UO1.7-8's exact same-port compatibility, on the mind's own noise in the
ordinary activity-floor corner. Frequency calibration consequently fixes the
awareness bit only after its unit and threshold have also been declared. -/
theorem aware_likelihood_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (χ bar t : ℝ) (hχ : 0 < χ) (i : Fin N) :
    i ∈ E.aware ω t bar ↔ bar / χ ≤ likelihood (E.supportHistory ω).x χ t i := by
  exact (div_le_div_iff_of_pos_right hχ).symm

/-- The full-history read uses all the actual support, competition, native
feedback, innovations and reflection from the shared object. It is the same
formula for every fixed numerical unit; neither the target nor value is held. -/
theorem likelihood_history_own_floor_corner (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (χ t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    likelihood (E.supportHistory ω).x χ t i =
      (expConv (E.supportHistory ω).data.activity.ν ((E.supportHistory ω).x 0 i)
        (fun s ↦ (E.supportHistory ω).target i s - E.supportInnovation ω i s) t +
        E.supportInnovation ω i t) / χ := by
  unfold likelihood
  rw [E.support_integrating_factor ω i t ht]

/-- A calibrated frequency vector determines this threshold bit; the
external annotation agrees exactly when its own threshold inequality agrees.
No implication from probability normalization to a semantic annotation is used. -/
theorem calibrated_awareness_iff (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (χ bar t : ℝ) (hχ : 0 < χ) (i : Fin N) (p : ℝ)
    (frequencyCalibration : likelihood (E.supportHistory ω).x χ t i = p) :
    i ∈ E.aware ω t bar ↔ bar / χ ≤ p := by
  rw [aware_likelihood_own_floor_corner E ω χ bar t hχ i, frequencyCalibration]

/-- UO1.8: the fixed unit, rather than an after-the-fact menu normalization,
sets the exhaustive-atom mass test. This uses the same acquired activity. -/
theorem atom_mass_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    {C : Type*} [Fintype C] (atom : C → Fin N) (χ t : ℝ) (hχ : 0 < χ) :
    (∑ a, likelihood (E.supportHistory ω).x χ t (atom a)) = 1 ↔
      (∑ a, (E.supportHistory ω).x t (atom a)) = χ := by
  exact SupportRead.unit_mass_iff hχ (fun a ↦ (E.supportHistory ω).x t (atom a))

/-- UO1.9's three separately declared utility conventions. A missing
native mark is retained in the parent distribution for all three. -/
inductive UtilityConvention
  | exact | maximizers | majority
  deriving DecidableEq

/-- UO1.1's finite battery, declared before observing any read. Words
index physical protocols; atoms, evidence, frequencies and the positive
unit are external meanings. Menus and utility priority are fixed too.
The game declaration contains its payoff and further comparison data. -/
structure Battery (N : ℕ) (A C : Type*) [Fintype C] where
  words : Finset (List (Fin N))
  conclusions : Finset (Fin N)
  time : List (Fin N) → ℝ≥0
  bar : ℝ
  annotation : List (Fin N) → Fin N → Bool
  atoms : Finset (Fin N)
  evidence : List (Fin N)
  unit : ℝ
  unit_pos : 0 < unit
  frequency : Fin N → ℝ
  frequency_nonnegative : ∀ i ∈ atoms, 0 ≤ frequency i
  frequency_total : ∑ i ∈ atoms, frequency i = 1
  menus : Finset (List (Fin N))
  offered : List (Fin N) → Finset (Fin N)
  offered_nonempty : ∀ w ∈ menus, (offered w).Nonempty
  utility : Fin N → ℝ
  convention : UtilityConvention
  game : Games.GameDeclaration A C

/-- The battery's existing calendar, embedded in each experiment's
declared horizon. This does not choose times after seeing the reads. -/
def Battery.readTimes {A C : Type*} [Fintype C] (B : Battery N A C)
    (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (bounded : ∀ w, B.time w ≤ (E w).horizon) :
    ∀ w, Icc (0 : ℝ) ((E w).horizon : ℝ) :=
  fun w ↦ ⟨B.time w, (B.time w).coe_nonneg, bounded w⟩

/-- UO1.7: the threshold bit of a support history. This same path read
also applies to a member of the constructed physical group. -/
def awareness (x : ℝ → Fin N → ℝ) (bar t : ℝ) (i : Fin N) : Prop := bar ≤ x t i

/-- UO1.9: read the first native V slot without discarding absence.
The same read accepts single-mind and group-member native records. -/
def firstMark (record : ℕ → ActionSlot (Fin N)) : Option (Fin N) :=
  (record 0).2.elim some (fun _ ↦ none)

/-- The common awareness read is the single mind's existing awareness
set, with every own-noise coordinate and native return retained. -/
theorem awareness_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (bar t : ℝ) (i : Fin N) :
    awareness (E.supportHistory ω).x bar t i ↔ i ∈ E.aware ω t bar := Iff.rfl

/-- The probability already used by chapter 10 is exactly this common
threshold read; no second probability instrument or measure is introduced. -/
theorem verdict_read (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0 : ℝ) ((E w).horizon : ℝ)) (bar : ℝ)
    (w : List (Fin N)) (i : Fin N) :
    Logic.verdictProbability E H bar w i =
      (E w).ground.μ.real {ω | awareness ((E w).supportHistory ω).x bar (H w) i} := rfl

/-- UO1.7's event is measurable on the actual own-noise ground, as a
threshold of the adapted activity coordinate at the declared read time. -/
theorem awareness_measurable (E : StateExperiment Ω N n T Λ J)
    (bar : ℝ) (t : ℝ≥0) (i : Fin N) :
    MeasurableSet {ω | awareness (E.supportHistory ω).x bar t i} :=
  measurableSet_le measurable_const
    ((Readiness.activity_adapted E i t).measurable.mono (E.ground.filtration.le t) le_rfl)

/-- UO1.8's fixed-unit activity read is measurable on the same ground.
Its scale is primitive data, and measurability requires no calibration. -/
theorem likelihood_measurable (E : StateExperiment Ω N n T Λ J)
    (χ : ℝ) (t : ℝ≥0) (i : Fin N) :
    Measurable (fun ω ↦ likelihood (E.supportHistory ω).x χ t i) :=
  ((Readiness.activity_adapted E i t).measurable.mono
    (E.ground.filtration.le t) le_rfl).div_const χ

/-- Reading the native slot keeps its actual first label and its no-act
case. Timing, score maximum and priority are those of the native search. -/
theorem firstMark_own (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (ω : Ω) :
    firstMark (fun k ↦ E.supportRecord H false k ω) =
      (((E.supportHistory ω).native H false).search 0).event.map Prod.snd := by
  unfold firstMark
  dsimp only
  rw [E.support_record_eq]
  cases (((E.supportHistory ω).native H false).search 0).event <;> rfl

/-- UO1.9's first label, including no act, is a measurable projection
of the original measurable native slot. No selected-menu conditioning occurs. -/
theorem firstMark_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) :
    Measurable (fun ω ↦ firstMark (fun k ↦ E.supportRecord H false k ω)) := by
  exact (measurable_of_countable
    (f := fun c : Fin N ⊕ Unit ↦ c.elim some (fun _ ↦ none))).comp
      ((E.support_record_measurable H false 0).snd)

/-- UO1.7: on precisely the declared finite battery, equality to the
annotation is equivalent to its positive strict and negative weak tests.
Majority ties are off; untested words and ports receive no certification. -/
theorem majority_annotation_iff {A C : Type*} [Fintype C]
    (B : Battery N A C) (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (bounded : ∀ w, B.time w ≤ (E w).horizon) :
    (∀ w ∈ B.words, ∀ i ∈ B.conclusions,
      Logic.Majority (Logic.verdictProbability E (B.readTimes E bounded) B.bar) w i ↔
        B.annotation w i = true) ↔
    (∀ w ∈ B.words, ∀ i ∈ B.conclusions,
      (B.annotation w i = true →
        1 / 2 < Logic.verdictProbability E (B.readTimes E bounded) B.bar w i) ∧
      (B.annotation w i = false →
        Logic.verdictProbability E (B.readTimes E bounded) B.bar w i ≤ 1 / 2)) := by
  apply forall_congr' fun w ↦ imp_congr_right fun _ ↦
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  cases B.annotation w i <;> simp [Logic.Majority, not_lt]

/-- UO1.8: a finite member-sum read is a probability precisely when
the nonnegative atom activities have the declared total mass. Finite
additivity is supplied by member summation, not by a named union port. -/
theorem probability_iff {C : Type*} [Fintype C] (x : C → ℝ)
    (nonnegative : ∀ i, 0 ≤ x i) {χ : ℝ} (hχ : 0 < χ) :
    FiniteDecision.Probability (fun i ↦ x i / χ) ↔ ∑ i, x i = χ := by
  exact and_iff_right (fun i ↦ div_nonneg (nonnegative i) hχ.le) |>.trans
    (SupportRead.unit_mass_iff hχ x)

/-- UO1.8: the same test on an actual own-noise read, with
nonnegativity derived from the ordinary activity floor. -/
theorem probability_own_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    {C : Type*} [Fintype C] (atom : C → Fin N) {χ : ℝ} (hχ : 0 < χ) (t : ℝ) :
    FiniteDecision.Probability (fun a ↦ likelihood (E.supportHistory ω).x χ t (atom a)) ↔
      ∑ a, (E.supportHistory ω).x t (atom a) = χ :=
  probability_iff _ (fun a ↦ ((E.supportHistory ω).realPath t).property.1 (atom a)) hχ

/-- UO1.8: coordinate frequency calibration of actual reads is exactly
the entry's activity identity for every atom, with a fixed positive unit. -/
theorem calibration_own_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    {C : Type*} (atom : C → Fin N) {χ : ℝ} (hχ : 0 < χ) (t : ℝ) (p : C → ℝ) :
    (∀ a, likelihood (E.supportHistory ω).x χ t (atom a) = p a) ↔
      ∀ a, (E.supportHistory ω).x t (atom a) = χ * p a :=
  SupportRead.calibration_iff hχ _ _

/-- UO1.8: a separately named union matches member summation exactly
when its activity equals the sum; the empty union requires activity zero. -/
theorem named_union_iff (x : ℝ → Fin N → ℝ) {χ : ℝ} (hχ : 0 < χ)
    (t : ℝ) (S : Finset (Fin N)) (named : Fin N) :
    likelihood x χ t named = ∑ i ∈ S, likelihood x χ t i ↔
      x t named = ∑ i ∈ S, x t i := by
  simp only [likelihood, ← Finset.sum_div]
  exact div_left_inj' hχ.ne'

/-- UO1.8 trialwise: the exhaustive member-sum read is an additive
probability almost surely exactly at the almost-sure total-activity test. -/
theorem probability_ae_iff (E : StateExperiment Ω N n T Λ J)
    {C : Type*} [Fintype C] (atom : C → Fin N) {χ : ℝ} (hχ : 0 < χ) (t : ℝ) :
    (∀ᵐ ω ∂E.ground.μ,
      FiniteDecision.Probability (fun a ↦ likelihood (E.supportHistory ω).x χ t (atom a))) ↔
      ∀ᵐ ω ∂E.ground.μ, ∑ a, (E.supportHistory ω).x t (atom a) = χ := by
  exact Filter.eventually_congr (Filter.Eventually.of_forall
    (fun ω ↦ probability_own_iff E ω atom hχ t))

/-- UO1.8 trialwise frequency calibration keeps every atom in the same
almost-sure assertion; a reference-path equality is not used as a mean. -/
theorem calibration_ae_iff (E : StateExperiment Ω N n T Λ J)
    {C : Type*} (atom : C → Fin N) {χ : ℝ} (hχ : 0 < χ) (t : ℝ) (p : C → ℝ) :
    (∀ᵐ ω ∂E.ground.μ, ∀ a, likelihood (E.supportHistory ω).x χ t (atom a) = p a) ↔
      ∀ᵐ ω ∂E.ground.μ, ∀ a, (E.supportHistory ω).x t (atom a) = χ * p a := by
  exact Filter.eventually_congr (Filter.Eventually.of_forall
    (fun ω ↦ calibration_own_iff E ω atom hχ t p))

/-- UO1.8 trialwise named unions keep the same positive unit and
the same simultaneous atom read, including the empty-member case. -/
theorem named_union_ae_iff (E : StateExperiment Ω N n T Λ J)
    {χ : ℝ} (hχ : 0 < χ) (t : ℝ) (S : Finset (Fin N)) (named : Fin N) :
    (∀ᵐ ω ∂E.ground.μ, likelihood (E.supportHistory ω).x χ t named =
      ∑ i ∈ S, likelihood (E.supportHistory ω).x χ t i) ↔
    ∀ᵐ ω ∂E.ground.μ, (E.supportHistory ω).x t named =
      ∑ i ∈ S, (E.supportHistory ω).x t i := by
  exact Filter.eventually_congr (Filter.Eventually.of_forall
    (fun ω ↦ named_union_iff (E.supportHistory ω).x hχ t S named))

/-- UO1.8's finite additive-probability test on exhaustive atoms. This
is a property of the declared event reads, not another activity instrument. -/
def IsProbabilityRead {C : Type*} [Fintype C] (read : Finset C → ℝ) : Prop := by
  classical
  exact read ∅ = 0 ∧ read Finset.univ = 1 ∧ (∀ S, 0 ≤ read S) ∧
    ∀ S U, Disjoint S U → read (S ∪ U) = read S + read U

/-- Every normalized nonnegative atom vector gives a finitely additive
probability read, including the empty event and the full event. -/
theorem member_sum_probability {C : Type*} [Fintype C] (p : C → ℝ)
    (hp : FiniteDecision.Probability p) :
    IsProbabilityRead (fun S ↦ ∑ i ∈ S, p i) := by
  classical
  exact ⟨by simp, hp.2, fun S ↦ Finset.sum_nonneg (fun i _ ↦ hp.1 i),
    fun S U h ↦ Finset.sum_union (f := p) h⟩

/-- Finite additivity determines every event from its singleton reads.
This proves the nontrivial direction of the separately prepared query test. -/
theorem probabilityRead_atoms {C : Type*} [Fintype C] (read : Finset C → ℝ)
    (h : IsProbabilityRead read) (S : Finset C) :
    read S = ∑ i ∈ S, read {i} := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h.1
  | @insert a S ha ih =>
    rw [← Finset.singleton_union,
      h.2.2.2 {a} S (Finset.disjoint_singleton_left.mpr ha), ih]
    simp [ha]

/-- UO1.8: separately prepared queries extend to one additive
probability exactly at the finite nonnegative, normalized atom feasibility
test. The empty read is required to be zero even if it was not queried. -/
theorem query_feasibility_iff {C : Type*} [Fintype C]
    (queries : Finset (Finset C)) (read : Finset C → ℝ) :
    (read ∅ = 0 ∧ ∃ measureRead : Finset C → ℝ,
      IsProbabilityRead measureRead ∧ ∀ S ∈ queries, measureRead S = read S) ↔
    (read ∅ = 0 ∧ ∃ p : C → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      ∀ S ∈ queries, read S = ∑ i ∈ S, p i) := by
  classical
  apply and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨q,hq,hmatch⟩
    refine ⟨fun i ↦ q {i}, fun i ↦ hq.2.2.1 {i}, ?_, ?_⟩
    · exact (probabilityRead_atoms q hq Finset.univ).symm.trans hq.2.1
    · intro S hS
      exact (hmatch S hS).symm.trans (probabilityRead_atoms q hq S)
  · rintro ⟨p,hp,hs,hmatch⟩
    exact ⟨fun S ↦ ∑ i ∈ S, p i, member_sum_probability p ⟨hp,hs⟩,
      fun S hS ↦ (hmatch S hS).symm⟩

/-- UO1.8: pathwise coherent event reads average to a coherent mean.
The probability ground and every read's integrability are the entry's
explicit mean holds; no converse or reference-as-mean claim is made. -/
theorem coherent_mean {C : Type*} [Fintype C] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (read : Ω → Finset C → ℝ) (integrable : ∀ S, Integrable (fun ω ↦ read ω S) μ)
    (coherent : ∀ᵐ ω ∂μ, IsProbabilityRead (read ω)) :
    IsProbabilityRead (fun S ↦ ∫ ω, read ω S ∂μ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (∫ ω, read ω ∅ ∂μ) = ∫ _, (0 : ℝ) ∂μ :=
        integral_congr_ae (coherent.mono fun _ h ↦ h.1)
      _ = 0 := by simp
  · calc
      (∫ ω, read ω Finset.univ ∂μ) = ∫ _, (1 : ℝ) ∂μ :=
        integral_congr_ae (coherent.mono fun _ h ↦ h.2.1)
      _ = 1 := by simp
  · intro S
    exact integral_nonneg_of_ae (coherent.mono fun _ h ↦ h.2.2.1 S)
  · intro S U hSU
    calc
      (∫ ω, read ω (S ∪ U) ∂μ) = ∫ ω, read ω S + read ω U ∂μ :=
        integral_congr_ae (coherent.mono fun _ h ↦ h.2.2.2 S U hSU)
      _ = (∫ ω, read ω S ∂μ) + ∫ ω, read ω U ∂μ :=
        integral_add (integrable S) (integrable U)

/-- UO1.8: mean calibration is the coordinate expectation test, with
integrability stated explicitly. It is weaker than an almost-sure equality. -/
def MeanCalibrated (E : StateExperiment Ω N n T Λ J) (χ t : ℝ)
    (atoms : Finset (Fin N)) (p : Fin N → ℝ) : Prop :=
  ∀ i ∈ atoms, Integrable (fun ω ↦ likelihood (E.supportHistory ω).x χ t i) E.ground.μ ∧
    (∫ ω, likelihood (E.supportHistory ω).x χ t i ∂E.ground.μ) = p i

/-- Exact trialwise frequency calibration supplies its integrability
and the mean calibration, since the calibrated read is almost surely constant. -/
theorem trialwise_implies_mean (E : StateExperiment Ω N n T Λ J) (χ t : ℝ)
    (atoms : Finset (Fin N)) (p : Fin N → ℝ)
    (calibrated : ∀ᵐ ω ∂E.ground.μ, ∀ i ∈ atoms,
      likelihood (E.supportHistory ω).x χ t i = p i) :
    MeanCalibrated E χ t atoms p := by
  have := E.ground.probability
  intro i hi
  have he := calibrated.mono fun _ h ↦ h i hi
  refine ⟨(integrable_const (p i)).congr (Filter.EventuallyEq.symm he), ?_⟩
  rw [integral_congr_ae he]
  simp

/-- UO1.9's native first-mark distribution on the complete Option
alphabet. Absence has its own mass and is never renormalized away. -/
def firstLaw (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) :
    MarkedMass (Option (Fin N)) := by
  have := E.ground.probability
  exact MarkedMass.ofLaw E.ground.μ
    (fun ω ↦ firstMark (fun k ↦ E.supportRecord H false k ω)) (firstMark_measurable E H)

/-- The first-mark mass is its actual ground probability, rather than
a surrogate law supplied to a utility test. This includes the no-act mark. -/
theorem firstLaw_actual (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (i : Option (Fin N)) :
    (firstLaw E H).mass i = E.ground.μ.real
      {ω | firstMark (fun k ↦ E.supportRecord H false k ω) = i} := rfl

/-- UO1.9: exact agreement with a declared selected utility maximizer
is exactly probability one for that actual first mark. No other test,
including the strict-majority convention, is substituted for this one. -/
theorem exact_utility_iff (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (i : Fin N) :
    (∀ᵐ ω ∂E.ground.μ, firstMark (fun k ↦ E.supportRecord H false k ω) = some i) ↔
      (firstLaw E H).mass (some i) = 1 := by
  have := E.ground.probability
  rw [firstLaw_actual, measureReal_def, ENNReal.toReal_eq_one_iff]
  exact mem_ae_iff_prob_eq_one
    ((firstMark_measurable E H) (measurableSet_singleton (some i)))

/-- The independently declared utility-maximizer set uses the full
offered menu. Ties remain in this set; the priority-selected standard
instead tests its one declared selected option. -/
def maximizers (menu : Finset (Fin N)) (utility : Fin N → ℝ) : Finset (Fin N) := by
  classical
  exact menu.filter (fun i ↦ ∀ j ∈ menu, utility j ≤ utility i)

/-- UO1.9: support on utility maximizers is exactly total native
first-mark mass one on that finite set. No-act and off-menu acts remain
errors, even if the conditional-on-acting choice would be optimal. -/
theorem maximizer_support_iff (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (menu : Finset (Fin N)) (utility : Fin N → ℝ) :
    (∀ᵐ ω ∂E.ground.μ, ∃ i ∈ maximizers menu utility,
      firstMark (fun k ↦ E.supportRecord H false k ω) = some i) ↔
      ∑ i ∈ maximizers menu utility, (firstLaw E H).mass (some i) = 1 := by
  classical
  have := E.ground.probability
  let mark := fun ω ↦ firstMark (fun k ↦ E.supportRecord H false k ω)
  let S := (maximizers menu utility).image some
  have hm : Measurable mark := firstMark_measurable E H
  have he : {ω | ∃ i ∈ maximizers menu utility, mark ω = some i} =
      mark ⁻¹' (↑S : Set (Option (Fin N))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, S, Finset.mem_image]
    exact exists_congr fun i ↦ and_congr_right fun _ ↦ eq_comm
  have hs : MeasurableSet (mark ⁻¹' (↑S : Set (Option (Fin N)))) :=
    hm (S.finite_toSet.measurableSet)
  have hsum : (∑ i ∈ maximizers menu utility, (firstLaw E H).mass (some i)) =
      E.ground.μ.real (mark ⁻¹' (↑S : Set (Option (Fin N)))) := by
    rw [← sum_measureReal_preimage_singleton S
      (fun r _ ↦ hm (measurableSet_singleton r))]
    dsimp only [S]
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ h
      exact Option.some.inj h
  rw [hsum, measureReal_def, ENNReal.toReal_eq_one_iff]
  change {ω | ∃ i ∈ maximizers menu utility, mark ω = some i} ∈ ae E.ground.μ ↔ _
  rw [he]
  exact mem_ae_iff_prob_eq_one hs

/-- UO1.9's declared strict-majority convention, on the unconditioned
native first-mark distribution. This definition does not assert exact agreement. -/
def MajorityUtility (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (selected : Fin N) : Prop :=
  1 / 2 < (firstLaw E H).mass (some selected)

/-- The finite deterministic utility test is the native maximum and
fixed-priority test on the declared comparison menu. This is the required
linear system, with strict inequalities against higher-priority rivals. -/
theorem utility_priority_iff (menu : Finset (Fin N)) (utility : Fin N → ℝ) (i : Fin N) :
    (i ∈ menu ∧ (∀ j ∈ menu, utility j ≤ utility i) ∧
      ∀ j ∈ menu, utility j = utility i → i ≤ j) ↔
    (i ∈ menu ∧ ∀ j ∈ menu, utility j ≤ utility i ∧ (j < i → utility j < utility i)) := by
  constructor
  · rintro ⟨hi,hm,hp⟩
    refine ⟨hi,fun j hj ↦ ⟨hm j hj,fun hji ↦ ?_⟩⟩
    exact lt_of_le_of_ne (hm j hj) (fun he ↦ (not_le_of_gt hji) (hp j hj he))
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun j hj ↦ (h j hj).1,fun j hj he ↦ ?_⟩
    by_contra hn
    exact (ne_of_lt ((h j hj).2 (lt_of_not_ge hn))) he

/-- UO1.9: one common utility vector rationalizes every row of a
finite selected table exactly when the finite weak/strict linear system
is feasible. The selected labels and menus are primitive battery data. -/
theorem utility_feasibility {Q : Type*} (menu : Q → Finset (Fin N)) (selected : Q → Fin N) :
    (∃ utility : Fin N → ℝ, ∀ q,
      selected q ∈ menu q ∧ (∀ j ∈ menu q, utility j ≤ utility (selected q)) ∧
        ∀ j ∈ menu q, utility j = utility (selected q) → selected q ≤ j) ↔
    (∃ utility : Fin N → ℝ, ∀ q,
      selected q ∈ menu q ∧ ∀ j ∈ menu q,
        utility j ≤ utility (selected q) ∧
          (j < selected q → utility j < utility (selected q))) := by
  exact exists_congr fun u ↦ forall_congr' fun q ↦ utility_priority_iff (menu q) u (selected q)

/-- UO1.1: the first three outputs of the one declared instrument are
the existing awareness, likelihood and firstMark reads. Its input is the
same support path and native V record, with no dynamics supplied here. -/
def Battery.read {A C : Type*} [Fintype C] (B : Battery N A C)
    (x : ℝ → Fin N → ℝ) (record : ℕ → ActionSlot (Fin N)) (w : List (Fin N)) :
    (Fin N → Prop) × (Fin N → ℝ) × Option (Fin N) :=
  (awareness x B.bar (B.time w), likelihood x B.unit (B.time w), firstMark record)

/-- UO1.1 on every admitted single mind, on its own noise: all three
finite reads are projections of this very support history and native
record. Meanings, menu, unit and read time were fixed in the battery. -/
theorem battery_own_reads {A C : Type*} [Fintype C] (B : Battery N A C)
    (E : List (Fin N) → StateExperiment Ω N n T Λ J) (w : List (Fin N)) (ω : Ω) :
    B.read ((E w).supportHistory ω).x
      (fun k ↦ (E w).supportRecord (B.time w) false k ω) w =
      ((fun i ↦ i ∈ (E w).aware ω (B.time w) B.bar),
        (fun i ↦ ((E w).supportHistory ω).x (B.time w) i / B.unit),
        ((((E w).supportHistory ω).native (B.time w) false).search 0).event.map Prod.snd) := by
  rw [Battery.read, firstMark_own]
  rfl

/-- UO1.7--9 use exactly the same path and native-record reads for a
group member as for a single mind. The group/member identification is
derived by the original coupled solver, not supplied as a premise. -/
theorem group_reads {A : Type*} [Fintype A] [Nonempty A] {H : ℝ}
    {K d : A → ℕ} {U V : A → Type*} [∀ a, Fintype (U a)] [∀ a, Fintype (V a)]
    (D : PhysicalGroupData A H K d U V) (a : A) (χ bar : ℝ) (t : HorizonTime H)
    (i : Fin (K a)) :
    (awareness (fun s ↦ mindActivity ((D.path a).IccExtend D.horizon_nonneg s).val)
      bar t i ↔
      bar ≤ mindActivity (((D.single D.history a).coupledPath) t).val i) ∧
    (likelihood (fun s ↦ mindActivity ((D.path a).IccExtend D.horizon_nonneg s).val)
      χ t i = mindActivity (((D.single D.history a).coupledPath) t).val i / χ) ∧
    firstMark (D.history (a,false)).val.val =
      firstMark (((D.single D.history a).coupledHistory false).val.val) := by
  have hh := physical_group_member_additive_floor_corner D a
  have hr := congrFun hh.1 false
  simp only [awareness, likelihood, hh.2, hr, ContinuousMap.IccExtend,
    ContinuousMap.coe_mk, Set.IccExtend_val, iff_self, and_self]

section Group
variable {A : Type*} [Fintype A] [Nonempty A]
  {K d : A → ℕ} {U V : A → Type*} [∀ a, Fintype (U a)] [∀ a, Fintype (V a)]
  {I : (a : A) → EquationInstance (K a) (d a) (U a) (V a) J}
  {G : EquationGround Ω J}
  (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (K a) (d a) (U a) (V a))
local notation "P" => W.program admission constant complete start

/-- UO1.10's finite parent mark retains every member's native first V
label before applying any game interpretation, alongside the declared
free flag and feedback. Off-menu and absent native outcomes remain distinct. -/
abbrev NativeMark (A : Type*) (K : A → ℕ) (D : Type*) :=
  Bool × ((a : A) → Option (Fin (K a))) × (A → D)

/-- The settled instrument reads the same firstMark used by UO1.9,
on each actual completed native record. Free/feedback maps are fixed
protocol data; no act table is supplied to this constructor. -/
def completedMark {D : Type*} (H : ℝ≥0)
    (free : (P H).Record × ℝ≥0 → Bool) (feedback : (P H).Record × ℝ≥0 → A → D)
    (r : (P H).Record × ℝ≥0) : NativeMark A K D :=
  (free r, (fun a ↦ firstMark (r.1.2 (a,false)).val.val), feedback r)

omit [Fintype A] [Nonempty A] in
/-- Measurability follows from the original native record and the
declared measurable free flag and feedback; no probability of a
nonmeasurable read is taken by the settled tests. -/
theorem completedMark_measurable {D : Type*} [MeasurableSpace D] (H : ℝ≥0)
    (free : (P H).Record × ℝ≥0 → Bool) (feedback : (P H).Record × ℝ≥0 → A → D)
    (hf : Measurable free) (hd : Measurable feedback) :
    Measurable (completedMark W admission constant complete start H free feedback) := by
  refine hf.prodMk ((Measurable.of_eval fun a ↦ ?_).prodMk hd)
  exact (measurable_of_countable (f := fun c : Fin (K a) ⊕ Unit ↦
    c.elim some (fun _ ↦ none))).comp
    (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply (a,false)).comp
        measurable_fst.snd)))).snd)

/-- UO1.10 uses a declared interpretation of native labels. A missing
native act or a native label outside its game's menu yields the retained
None outcome; the raw parent mark still distinguishes the two causes. -/
def nativeInstrument {C D : Type*}
    (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D) :
    StageInstrument (NativeMark A K D) A (Option C) D where
  free := Prod.fst
  act := fun r a ↦ (r.2.1 a).bind (decode a)
  record := fun r ↦ r.2.2
  nullRecord := nullRecord

omit [Fintype A] [Nonempty A] in
/-- The no-act test is exactly the union of absent marks and native
labels outside the declared menu. Neither is silently filtered from play. -/
theorem native_invalid_iff {C D : Type*}
    (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D)
    (r : NativeMark A K D) (a : A) :
    (nativeInstrument decode nullRecord).act r a = none ↔
      r.2.1 a = none ∨ ∃ i, r.2.1 a = some i ∧ decode a i = none := by
  change (r.2.1 a).bind (decode a) = none ↔ _
  cases h : r.2.1 a <;> simp

/-- The complete constructed mark agrees almost surely with its read
of the original group's completed history, including its native V slots.
This identifies the law's act read rather than assuming that identification. -/
theorem completedMark_actual {D : Type*} (τ : Ω → ℝ≥0) (H : ℝ≥0)
    (participants : List A) (free : (P H).Record × ℝ≥0 → Bool)
    (feedback : (P H).Record × ℝ≥0 → A → D) :
    (fun ω ↦ completedMark W admission constant complete start H free feedback
      (W.actualCompletedRecord admission constant complete start τ H participants ω)) =ᵐ[G.μ]
    fun ω ↦ completedMark W admission constant complete start H free feedback
      (W.completedRecord admission constant complete start H participants
        (W.currentState admission constant complete start τ ω,
          BrownianFiltration.continuousFuture
            (Sum.elim G.brownian W.world.privateSource) τ ω)) := by
  filter_upwards [W.completedRecord_actual admission constant complete start τ H participants]
    with ω he
  rw [he]

variable {C D : Type*} [Fintype C] [Fintype D] [LinearOrder C] [DecidableEq A]
  [MeasurableSpace D] [MeasurableSingletonClass D] [DecidableEq D]

/-- UO1.10 on the class's reached free-act law: exact stage Nash is
zero missing/off-menu mass, product actual marginals and zero unilateral
regret. The parent law is constructed from the native completed mark above;
the reached-flow and positive-free-mass selection are the entry's holds. -/
theorem native_nash_iff (preparation : GroupPreparation G) (H : ℝ≥0)
    (participants : List A) (free : (P H).Record × ℝ≥0 → Bool)
    (feedback : (P H).Record × ℝ≥0 → A → D)
    (hf : Measurable free) (hd : Measurable feedback)
    (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D)
    (game : Games.StageComparison A C) (fallback : C)
    (r : W.ReachedStage admission constant complete start preparation H participants
      (completedMark W admission constant complete start H free feedback)
      (completedMark_measurable W admission constant complete start H free feedback hf hd)
      (nativeInstrument decode nullRecord)) :
    let S := W.reachedStage admission constant complete start r
    Games.EquilibriumLabel.nash ∈ Games.declaredLabels S (.original game fallback) ↔
      (∀ s : A → Option C, (∃ a, s a = none) → S.joint s = 0) ∧
      Games.ProductLaw (S.originalView fallback).joint (S.originalView fallback).marginal ∧
      ∀ a, Finset.univ.sup' ⟨fallback, Finset.mem_univ fallback⟩
        (Games.gamePayoff (S.originalView fallback).marginal game.payoff a) -
        FiniteDecision.mean ((S.originalView fallback).marginal a)
          (Games.gamePayoff (S.originalView fallback).marginal game.payoff a) = 0 := by
  let : Nonempty C := ⟨fallback⟩
  dsimp only
  change (_ ∧ Games.StageNash _ _) ↔ _
  rw [StageFlow.noActZero_iff, Games.stage_nash_iff]

/-- UO1.10's reached object is constructed under the entry's positive
block-minorization hold. Positive free mass is its normalization hold.
The actual mark is the native first-act projection, and the game is the
one already declared in the same battery. No invariant law is supplied. -/
theorem battery_equilibrium_exists {M : ℕ} (B : Battery M A C)
    (preparation : GroupPreparation G) (H : ℝ≥0) (participants : List A)
    (free : (P H).Record × ℝ≥0 → Bool) (feedback : (P H).Record × ℝ≥0 → A → D)
    (hf : Measurable free) (hd : Measurable feedback)
    (decode : (a : A) → Fin (K a) → Option C) (nullRecord : D)
    (ν : Measure (P H).State) [IsProbabilityMeasure ν] (ε : ENNReal)
    (hε : ε ≤ 1) (hpos : ε ≠ 0) (m : ℕ) (hm : 0 < m)
    (minor : ∀ x, ε • ν ≤ MinorizedInvariant.power
      (W.completedKernel admission constant complete start H participants) m x) :
    ∃ (π : Measure (P H).State) (hp : IsProbabilityMeasure π),
      W.completedReached admission constant complete start preparation.time H participants π ∧
      (letI := hp
       0 < (W.completedMarkedLaw admission constant complete start H participants π
         (completedMark W admission constant complete start H free feedback)
         (completedMark_measurable W admission constant complete start H free feedback
           hf hd)).accepted
           (nativeInstrument decode nullRecord).free →
       ∃ v, W.equilibriumMap admission constant complete start preparation H participants
         (completedMark W admission constant complete start H free feedback)
         (completedMark_measurable W admission constant complete start H free feedback hf hd)
         (nativeInstrument decode nullRecord) B.game = {v} ∧ v.1 = π) :=
  W.equilibriumMap_singleton admission constant complete start
    (preparation := preparation) (H := H) (participants := participants)
    (mark := completedMark W admission constant complete start H free feedback)
    (hm := completedMark_measurable W admission constant complete start H free feedback hf hd)
    (instrument := nativeInstrument decode nullRecord) (d := B.game) ν ε hε hpos m hm minor

end Group

end
end MindFormal.A640Standards.ReadObject
