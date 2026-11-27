import MindTag
import MindFormal.Tools.CompanionObservation.Testing
import MindFormal.Chapters.Ch14.ObservedQuotient
import MindFormal.Chapters.Ch14.Transports

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Complete controlled record-law profile, restricted to allowed protocols. -/
def controlledProfile {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (m : M) : allowed → Measure R :=
  fun p ↦ law p m

def controlledObservation {P M R : Type*} [MeasurableSpace R]
    (law : P → M → Measure R) (allowed : Set P) (m : M) :
    Set.range (controlledProfile law allowed) :=
  ⟨controlledProfile law allowed m, ⟨m, rfl⟩⟩

/-- 11.2.1: for declared controlled complete-record laws `law`, allowed
protocols and a measurable search quantity, measurable recovery from the
controlled law profile is equivalent to constancy on its fibers. The
instrument has the stated final measurable structure; this condition is
retained rather than inferring a measurable estimator from a set quotient. -/
@[clause "11.2" 1]
theorem result_11_2_1 {P M R V : Type*} [MeasurableSpace M]
    [MeasurableSpace R] [MeasurableSpace V]
    (law : P → M → Measure R) (allowed : Set P)
    (quantity : M → V) (hq : Measurable quantity)
    (instrument : ∀ s : Set (Set.range (controlledProfile law allowed)),
      MeasurableSet (controlledObservation law allowed ⁻¹' s) → MeasurableSet s) :
    (∃ recover : Set.range (controlledProfile law allowed) → V,
      Measurable recover ∧ ∀ m, recover (controlledObservation law allowed m) = quantity m) ↔
      ∀ m m', (∀ p ∈ allowed, law p m = law p m') → quantity m = quantity m' := by
  have ho : Function.Surjective (controlledObservation law allowed) := by
    rintro ⟨l, m, rfl⟩
    exact ⟨m, rfl⟩
  rw [measurable_recovery_iff _ ho instrument quantity hq]
  have he (m m' : M) : controlledObservation law allowed m =
      controlledObservation law allowed m' ↔ ∀ p ∈ allowed, law p m = law p m' := by
    constructor
    · intro h p hp
      exact congrFun (congrArg Subtype.val h) ⟨p, hp⟩
    · intro h
      apply Subtype.ext
      funext p
      exact h p p.property
  simp only [he]

/-- 07.3.1: if the retained conditional distributions of two preparations
agree for every allowed continuation protocol, applying that protocol's
common continuation kernel and later record read preserves equality. The
retained laws and kernels are the declared complete causal instrument;
no erased distinction is reconstructed by record postprocessing. -/
@[clause "07.3" 1]
theorem result_07_3_1 {P M X Y R : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace R]
    (retained : P → M → Measure X) (allowed : Set P)
    (continuation : P → Kernel X Y) (laterRead : P → Y → R)
    (m m' : M) (equal : ∀ p ∈ allowed, retained p m = retained p m') :
    ∀ p ∈ allowed, ((continuation p) ∘ₘ retained p m).map (laterRead p) =
      ((continuation p) ∘ₘ retained p m').map (laterRead p) :=
  fun p hp ↦ erased_kernel _ _ _ _ (equal p hp)

/-- 11.3.1: for a nonempty finite family of jointly defined integrable
random bounds, the expectation of their pointwise maximum is at least the
maximum of their expectations. No independence of the arguments is used. -/
@[clause "11.3" 1]
theorem result_11_3_1 {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (hs : s.Nonempty) (X : ι → Ω → ℝ)
    (integrable : ∀ i ∈ s, Integrable (X i) μ) :
    s.sup' hs (fun i ↦ ∫ ω, X i ω ∂μ) ≤
      ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ :=
  finite_max_expectation μ s hs X integrable

/-- 11.3.2: a constructed fair two-point probability space has numerator
one and positive denominator one or two. The mean ratio is three quarters,
whereas the ratio of means is two thirds, so these operations can differ. -/
@[clause "11.3" 2]
theorem result_11_3_2 :
    ∃ (μ : Measure Bool) (A B : Bool → ℝ), IsProbabilityMeasure μ ∧
      (∀ b, A b = 1 ∧ 0 < B b) ∧
      (∫ b, A b / B b ∂μ) = 3 / 4 ∧
      (∫ b, A b ∂μ) / (∫ b, B b ∂μ) = 2 / 3 ∧
      (∫ b, A b / B b ∂μ) ≠ (∫ b, A b ∂μ) / (∫ b, B b ∂μ) := by
  obtain ⟨μ, A, B, hp, hab, hr, hq⟩ := ratio_counterexample
  exact ⟨μ, A, B, hp, hab, hr, hq, by rw [hr, hq]; norm_num⟩

/-- 11.3.3: for a declared Lipschitz composite bound on its complete joint
argument space, its output distance at two arguments is at most the given
Lipschitz constant times their argument distance. -/
@[clause "11.3" 3]
theorem result_11_3_3 {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (K : ℝ≥0) (f : X → Y) (hf : LipschitzWith K f)
    (arguments arguments' : X) :
    dist (f arguments) (f arguments') ≤ K * dist arguments arguments' :=
  lipschitz_joint_bound f hf arguments arguments'

/-- 11.4.1: the declared deadline record instrument gives measurable
coupled reads X and Y on one probability space, with a measurable
disagreement event of probability at most epsilon. Their record-law total
variation is at most that actual probability and hence at most epsilon. -/
@[clause "11.4" 1]
theorem result_11_4_1 {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → R)
    (hX : Measurable X) (hY : Measurable Y)
    (hD : MeasurableSet {ω | X ω ≠ Y ω}) (ε : ℝ)
    (coupling : μ.real {ω | X ω ≠ Y ω} ≤ ε) :
    recordTV (μ.map X) (μ.map Y) ≤ μ.real {ω | X ω ≠ Y ω} ∧
      recordTV (μ.map X) (μ.map Y) ≤ ε := by
  have h := coupling_tv_bound μ X Y hX hY hD
  exact ⟨h, h.trans coupling⟩

/-- 11.4.2: under the same measurable complete-record coupling and its
epsilon disagreement bound, every measurable randomized test valued in
[0,1] has equal-prior error at least (1-epsilon)/2. The coupling is the
printed supplied premise; no native opportunity event is assumed or built. -/
@[clause "11.4" 2]
theorem result_11_4_2 {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → R)
    (hX : Measurable X) (hY : Measurable Y)
    (hD : MeasurableSet {ω | X ω ≠ Y ω}) (ε : ℝ)
    (coupling : μ.real {ω | X ω ≠ Y ω} ≤ ε)
    (test : R → ℝ) (ht : Measurable test) (hb : ∀ x, test x ∈ Icc (0 : ℝ) 1) :
    (1 - ε) / 2 ≤ equalPriorError (μ.map X) (μ.map Y) test :=
  testing_error_bound _ _ ((coupling_tv_bound μ X Y hX hY hD).trans coupling) test ht hb

/-- 11.4.3: at a fixed declared finite-record instrument, an exclusion law
and rare-opportunity laws with separate record couplings of the stated
marginals and disagreement probabilities at most epsilon_n tending to zero
admit no uniform positive testing advantage. For every advantage there is
a family member against which every measurable randomized test has error
greater than one half minus it. No common realization of all couplings is
required. -/
@[clause "11.4" 3]
theorem result_11_4_3 {R : Type*} [MeasurableSpace R]
    (excluded : Measure R) [IsProbabilityMeasure excluded]
    (rare : ℕ → Measure R) [∀ n, IsProbabilityMeasure (rare n)]
    (paired : ℕ → Measure (R × R)) [∀ n, IsProbabilityMeasure (paired n)]
    (left : ∀ n, (paired n).map Prod.fst = excluded)
    (right : ∀ n, (paired n).map Prod.snd = rare n)
    (hD : MeasurableSet {p : R × R | p.1 ≠ p.2})
    (ε : ℕ → ℝ) (coupling : ∀ n, (paired n).real {p | p.1 ≠ p.2} ≤ ε n)
    (vanishes : Tendsto ε atTop (𝓝 0)) :
    ∀ advantage : ℝ, 0 < advantage → ∃ n,
      ∀ test : R → ℝ, Measurable test → (∀ x, test x ∈ Icc (0 : ℝ) 1) →
        1 / 2 - advantage < equalPriorError excluded (rare n) test := by
  intro advantage ha
  apply no_uniform_test excluded rare ε _ vanishes advantage ha
  intro n
  have h := coupling_tv_bound (paired n) Prod.fst Prod.snd measurable_fst measurable_snd hD
  rw [left n, right n] at h
  exact h.trans (coupling n)

/-- 07.7.2: equal complete tested record laws at parameter values a and b
force every measurable real estimator's worst squared risk to be at least
(a-b)^2/4. Risks are extended nonnegative integrals, so infinite risk is
included without a moment assumption. -/
@[clause "07.7" 2]
theorem result_07_7_2 {R : Type*} [MeasurableSpace R]
    (μ ν : Measure R) [IsProbabilityMeasure μ] (equal : μ = ν)
    (a b : ℝ) (estimate : R → ℝ) (he : Measurable estimate) :
    ENNReal.ofReal ((a - b) ^ 2 / 4) ≤
      max (squaredRisk μ a estimate) (squaredRisk ν b estimate) := by
  rw [← equal]
  exact two_point_risk μ estimate he a b

/-- 07.7.1: a fixed nonzero hidden-parameter separation and equal entire
tested record laws at every admitted record length give one positive
squared-risk floor (a-b)^2/4 for all lengths and all measurable estimators.
Record equivalence is the printed family premise, not an existence claim. -/
@[clause "07.7" 1]
theorem result_07_7_1 {R : ℕ → Type*} [∀ n, MeasurableSpace (R n)]
    (μ ν : ∀ n, Measure (R n)) [∀ n, IsProbabilityMeasure (μ n)]
    (equal : ∀ n, μ n = ν n) (a b : ℝ) (separated : a ≠ b) :
    0 < ENNReal.ofReal ((a - b) ^ 2 / 4) ∧
      ∀ n (estimate : R n → ℝ), Measurable estimate →
        ENNReal.ofReal ((a - b) ^ 2 / 4) ≤
          max (squaredRisk (μ n) a estimate) (squaredRisk (ν n) b estimate) := by
  refine ⟨ENNReal.ofReal_pos.mpr (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr separated))
    (by norm_num)), ?_⟩
  intro n estimate he
  rw [← equal n]
  exact two_point_risk (μ n) estimate he a b

section NativeScale
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 07.7.3: an actual scale-two transport of an admitted native experiment
supplies the record-equivalent pair for the permitted uncalibrated
activity/focus/action instrument. The deterministic initial relation and
value calibrations select the hidden quantities. Full own state-dependent
loading, original sources, causal world and both native clocks are
transported; no equality of records or transported coordinates is assumed.
Every measurable estimator has relation floor relation^2/4 and value floor
value^2/16, positive whenever its calibrated magnitude is nonzero. -/
@[clause "07.7" 3]
theorem result_07_7_3 (E : StateExperiment Ω N n T Λ J)
    (i j : Fin N) (b : Fin n) (z : T) (relation value : ℝ)
    (hW : ∀ ω, (E.start.state ω).val (.inl (i, j)) = relation)
    (hv : ∀ ω, (E.start.state ω).val (.inr (.inr (.inl (i, b, z)))) = value) :
    let E' := UnitTransport.experiment E 2 (by norm_num)
    RevealedChoice.activityRecordLaw E' = RevealedChoice.activityRecordLaw E ∧
    (∀ ω, (E'.start.state ω).val (.inl (i, j)) = 2 * relation ∧
      (E'.start.state ω).val (.inr (.inr (.inl (i, b, z)))) = value / 2) ∧
    ∀ estimate : ((HorizonTime (E.horizon : ℝ) → Fin N → ℝ) ×
        (Bool → ℕ → ActionSlot (Fin N))) → ℝ,
      Measurable estimate →
      ENNReal.ofReal (relation ^ 2 / 4) ≤
        max (squaredRisk (RevealedChoice.activityRecordLaw E) relation estimate)
          (squaredRisk (RevealedChoice.activityRecordLaw E') (2 * relation) estimate) ∧
      ENNReal.ofReal (value ^ 2 / 16) ≤
        max (squaredRisk (RevealedChoice.activityRecordLaw E) value estimate)
          (squaredRisk (RevealedChoice.activityRecordLaw E') (value / 2) estimate) := by
  have := E.ground.probability
  have hp : IsProbabilityMeasure (RevealedChoice.activityRecordLaw E) :=
    (Measure.isProbabilityMeasure_map_iff
      (RevealedChoice.activity_record_measurable E).aemeasurable).mpr E.ground.probability
  refine ⟨UnitTransport.activity_record_law E 2 (by norm_num), ?_, ?_⟩
  · intro ω
    constructor
    · change 2 * (E.start.state ω).val (.inl (i, j)) = _
      rw [hW]
    · change (2 : ℝ)⁻¹ * (E.start.state ω).val (.inr (.inr (.inl (i, b, z)))) = _
      rw [hv]
      ring
  · intro estimate he
    rw [UnitTransport.activity_record_law]
    have hr := two_point_risk (RevealedChoice.activityRecordLaw E) estimate he relation
      (2 * relation)
    have hv' := two_point_risk (RevealedChoice.activityRecordLaw E) estimate he value (value / 2)
    convert And.intro hr hv' using 2 <;> congr 1 <;> ring
end NativeScale

end
end MindFormal.CompanionObservation
