import MindFormal.Tools.A617PaperConsumers.InteractiveInformation
import MindFormal.Chapters.Ch11.InformationOwn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Page
open scoped NNReal

variable {Ω Ω' Y U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Y]
  [MeasurableSpace U]
  {N n N' n' : ℕ} {T Λ J T' Λ' J' : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] [Fintype T'] [Fintype Λ'] [Fintype J']

/-- The entire continuous state history, both complete timed native records,
and an arbitrary additional available record (received input, initial
information, and test randomization may all be included here). -/
abbrev FullRecord (N n : ℕ) (T Λ : Type*) (H : ℝ≥0) (Y : Type*) :=
  Y × (Icc (0 : ℝ) (H : ℝ) → MindState (Fin N) n T Λ) ×
    (Bool → ℕ → ActionSlot (Fin N))

def fullRecord (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (extra : Ω → Y)
    (ω : Ω) : FullRecord N n T Λ H Y :=
  (extra ω, (fun t ↦ (E.supportHistory ω).state t), fun c k ↦ E.supportRecord H c k ω)

theorem full_record_measurable (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (extra : Ω → Y) (he : Measurable extra) : Measurable (fullRecord E H extra) := by
  apply he.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro t
    exact available_read_measurable E ⟨t, t.property.1⟩ Prod.fst measurable_fst
  · exact measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun k ↦
      E.support_record_measurable H c k

/-- CO1.1 on any complete available-record laws, including randomized reads
and native responses measured on those records. The optimum here is an
abstract measurable decision, not a supplied native response operation. -/
def RecordInformation (μ ν : Measure Y) : Prop :=
  MeasurableSet (densityDecision μ ν) ∧
  binaryRisk μ ν (densityDecision μ ν) = (1 - totalVariation μ ν) / 2 ∧
  (∀ A : Set Y, MeasurableSet A → 1 - totalVariation μ ν ≤ μ.real A + ν.real Aᶜ) ∧
  (∀ ε : ℝ, (∃ A : Set Y, MeasurableSet A ∧ binaryRisk μ ν A ≤ ε) ↔
    1 - 2 * ε ≤ totalVariation μ ν) ∧
  (μ = ν → ∀ A : Set Y, MeasurableSet A → 1 ≤ μ.real A + ν.real Aᶜ)

theorem record_information (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : RecordInformation μ ν := by
  refine ⟨densityDecision_measurable μ ν, (binary_optimum μ ν).1,
    fun A hA ↦ binary_errors_lower μ ν hA, binary_error_possible μ ν, ?_⟩
  intro he A hA
  rw [he]
  exact (probReal_add_probReal_compl hA).ge

/-- 25.2.18. P: opposite interpretations' complete available record laws,
including their initial information and test randomization. H: probability
laws. Agreement of the conditional received channels at every accessible
history is propagated through the common native instrument to equality of
the complete augmented history laws, at every finite interaction depth.
C: the TV two-error floor, attained equal-prior abstract record optimum and
exact information threshold. Also supplied is measurability of the entire
continuous native state and both full timed records for every admitted
experiment, augmented by any measurable received-input/initial record. No
terminal-only observation, hidden semantic annotation, native free decoder,
or sufficiency for both individual errors is asserted. -/
@[clause "25.2" 18]
theorem result_25_2_18_L622 (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    RecordInformation μ ν ∧
    (∀ (initial : Measure Y) (channel₀ channel₁ : ℕ → ProbabilityTheory.Kernel Y U)
      (native : ℕ → ProbabilityTheory.Kernel U Y),
      (∀ n, ∀ᵐ r ∂interactiveLaw initial channel₀ native n, channel₀ n r = channel₁ n r) →
      ∀ n, interactiveLaw initial channel₀ native n = interactiveLaw initial channel₁ native n) ∧
    (∀ (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (extra : Ω → Y),
      Measurable extra → Measurable (fullRecord E H extra)) :=
  ⟨record_information μ ν, interactive_laws_equal, full_record_measurable⟩

/-- 25.2.23 (CO1.2). P: conditional no-reveal event probabilities and the
complete record laws after m opportunities. H: initial no-reveal mass one,
conditional survival factor 1-pi at each opportunity, a common no-reveal
record law, and mutually exclusive error-free revealing records as encoded
by RevealingRecord. C: exact (1-pi)^m survival, TV 1-(1-pi)^m, attained
optimal equal-prior record error one half that survival, and the matching
lower bound for every record test. The hypothesis is about received evidence
with all native dynamics continuing; acquisition/return errors are additional. -/
@[clause "25.2" 23]
theorem result_25_2_23_L622 (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    (noReveal : ℕ → Set Ω) (π : ℝ)
    (hzero : μ₀.real (noReveal 0) = 1)
    (hnext : ∀ m, μ₀.real (noReveal (m + 1)) = (1 - π) * μ₀.real (noReveal m))
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : ℕ) (hrecord : RevealingRecord μ ν (μ₀.real (noReveal m))) :
    μ₀.real (noReveal m) = (1 - π) ^ m ∧
    totalVariation μ ν = 1 - (1 - π) ^ m ∧
    binaryRisk μ ν (densityDecision μ ν) = (1 / 2 : ℝ) * (1 - π) ^ m ∧
    (∀ A : Set Y, MeasurableSet A → (1 / 2 : ℝ) * (1 - π) ^ m ≤ binaryRisk μ ν A) := by
  have hm := no_reveal_mass μ₀ noReveal π hzero hnext m
  have ho := revealing_record_optimum μ ν hrecord
  have ho := And.intro ho.1 (And.intro ho.2.1 ho.2.2.1)
  rw [hm] at ho
  exact ⟨hm, ho.1, by linarith [ho.2.1], fun A hA ↦ by linarith [ho.2.2 A hA]⟩

/-- 25.2.24 (CO1.2). P: the same conditional revealing statistics of .23.
H: 0<epsilon<1/2; interior pi for the logarithmic formula. C: the least
sufficient natural count is the ceiling of log(2 epsilon)/log(1-pi), with
every smaller count insufficient. At pi=0 no finite count reaches epsilon;
at pi=1 exactly the positive counts do. These are informational counts,
not universal demonstration counts or a freely implemented response route. -/
@[clause "25.2" 24]
theorem result_25_2_24_L622 (π ε : ℝ) (hε : 0 < ε ∧ ε < 1 / 2) :
    (0 < π → π < 1 →
      let count := ⌈Real.log (2 * ε) / Real.log (1 - π)⌉₊
      (∀ m : ℕ, (1 / 2 : ℝ) * (1 - π) ^ m ≤ ε ↔ count ≤ m) ∧
      (1 / 2 : ℝ) * (1 - π) ^ count ≤ ε ∧
      (∀ m : ℕ, m < count → ε < (1 / 2 : ℝ) * (1 - π) ^ m)) ∧
    (∀ m : ℕ, ε < (1 / 2 : ℝ) * (1 - (0 : ℝ)) ^ m) ∧
    (∀ m : ℕ, (1 / 2 : ℝ) * (1 - (1 : ℝ)) ^ m ≤ ε ↔ 1 ≤ m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp0 hp1
    let count := ⌈Real.log (2 * ε) / Real.log (1 - π)⌉₊
    have hi (m : ℕ) : (1 / 2 : ℝ) * (1 - π) ^ m ≤ ε ↔ count ≤ m :=
      (evidence_error_iff hp0 hp1 hε.1 m).trans Nat.ceil_le.symm
    exact ⟨hi, (hi count).mpr le_rfl,
      fun m hm ↦ lt_of_not_ge (fun he ↦ (not_le_of_gt hm) ((hi m).mp he))⟩
  · intro m
    simpa using hε.2
  · intro m
    cases m with
    | zero => norm_num; linarith [hε.2]
    | succ m => simp [hε.1.le]

end
end MindFormal.A617PaperConsumers
