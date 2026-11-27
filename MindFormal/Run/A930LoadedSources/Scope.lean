import MindFormal.Run.A930LoadedSources.Experiment
import MindFormal.Run.A920UnfilteredScope.Consequences
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The printed Scope of 06.13 with the value drivers independent of the start,
the world's randomness, the activity drivers and the other sources some member
loads, taken together. Sources no member loads are dropped first: the experiment
on the loaded sources has the same records, and there the Scope is the one of
the unfiltered support theorem. -/

namespace MindFormal.A930LoadedSources
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A897NativeProbability
open A907OutputSupport (activityDrivers)
open A920UnfilteredScope (PrintedScope WordSupport)
open scoped NNReal BigOperators Matrix
attribute [local instance] Classical.propDecidable

universe uZ

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- **The printed Scope of 06.13** for member `a` of the world `E`: the value drivers, as one
vector, independent of the start, the world's randomness, the activity drivers and the other
sources some member loads, taken together. -/
structure LoadedScope (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) where
  floor : A674GeneralNoise.FloorOnly E
  Z : Type uZ
  [measZ : MeasurableSpace Z]
  ζ : Ω → Z
  ζ_measurable : Measurable ζ
  Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N
  Φ_measurable : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
    Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2
  emit : ∀ t h ω, E.receipts.emit t h ω = Φ t h (ζ ω)
  bounded : ∀ᵐ ω ∂μ, ∀ h : ActionHistories A N, ∀ T : ℝ≥0, ∃ U : ℝ, ∀ t ≤ T,
    ‖Φ t (fun b ↦ actionPast t (h b).val) (ζ ω)‖ ≤ U
  reveal : Filtration ℝ≥0 mΩ
  reveal_le : ∀ t, reveal t ≤ ℱ t
  reveal_world : ∀ t, reveal t ≤ MeasurableSpace.comap ζ inferInstance
  progressive : ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Iic t)).prod
    ((inferInstance : MeasurableSpace (ActionHistories A N)).prod (reveal t))]
    (fun p : Iic t × (ActionHistories A N × Ω) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) (ζ p.2.2))
  σx : Fin (N a) → J → ℝ
  activity_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inl i)) j = σx i j
  Jv : Finset J
  σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ
  value_loading : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j
  value_drivers : ∀ i j, j ∉ Jv → σv i j = 0
  posDef : (σv * σv.transpose).PosDef
  independent : Indep (MeasurableSpace.comap (fun ω (p : Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance)
    (MeasurableSpace.comap (A759CompleteRestart.entering E.observed) inferInstance ⊔
      MeasurableSpace.comap ζ inferInstance ⊔
      MeasurableSpace.comap (fun ω (p : activityDrivers σx × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ⊔
      MeasurableSpace.comap (fun ω (p : {j // j ∉ Jv ∧ j ∈ loaded E.observed} × ℝ≥0) ↦
        B p.1 p.2 ω) inferInstance) μ
  c : ℝ
  ℓ : Fin (n a) → V a → ℝ
  c_nonneg : 0 ≤ c
  ℓ_ne : ℓ ≠ 0
  output : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ
  start : ∀ᵐ ω ∂μ, ∀ i, (E.observed.member a).reads.outputs i = true →
    c * mindActivity (E.observed.path a 0 ω) i +
      ∑ b, ∑ τ, ℓ b τ * mindValue (E.observed.path a 0 ω) i b τ <
        (E.observed.member a).reads.actionBar

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}

/-- The experiment on the loaded sources. -/
abbrev loadedExperiment (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :=
  restrictExperiment E (loaded E.observed) (fun _ _ _ _ h ↦ loaded_mem E.observed h)

/-- The printed Scope on the loaded sources. -/
def LoadedScope.toPrinted (S : LoadedScope.{uZ} E a) : PrintedScope.{uZ} (loadedExperiment E) a where
  floor := floorOnly_restrict E _ _ S.floor
  Z := S.Z
  measZ := S.measZ
  ζ := S.ζ
  ζ_measurable := S.ζ_measurable
  Φ := S.Φ
  Φ_measurable := S.Φ_measurable
  emit := S.emit
  bounded := S.bounded
  reveal := S.reveal
  reveal_le := S.reveal_le
  reveal_world := S.reveal_world
  progressive := S.progressive
  σx i j := S.σx i j
  activity_loading z i j := S.activity_loading z i j
  Jv := Finset.univ.filter fun j : loaded E.observed ↦ (j : J) ∈ S.Jv
  σv z j := S.σv z j
  value_loading z i j := S.value_loading z i j
  value_drivers i j hj := S.value_drivers i j (by simpa using hj)
  posDef := by
    have he : (Matrix.of fun z (j : loaded E.observed) ↦ S.σv z j) *
        (Matrix.of fun z (j : loaded E.observed) ↦ S.σv z j).transpose = S.σv * S.σv.transpose := by
      ext z z'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j ∈ loaded E.observed)
        (fun j ↦ S.σv z j * S.σv z' j)]
      have hz : ∑ j : {j // j ∉ loaded E.observed}, S.σv z j.val * S.σv z' j.val = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : S.σv z j.val = 0 := by
          rw [← S.value_loading 0 z j.val]
          by_contra h
          exact j.2 (loaded_mem E.observed h)
        rw [h0, zero_mul]
      rw [hz, add_zero]
    exact he ▸ S.posDef
  independent := by
    let _ := S.measZ
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left S.independent ?_) ?_
    · let sel : (S.Jv × ℝ≥0 → ℝ) →
          ((Finset.univ.filter fun j : loaded E.observed ↦ (j : J) ∈ S.Jv) × ℝ≥0 → ℝ) :=
        fun g p ↦ g (⟨p.1.val.val, (Finset.mem_filter.mp p.1.2).2⟩, p.2)
      have hsel : Measurable sel := Measurable.of_eval fun p ↦ measurable_pi_apply _
      change MeasurableSpace.comap (sel ∘ fun ω (p : S.Jv × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hsel.comap_le
    · refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
      · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
      · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
      · let sel : (activityDrivers S.σx × ℝ≥0 → ℝ) →
            (activityDrivers (fun i (j : loaded E.observed) ↦ S.σx i j) × ℝ≥0 → ℝ) :=
          fun g p ↦ g (⟨p.1.val.val, p.1.2⟩, p.2)
        have hsel : Measurable sel := Measurable.of_eval fun p ↦ measurable_pi_apply _
        change MeasurableSpace.comap (sel ∘ fun ω (p : activityDrivers S.σx × ℝ≥0) ↦ B p.1 p.2 ω)
          inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono hsel.comap_le).trans (le_sup_right.trans le_sup_left)
      · let sel : ({j // j ∉ S.Jv ∧ j ∈ loaded E.observed} × ℝ≥0 → ℝ) →
            ({j : loaded E.observed //
              j ∉ Finset.univ.filter fun j : loaded E.observed ↦ (j : J) ∈ S.Jv} × ℝ≥0 → ℝ) :=
          fun g p ↦ g (⟨p.1.val.val, by simpa using p.1.2, p.1.val.2⟩, p.2)
        have hsel : Measurable sel := Measurable.of_eval fun p ↦ measurable_pi_apply _
        change MeasurableSpace.comap (sel ∘ fun ω (p : {j // j ∉ S.Jv ∧ j ∈ loaded E.observed} ×
          ℝ≥0) ↦ B p.1 p.2 ω) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact (MeasurableSpace.comap_mono hsel.comap_le).trans le_sup_right
  c := S.c
  ℓ := S.ℓ
  c_nonneg := S.c_nonneg
  ℓ_ne := S.ℓ_ne
  output := S.output
  start := S.start

/-- **Native output support at the printed Scope (06.13.1).** -/
theorem LoadedScope.wordSupport (S : LoadedScope.{uZ} E a) : WordSupport E a :=
  fun H m word hword L U s hLs hsU hsH hsep hrel ↦
    S.toPrinted.wordSupport H m word hword L U s hLs hsU hsH hsep hrel

end
end MindFormal.A930LoadedSources
