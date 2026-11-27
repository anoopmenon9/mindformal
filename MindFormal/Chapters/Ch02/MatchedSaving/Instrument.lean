import MindFormal.Chapters.Ch02.MatchedSaving.NativeMargins
import MindFormal.Chapters.Ch02.MatchedSaving.Population
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal symmDiff

/-- The retained disagreement and omissions are disjoint portions of one
bad-event budget. This helper's coverage premise is discharged by the
native construction below, rather than supplied to a full-clause tag. -/
theorem binary_measure_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {yes reference retained bad : Set Ω}
    (hy : MeasurableSet yes) (hr : MeasurableSet reference) (ht : MeasurableSet retained)
    (sub : yes ⊆ retained)
    (coverage : ((yes ∆ reference) ∩ retained) ∪ retainedᶜ ⊆ bad)
    {zeta : ℝ} (bill : μ.real bad ≤ zeta) :
    1 - zeta ≤ μ.real retained ∧
      |μ.real yes - μ.real reference * μ.real retained| ≤ zeta := by
  classical
  let d := (yes ∆ reference) ∩ retained
  have disj : Disjoint d retainedᶜ := Set.disjoint_left.mpr fun ω hω hn ↦ hn hω.2
  have combined : μ.real d + μ.real retainedᶜ ≤ zeta := by
    rw [← measureReal_union disj ht.compl]
    exact (measureReal_mono coverage).trans bill
  have hp0 : μ.real reference ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, by
      calc
        _ ≤ μ.real univ := measureReal_mono (subset_univ reference)
        _ = 1 := by simp⟩
  have hret : μ.real retained + μ.real retainedᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) ht
  have hs : yes ∆ (reference ∩ retained) = d := by
    ext ω
    simp only [mem_symmDiff, mem_inter_iff, d]
    have h := @sub ω
    aesop
  have hdisc : |μ.real yes - μ.real (reference ∩ retained)| ≤ μ.real d := by
    rw [← hs]
    exact abs_measureReal_sub_le_measureReal_symmDiff hy.nullMeasurableSet
      (hr.inter ht).nullMeasurableSet
  have href : 0 ≤ μ.real reference - μ.real (reference ∩ retained) ∧
      μ.real reference - μ.real (reference ∩ retained) ≤ μ.real retainedᶜ := by
    have he := measureReal_inter_add_sdiff (μ := μ) (s := reference) ht
    have hsub : reference \ retained ⊆ retainedᶜ := fun _ h ↦ h.2
    have hle := measureReal_mono (μ := μ) hsub
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := reference \ retained)]
  constructor
  · linarith [measureReal_nonneg (μ := μ) (s := d)]
  · exact (reply_numerator hp0 hret href hdisc).trans combined

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}

namespace ReadCertificate
variable {C : PreparationComparison B} (R : ReadCertificate C)

def yes : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  E.supportRecord H false 0 ω = (t, Sum.inl R.go)}
def no : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  E.supportRecord H false 0 ω = (t, Sum.inl R.stay)}
def retained : Set Ω := R.yes ∪ R.no
def referenceYes : Set Ω := {ω | R.ratio ω < R.cutoff ω}
def strip : Set Ω := {ω | |R.ratio ω - R.cutoff ω| ≤ R.radius ω}

theorem yes_measurable : MeasurableSet R.yes :=
  OutputComparison.window_measurable (E := E) (H := H) 0 R.go 0 H
theorem no_measurable : MeasurableSet R.no :=
  OutputComparison.window_measurable (E := E) (H := H) 0 R.stay 0 H
theorem retained_measurable : MeasurableSet R.retained := R.yes_measurable.union R.no_measurable

/-- M9--M10's native all-trial and combined binary numerator bounds in
the proved OwnBox subcase. Every good-event, enclosure, first response and
disagreement inclusion is derived. No independence of preparation and
finite-run success is needed. The general stopped-bracket adapter remains
outside this untagged specialization. -/
theorem population (hH : H ≤ E.horizon)
    (targets : ∀ ω ∈ B.stream, 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : ∀ ω ∈ B.stream,
      R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H)
    (referenceMeas : MeasurableSet R.referenceYes) :
    let zeta := B.errorProbability + E.ground.μ.real R.strip
    |E.ground.μ.real R.yes - E.ground.μ.real R.referenceYes| ≤ zeta ∧
    1 - zeta ≤ E.ground.μ.real R.retained ∧
    |E.ground.μ.real R.yes -
      E.ground.μ.real R.referenceYes * E.ground.μ.real R.retained| ≤ zeta := by
  have := E.ground.probability
  obtain ⟨good, hm, hs, hp, hg⟩ := R.native_event hH targets deadline
  have hb : E.ground.μ.real goodᶜ ≤ B.errorProbability := by
    have he : E.ground.μ.real good + E.ground.μ.real goodᶜ = 1 := by
      simpa using measureReal_add_measureReal_compl (μ := E.ground.μ) hm
    linarith
  have complete : good ⊆ R.retained := by
    intro ω hω
    obtain ⟨t, ht, he⟩ := (hg ω hω).1
    rcases he with he | he
    · exact Or.inl ⟨t,ht,he⟩
    · exact Or.inr ⟨t,ht,he⟩
  have disjoint : Disjoint R.yes R.no := by
    apply Set.disjoint_left.mpr
    rintro ω ⟨t, _, ht⟩ ⟨s, _, hs⟩
    have he := congrArg Prod.snd (ht.symm.trans hs)
    exact R.distinct (Sum.inl.inj he)
  have radius_nonneg (ω : Ω) (hω : ω ∈ good) : 0 ≤ R.radius ω := by
    have response (i : Fin N) (hi : i = R.go ∨ i = R.stay) :
        0 < R.error ω i ∧ 0 < R.head ω i := by
      have he := (activity_budget_positive C.Ex_nonneg C.Ev_nonneg
        (R.slope_pos ω (hs hω) i hi) (R.lip_nonneg ω (hs hω) i hi)
        (R.budget ω (hs hω) i hi)).1
      exact ⟨he, he.trans (R.error_lt ω (hs hω) i hi)⟩
    have eg := response R.go (Or.inl rfl)
    have en := response R.stay (Or.inr rfl)
    have ta := targets ω (hs hω)
    unfold radius cutoff
    exact div_nonneg (add_nonneg eg.1.le (mul_nonneg (div_pos ta.1 ta.2).le en.1.le)) en.2.le
  have disagreement : R.yes ∆ R.referenceYes ⊆ goodᶜ ∪ R.strip := by
    intro ω hω
    by_cases hgood : ω ∈ good
    · right
      by_contra hn
      have habs : R.radius ω < |R.ratio ω - R.cutoff ω| := lt_of_not_ge hn
      rcases lt_abs.mp habs with hright | hleft
      · have hinner : R.cutoff ω + R.radius ω < R.ratio ω := by linarith
        have hno : ω ∈ R.no := (hg ω hgood).2.2 hinner
        have hny : ω ∉ R.yes := fun hy ↦ Set.disjoint_left.mp disjoint hy hno
        have hnr : ω ∉ R.referenceYes := by
          change ¬ R.ratio ω < R.cutoff ω
          linarith [radius_nonneg ω hgood]
        simp only [mem_symmDiff, hny, hnr, false_and, or_self] at hω
      · have hinner : R.ratio ω < R.cutoff ω - R.radius ω := by linarith
        have hy : ω ∈ R.yes := (hg ω hgood).2.1 hinner
        have hr : ω ∈ R.referenceYes := by
          change R.ratio ω < R.cutoff ω
          linarith [radius_nonneg ω hgood]
        simp only [mem_symmDiff, hy, hr, not_true_eq_false, and_false, or_self] at hω
    · exact Or.inl hgood
  have omissions : R.retainedᶜ ⊆ goodᶜ ∪ R.strip :=
    fun ω hω ↦ Or.inl (fun hg ↦ hω (complete hg))
  have bill : E.ground.μ.real (goodᶜ ∪ R.strip) ≤
      B.errorProbability + E.ground.μ.real R.strip :=
    (measureReal_union_le _ _).trans (add_le_add hb le_rfl)
  have binary := binary_measure_budget E.ground.μ R.yes_measurable referenceMeas
    R.retained_measurable subset_union_left (fun ω hω ↦ hω.elim
      (fun h ↦ disagreement h.1) (fun h ↦ omissions h)) bill
  exact ⟨union_transfer E.ground.μ R.yes_measurable referenceMeas disagreement hb le_rfl,
    binary⟩

/-- The binary-completed denominator correction uses the combined budget
already derived above, rather than treating omissions as independent. -/
theorem population_reply (hH : H ≤ E.horizon)
    (targets : ∀ ω ∈ B.stream, 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : ∀ ω ∈ B.stream,
      R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H)
    (referenceMeas : MeasurableSet R.referenceYes)
    (margin : B.errorProbability + E.ground.μ.real R.strip < 1) :
    let zeta := B.errorProbability + E.ground.μ.real R.strip
    |E.ground.μ.real R.yes / E.ground.μ.real R.retained - E.ground.μ.real R.referenceYes| ≤
      zeta / (1 - zeta) := by
  have hp := R.population hH targets deadline referenceMeas
  exact reply_correction margin hp.2.1 hp.2.2

/-- M6's live floor bound in the constructed OwnBox subcase. The learned
calibration is additional primitive data; no value unit is inferred from III.
The reference rate is zero, while the native rate retains its error bill. -/
theorem native_cost_floor (hH : H ≤ E.horizon)
    (targets : ∀ ω ∈ B.stream, 0 < C.target ω R.go ∧ 0 < C.target ω R.stay)
    (deadline : ∀ ω ∈ B.stream,
      R.head ω R.stay + R.error ω R.stay < C.reference ω R.stay H)
    (benefit cost : Ω → ℝ)
    (calibration : ∀ ω, R.head ω R.go = R.head ω R.stay + cost ω - benefit ω)
    (costFloor : ∀ ω, benefit ω ≤ cost ω)
    (headN : ∀ ω, 0 < R.head ω R.stay)
    (cutoff_lt : ∀ ω, R.cutoff ω < 1)
    (margin : B.errorProbability + E.ground.μ.real R.strip < 1) :
    let zeta := B.errorProbability + E.ground.μ.real R.strip
    E.ground.μ.real R.referenceYes = 0 ∧ E.ground.μ.real R.yes ≤ zeta ∧
      E.ground.μ.real R.yes / E.ground.μ.real R.retained ≤ zeta / (1 - zeta) := by
  have hz : R.referenceYes = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hnot := monetary_floor (headN ω) (costFloor ω) (cutoff_lt ω)
    apply hnot
    change R.head ω R.go / R.head ω R.stay < R.cutoff ω at hω
    simpa only [calibration] using hω
  have hp := R.population hH targets deadline (hz ▸ MeasurableSet.empty)
  have hq := R.population_reply hH targets deadline (hz ▸ MeasurableSet.empty) margin
  have he : E.ground.μ.real R.referenceYes = 0 := by rw [hz, measureReal_empty]
  rw [he, sub_zero] at hp hq
  exact ⟨he, (le_abs_self _).trans hp.1, (le_abs_self _).trans hq⟩

end ReadCertificate
end
end MindFormal.MatchedSaving
