import MindFormal.Chapters.Ch12.Judgment
set_option linter.style.header false

namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- J9: on the common positive branch the target contrast has exactly the
support contrast's sign. Positivity is a declared branch hold. -/
theorem conjunction_positive {z w P g : ℝ} (hP : 0 < P)
    (hz : g ≤ z / P) (hw : g ≤ w / P) :
    max (z / P - g) 0 - max (w / P - g) 0 = (z - w) / P ∧
      (0 < max (z / P - g) 0 - max (w / P - g) 0 ↔ w < z) := by
  rw [max_eq_left (sub_nonneg.mpr hz), max_eq_left (sub_nonneg.mpr hw)]
  have he : z / P - g - (w / P - g) = (z - w) / P := by ring
  exact ⟨he, by rw [he, div_pos_iff_of_pos_right hP, sub_pos]⟩

/-- J9: a silent constituent leaves the complete own support/pool threshold. -/
theorem conjunction_silent {z w P g : ℝ} (hP : 0 < P) (hw : w / P ≤ g) :
    0 < max (z / P - g) 0 - max (w / P - g) 0 ↔ g * P < z := by
  rw [max_eq_right (sub_nonpos.mpr hw), sub_zero, lt_max_iff]
  simp only [lt_self_iff_false, or_false, sub_pos, lt_div_iff₀ hP]

/-- J10: every separately elicited component retains its own denominator.
Only the stated positive branches are unclipped. -/
theorem packing_positive {A : Type*} [Fintype A] (z P : A → ℝ) (zd Pd g : ℝ)
    (hz : ∀ a, g ≤ z a / P a) (hd : g ≤ zd / Pd) :
    (∑ a, max (z a / P a - g) 0) - max (zd / Pd - g) 0 =
      (∑ a, z a / P a) - zd / Pd - ((Fintype.card A : ℝ) - 1) * g := by
  simp only [max_eq_left (sub_nonneg.mpr hd),
    max_eq_left (sub_nonneg.mpr (hz _)), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- J10's splitting price is negative when one active port is split into
several active ports at the same total support and complete pool. -/
theorem splitting_price {A : Type*} [Fintype A] (z : A → ℝ) (zd P g : ℝ)
    (hz : ∀ a, g ≤ z a / P) (hd : g ≤ zd / P) (hs : ∑ a, z a = zd) :
    (∑ a, max (z a / P - g) 0) - max (zd / P - g) 0 =
      -((Fintype.card A : ℝ) - 1) * g := by
  rw [packing_positive z (fun _ ↦ P) zd P g hz hd, ← Finset.sum_div, hs]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- J14 for separate questions on any common coupling. Each arm has its own
complete pool, own experiment, and computed comparison; failures add without
independence. The coefficient signs include conjunction and packing contrasts. -/
theorem battery_own_floor {A : Type*} [Fintype A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : A → StateExperiment Ω N n T Λ J)
    (hμ : ∀ a, (E a).ground.μ = μ) (H : A → ℝ≥0)
    (B : ∀ a, OwnBox (E a) (H a)) (C : ∀ a, LoadComparison (B a))
    (hH : ∀ a, H a ≤ (E a).horizon) (χ : ℝ) (hχ : 0 < χ)
    (label : A → Fin N) (time γ : A → ℝ)
    (htime : ∀ a, time a ∈ Icc (0 : ℝ) (H a)) :
    let ref := ∑ a, γ a * ((C a).reference (label a) (time a) / χ)
    let bill := ∑ a, |γ a| * ((C a).activityError (label a) (time a) / χ)
    let actual := fun ω ↦ ∑ a, γ a * ((E a).supportHistory ω).x (time a) (label a) / χ
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ a, (B a).errorProbability) ≤ μ.real good ∧
      ∀ ω ∈ good, |actual ω - ref| ≤ bill ∧
        (bill < |ref| → (0 < actual ω ↔ 0 < ref) ∧ (actual ω < 0 ↔ ref < 0)) := by
  classical
  dsimp only
  have he := fun a ↦ read_enclosure_own_floor_corner (B a) (C a) (hH a) χ hχ
  choose good hgm hsub hmass herr using he
  have hbad : ∀ a, μ.real (good a)ᶜ ≤ (B a).errorProbability := by
    intro a
    have hc := probReal_add_probReal_compl (μ := μ) (hgm a)
    have hm := hmass a
    rw [hμ a] at hm
    linarith
  have hmeas : MeasurableSet (⋂ a, good a) := MeasurableSet.iInter hgm
  refine ⟨⋂ a, good a, hmeas, ?_, ?_⟩
  · have hu : μ.real (⋃ a, (good a)ᶜ) ≤ ∑ a, (B a).errorProbability :=
      (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun a _ ↦ hbad a)
    have hc := probReal_add_probReal_compl (μ := μ) hmeas
    rw [compl_iInter] at hc
    by_cases h : (∑ a, (B a).errorProbability) ≤ 1
    · rw [min_eq_right h]
      linarith
    · rw [min_eq_left (le_of_not_ge h), sub_self]
      exact measureReal_nonneg
  · intro ω hω
    have hb := finite_contrast_error γ
      (fun a ↦ ((E a).supportHistory ω).x (time a) (label a) / χ)
      (fun a ↦ (C a).reference (label a) (time a) / χ)
      (fun a ↦ (C a).activityError (label a) (time a) / χ)
      (fun a ↦ herr a ω (mem_iInter.mp hω a) (time a) (htime a) (label a))
    simpa only [mul_div_assoc] using And.intro hb (fun hm ↦ margin_sign hb hm)

/-- J12–J14: the computed comparison bounds both sides of every awareness
threshold set, simultaneously in time on the same native-run event. -/
theorem threshold_own_floor {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : LoadComparison B) (hH : H ≤ E.horizon) (bar : ℝ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        {i | bar + C.activityError i t ≤ C.reference i t} ⊆ E.aware ω t bar ∧
        E.aware ω t bar ⊆ {i | bar - C.activityError i t ≤ C.reference i t} := by
  obtain ⟨good, hgm, -, hmass, he⟩ := C.event hH
  exact ⟨good, hgm, hmass, fun ω hω t ht ↦ threshold_sandwich _ _ _ bar (he ω hω t ht)⟩

/-- J14's preparation probability enclosure, derived for a finite contrast
of the actual own run from a preparation-indexed computed comparison on the
common coefficient box. In full generality these are outer-measure bounds;
for measurable declared preparation/read events they are probabilities. -/
theorem preparation_probability_own_floor {A : Type*} [Fintype A]
    {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : Ω → LoadComparison B) (hH : H ≤ E.horizon)
    (χ : ℝ) (hχ : 0 < χ) (label : A → Fin N) (time γ : A → ℝ)
    (htime : ∀ a, time a ∈ Icc (0 : ℝ) H) :
    let ref := fun ω ↦ ∑ a, γ a * ((C ω).reference (label a) (time a) / χ)
    let bill := fun ω ↦ ∑ a, |γ a| * ((C ω).activityError (label a) (time a) / χ)
    let actual := fun ω ↦ ∑ a, γ a * ((E.supportHistory ω).x (time a) (label a) / χ)
    max 0 (E.ground.μ.real {ω | bill ω < ref ω} - B.errorProbability) ≤
        E.ground.μ.real {ω | 0 < actual ω} ∧
      E.ground.μ.real {ω | 0 < actual ω} ≤
        min 1 (E.ground.μ.real {ω | -bill ω ≤ ref ω} + B.errorProbability) := by
  have := E.ground.probability
  dsimp only
  obtain ⟨good, hgm, -, hmass, he⟩ := comparison_family_event B C hH
  apply margin_probability E.ground.μ _ _ _ good hgm B.errorProbability hmass
  intro ω hω
  apply finite_contrast_error
  intro a
  rw [← sub_div, abs_div, abs_of_pos hχ]
  exact div_le_div_of_nonneg_right (he ω hω (time a) (htime a) (label a)) hχ.le

end
end MindFormal.Judgment
