import MindFormal.Chapters.Ch11.A728ReadRepairs.Experience
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 25.6.7 on a declared preparation population of the interview mind:
preparation A has a practiced task route (6) from the heard item to the
premise-based answer, preparation B has none, each with weight one half.
A familiar item adds a life link 16 to the agreeing experiential reply. -/

namespace MindFormal.A733ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces A695LogicPaper A728ReadRepairs
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem reach_bar' {c : ℝ} (hc : 41 / 100 ≤ c) :
    1 / 5 + 2 * (raceSmall : ℝ) ≤ (c - 3 / 20000) * (1 - Real.exp (-1)) - 2 / 1000000 := by
  have := exp_neg_one_bounds.2
  have h1 : (0 : ℝ) < 1 - Real.exp (-1) := by linarith
  have h2 : (41 / 100 - 3 / 20000 : ℝ) * (1 - Real.exp (-1)) ≤
      (c - 3 / 20000) * (1 - Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) h1.le
  norm_num [raceSmall] at h2 ⊢
  nlinarith

/-- Unfamiliar item, practiced preparation: only the premise-based answer
is supported. -/
theorem practisedUnfamiliar_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pageRefTarget 0 6 s 0 = 0 ∧ 41 / 100 ≤ pageRefTarget 0 6 s 1 := by
  have hy := pageY_bounds hs
  have hy0 : 0 ≤ pageY s := by linarith
  have hr := pageRef_nonneg_links (w₀ := 0) (w₁ := 6) le_rfl (by norm_num) hy0
  constructor
  · unfold pageRefTarget
    rw [hr, (target_three _ _).1, zero_mul, zero_div, zero_sub]
    norm_num
  · unfold pageRefTarget
    rw [hr, (target_three _ _).2, zero_mul, add_zero]
    apply le_max_of_le_left
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith

/-- Familiar item, practiced preparation: the experiential agreement beats
the premise-based answer through the shared pool. -/
theorem practisedFamiliar_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    12 / 25 ≤ pageRefTarget 16 6 s 0 ∧ pageRefTarget 16 6 s 1 ≤ 3 / 20 := by
  have hy := pageY_bounds hs
  have hy0 : 0 ≤ pageY s := by linarith
  have hr := pageRef_nonneg_links (w₀ := 16) (w₁ := 6) (by norm_num) (by norm_num) hy0
  constructor
  · unfold pageRefTarget
    rw [hr, (target_three _ _).1]
    apply le_max_of_le_left
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  · unfold pageRefTarget
    rw [hr, (target_three _ _).2]
    apply max_le _ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith

/-- Familiar item, unpracticed preparation: the experiential agreement alone. -/
theorem unpractisedFamiliar_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    16 / 25 ≤ pageRefTarget 16 0 s 0 ∧ pageRefTarget 16 0 s 1 = 0 := by
  have hy := pageY_bounds hs
  have hy0 : 0 ≤ pageY s := by linarith
  have hr := pageRef_nonneg_links (w₀ := 16) (w₁ := 0) (by norm_num) le_rfl hy0
  constructor
  · unfold pageRefTarget
    rw [hr, (target_three _ _).1, zero_mul, add_zero]
    apply le_max_of_le_left
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    nlinarith
  · unfold pageRefTarget
    rw [hr, (target_three _ _).2, zero_mul, zero_div, zero_sub]
    norm_num

theorem sameExcept_agreeing_task (w w' w₁ : ℝ) :
    SameExceptLink 0 (pageStart w w₁).val (pageStart w' w₁).val := by
  intro c hc
  rcases c with ⟨i, j⟩ | (i | (ibt | il))
  · have : (i, j) ≠ (0, 2) := fun h ↦ hc (by rw [h])
    change (if (i, j) = (0, 2) then w else if (i, j) = (1, 2) then w₁ else 0) =
      (if (i, j) = (0, 2) then w' else if (i, j) = (1, 2) then w₁ else 0)
    rw [ite_eq_right this, ite_eq_right this]
  · rfl
  · rfl
  · rfl

/-- The population's routes: the practiced preparation's task route 6 into
the premise-based answer, the familiar item's life link 16 into the
agreeing experiential reply; familiar and unfamiliar interviews of one
preparation differ only in that life link. -/
theorem population_routes :
    mindRelation (pageStart 0 6).val 1 2 = 6 ∧ mindRelation (pageStart 16 6).val 1 2 = 6 ∧
      mindRelation (pageStart 16 6).val 0 2 = 16 ∧ mindRelation (pageStart 16 0).val 0 2 = 16 ∧
      mindRelation (pageStart 0 6).val 0 2 = 0 ∧ mindRelation (pageStart 0 0).val 0 2 = 0 ∧
      (∀ w₁, SameExceptLink 0 (pageStart 16 w₁).val (pageStart 0 w₁).val) ∧
      pageKind false 0 = some .experience ∧ pageKind false 1 = some .premise ∧
      ReportKind.agrees .experience = true ∧ ReportKind.agrees .premise = true ∧
      ReportKind.justified .experience = false ∧ ReportKind.justified .premise = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ sameExcept_agreeing_task _ _ _, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- 06.20's support condition (GI3.1) at the practiced preparation's entry:
the familiar link's support of the agreeing reply pays its whole pool bill. -/
theorem population_support_condition :
    pageRef 0 6 0 0 = 0 ∧ pageRef 16 6 0 0 = 8 ∧ pool 1 (pageRef 0 6 0) = 4 ∧
      pageRef 0 6 0 0 * 0 < (pool 1 (pageRef 0 6 0) - pageRef 0 6 0 0) *
        (pageRef 16 6 0 0 - pageRef 0 6 0 0) := by
  have hy : pageY 0 = 1 / 2 := by simp [pageY]
  have h0 : pageRef 0 6 0 = ![0, 3, 0] := by
    funext j; fin_cases j <;> simp [pageRef, hy]
    norm_num
  have h8 : pageRef 16 6 0 0 = 8 := by
    simp only [pageRef, Matrix.cons_val_zero, hy]
    norm_num
  refine ⟨by rw [h0]; rfl, h8, ?_, ?_⟩
  · rw [h0]; simp [pool, Fin.sum_univ_three]; norm_num
  · rw [h0, h8]; simp [pool, Fin.sum_univ_three]; norm_num

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise)

/-- A winning interview: reply `w` answers first on the certified event. -/
theorem interview_good {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (w v : Fin 3)
    (hw : w ≠ 2) (hv : v ≠ 2) (hwv : w ≠ v) {c C : ℝ} (hc : 41 / 100 ≤ c) (hC : C ≤ 3 / 20)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, c ≤ pageRefTarget w₀ w₁ s w)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, pageRefTarget w₀ w₁ s v ≤ C) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
      ∀ ω ∈ good, ω ∈ pageAnswer hB hnull hn w₀ w₁ w := by
  obtain ⟨good, hm, hp, hg⟩ := page_event hB hnull hn h₀ h₁
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  have hl := page_lower G w hw hlow
  apply page_winner G w hw (le_trans (reach_bar' hc) hl)
  intro t ht i hi hi2
  have hiv : i = v := by
    fin_cases i <;> fin_cases w <;> fin_cases v <;> simp_all
  subst hiv
  have hu := page_upper G i hi2 hup t ht
  have hC0 : max 0 (C + 3 / 20000) ≤ 3 / 20 + 3 / 20000 := max_le (by norm_num) (by linarith)
  norm_num [raceSmall] at hu ⊢
  linarith

/-- The population read: the equal-weight average over the two preparations. -/
def populationRead (familiar : Bool) (p : ReportKind → Bool) : ℝ :=
  (μ.real (pageRead hB hnull hn false (if familiar then 16 else 0) 6 p) +
    μ.real (pageRead hB hnull hn false (if familiar then 16 else 0) 0 p)) / 2

/-- Agreement and justification of the four interviews. -/
theorem interview_reads :
    (1 - pagePrice noise ≤ μ.real (pageRead hB hnull hn false 0 6 ReportKind.justified)) ∧
    (μ.real (pageRead hB hnull hn false 0 0 ReportKind.agrees) ≤ pagePrice noise) ∧
    (μ.real (pageRead hB hnull hn false 0 0 ReportKind.justified) ≤ pagePrice noise) ∧
    (1 - pagePrice noise ≤ μ.real (pageRead hB hnull hn false 16 6 ReportKind.agrees)) ∧
    (μ.real (pageRead hB hnull hn false 16 6 ReportKind.justified) ≤ pagePrice noise) ∧
    (1 - pagePrice noise ≤ μ.real (pageRead hB hnull hn false 16 0 ReportKind.agrees)) ∧
    (μ.real (pageRead hB hnull hn false 16 0 ReportKind.justified) ≤ pagePrice noise) := by
  obtain ⟨gA, hmA, hpA, hwA⟩ := interview_good hB hnull hn (w₀ := 0) (w₁ := 6)
    (by norm_num) (by norm_num [abs_of_pos]) 1 0 (by decide) (by decide) (by decide)
    (c := 41 / 100) (C := 0) le_rfl (by norm_num)
    (fun s hs ↦ (practisedUnfamiliar_reference hs).2)
    (fun s hs ↦ (practisedUnfamiliar_reference hs).1.le)
  obtain ⟨gF, hmF, hpF, hwF⟩ := interview_good hB hnull hn (w₀ := 16) (w₁ := 6)
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) 0 1 (by decide) (by decide)
    (by decide) (c := 12 / 25) (C := 3 / 20) (by norm_num) le_rfl
    (fun s hs ↦ (practisedFamiliar_reference hs).1)
    (fun s hs ↦ (practisedFamiliar_reference hs).2)
  obtain ⟨gG, hmG, hpG, hwG⟩ := interview_good hB hnull hn (w₀ := 16) (w₁ := 0)
    (by norm_num [abs_of_pos]) (by norm_num) 0 1 (by decide) (by decide)
    (by decide) (c := 16 / 25) (C := 0) (by norm_num) (by norm_num)
    (fun s hs ↦ (unpractisedFamiliar_reference hs).1)
    (fun s hs ↦ (unpractisedFamiliar_reference hs).2.le)
  have hU := unfamiliar_reads hB hnull hn false
  have hnotJ (good : Set Ω) (w₀ w₁ : ℝ) (hw : ∀ ω ∈ good, ω ∈ pageAnswer hB hnull hn w₀ w₁ 0) :
      ∀ ω ∈ good, ω ∉ pageRead hB hnull hn false w₀ w₁ ReportKind.justified := by
    rintro ω hω ⟨k, r, hk, hr, hj⟩
    have := answer_unique hB hnull hn (hw ω hω) hk
    subst this
    simp only [pageKind, Matrix.cons_val_zero, Option.some_inj] at hr
    subst hr
    simp [ReportKind.justified] at hj
  exact ⟨mass_lower hpA fun ω hω ↦ ⟨1, .premise, hwA ω hω, rfl, rfl⟩, hU _, hU _,
    mass_lower hpF fun ω hω ↦ ⟨0, .experience, hwF ω hω, rfl, rfl⟩,
    mass_upper hmF hpF (hnotJ gF 16 6 hwF),
    mass_lower hpG fun ω hω ↦ ⟨0, .experience, hwG ω hω, rfl, rfl⟩,
    mass_upper hmG hpG (hnotJ gG 16 0 hwG)⟩

/-- Familiarity raises the population's conclusion agreement and lowers its
premise-based justification, each by at least `1/2 - 3/2 price`. -/
theorem familiarity_population :
    1 / 2 - 3 / 2 * pagePrice noise ≤
        populationRead hB hnull hn true ReportKind.agrees -
          populationRead hB hnull hn false ReportKind.agrees ∧
      1 / 2 - 3 / 2 * pagePrice noise ≤
        populationRead hB hnull hn false ReportKind.justified -
          populationRead hB hnull hn true ReportKind.justified := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := interview_reads hB hnull hn
  have hle : μ.real (pageRead hB hnull hn false 0 6 ReportKind.agrees) ≤ 1 := measureReal_le_one
  have hJ0 : 0 ≤ μ.real (pageRead hB hnull hn false 0 0 ReportKind.justified) :=
    measureReal_nonneg
  simp only [populationRead, ite_true, Bool.false_eq_true, ite_false]
  constructor <;> linarith

/-- At the mind's own noise size `10⁻⁸` both changes exceed twice the price. -/
theorem population_beyond_allowance :
    2 * pagePrice (raceSmall : ℝ) < 1 / 2 - 3 / 2 * pagePrice (raceSmall : ℝ) := by
  rw [pagePrice_small.1]
  have h := min_le_right (1 : ℝ) (36 * Real.exp (-5000))
  have he5 := Real.add_one_le_exp (5000 : ℝ)
  have hp := Real.exp_pos (5000 : ℝ)
  have hlt : 36 * Real.exp (-5000) < 1 / 10 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hp]
    linarith
  have h0 : 0 ≤ min 1 (36 * Real.exp (-5000)) :=
    le_min (by norm_num) (by positivity)
  linarith

/-- 25.6.7; L733. P: the admitted TR1.19 interview mind on any completed
original Brownian ground, no input in the reply window, the told item heard
(activity and trace one half); a declared preparation population of two
equally weighted preparations, A with a practiced task route 6 from the
item to the premise-based answer and B without; a familiar item adds the
life link 16 to the agreeing experiential reply, an unfamiliar item none.
Agreement and premise-based justification are separate reads of the same
completed first answer. C: 06.20's support condition holds at A's entry
(the familiar support pays its whole pool bill); natively, unfamiliar A
gives the premise-based answer and unfamiliar B is silent, while familiar A
and B both give the experiential agreement, each with probability at least
`1 - price(noise)`; hence familiarity raises the population's agreement and
lowers its premise-based justification, each by at least
`1/2 - 3/2 price(noise)`, which at noise 10⁻⁸ exceeds twice the price: an
ordering beyond the allowance (the reference shape is 1/2 to 1 for
agreement and 1/2 to 0 for justification). Supplied steps: none. -/
@[clause "25.6" 7]
theorem result_25_6_7_L733 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @familiarity_support) ∧
    (type_of% @population_support_condition) ∧
    (type_of% @population_routes) ∧
    (type_of% @practisedUnfamiliar_reference) ∧
    (type_of% @practisedFamiliar_reference) ∧
    (type_of% @unpractisedFamiliar_reference) ∧
    (type_of% @unfamiliar_reference) ∧
    (type_of% @interview_reads) ∧
    (type_of% @familiarity_population) ∧
    (type_of% @population_beyond_allowance) :=
  ⟨@raceMind_admitted, @familiarity_support, @population_support_condition, @population_routes,
    @practisedUnfamiliar_reference, @practisedFamiliar_reference, @unpractisedFamiliar_reference,
    @unfamiliar_reference, @interview_reads, @familiarity_population,
    @population_beyond_allowance⟩

end
end MindFormal.A733ReadRepairs
