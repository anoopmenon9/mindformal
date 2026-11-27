import MindFormal.Chapters.Ch11.A733ReadRepairs.CueTrack
import MindFormal.Chapters.Ch11.A728ReadRepairs.Experience
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 25.6.3: opposing experience defeats, through a negative life link, the
agreeing answer the told problem alone recruits. -/

namespace MindFormal.A733ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces A695LogicPaper A728ReadRepairs
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A reply whose reference target stays at least two fifths clears the bar. -/
theorem reach_bar {c : ℝ} (hc : 2 / 5 ≤ c) :
    1 / 5 + 2 * (raceSmall : ℝ) ≤ (c - 3 / 20000) * (1 - Real.exp (-1)) - 2 / 1000000 := by
  have := exp_neg_one_bounds.2
  have h1 : (0 : ℝ) < 1 - Real.exp (-1) := by linarith
  have h2 : (2 / 5 - 3 / 20000 : ℝ) * (1 - Real.exp (-1)) ≤ (c - 3 / 20000) * (1 - Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) h1.le
  norm_num [raceSmall] at h2 ⊢
  nlinarith

/-- The opposition interview's repertoire: reply 0 is the agreeing answer
with its premise-based reason (recruited by the told problem); reply 1 the
experiential opposing answer; the heard item is not a reply. -/
def cueKind : Fin 3 → Option ReportKind := ![some .premise, some .opposing, none]

theorem unopposed_reference (s : ℝ) :
    cueRef 0 0 s 0 = 1 ∧ cueRefTarget 0 0 s 0 = 2 / 5 ∧ cueRefTarget 0 0 s 1 = 0 := by
  have hr : cueRef 0 0 s = ![1, 0, 0] := by
    funext j; fin_cases j <;> simp [cueRef]
  refine ⟨by rw [hr]; rfl, ?_, ?_⟩ <;> unfold cueRefTarget <;> rw [hr]
  · rw [(target_three _ _).1]; norm_num
  · rw [(target_three _ _).2]; norm_num

theorem opposed_reference {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cueRef (-8) 0 s 0 = 0 ∧ cueRefTarget (-8) 0 s 0 = 0 ∧ cueRefTarget (-8) 0 s 1 = 0 := by
  have hy := pageY_bounds hs
  have hr : cueRef (-8) 0 s = ![0, 0, 0] := by
    funext j
    fin_cases j
    · simp only [cueRef]
      exact max_eq_right (by linarith [hy.1])
    · simp [cueRef]
    · simp [cueRef]
  refine ⟨by rw [hr]; rfl, ?_, ?_⟩ <;> unfold cueRefTarget <;> rw [hr]
  · rw [(target_three _ _).1]; norm_num
  · rw [(target_three _ _).2]; norm_num

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise)

/-- The probability set that the completed first answer has a kind passing `p`. -/
def cueRead (w₀ w₁ : ℝ) (p : ReportKind → Bool) : Set Ω :=
  {ω | ∃ k r, ω ∈ cueAnswer hB hnull hn w₀ w₁ k ∧ cueKind k = some r ∧ p r = true}

theorem cue_answer_unique {w₀ w₁ : ℝ} {ω : Ω} {k k' : Fin 3}
    (h : ω ∈ cueAnswer hB hnull hn w₀ w₁ k) (h' : ω ∈ cueAnswer hB hnull hn w₀ w₁ k') :
    k = k' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  rw [ht] at ht'
  exact (Prod.mk.inj (Option.some_inj.mp ht')).2

/-- Unopposed: the told problem alone recruits the agreeing answer. -/
theorem unopposed_good : ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
    ∀ ω ∈ good, ω ∈ cueAnswer hB hnull hn 0 0 0 := by
  obtain ⟨good, hm, hp, hg⟩ := cue_event hB hnull hn (w₀ := 0) (w₁ := 0) (by norm_num) (by norm_num)
  refine ⟨good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  have hlow := cue_lower G 0 (by decide) (c := 2 / 5)
    (fun s _ ↦ (unopposed_reference s).2.1.ge)
  apply cue_winner G 0 (by decide) (le_trans (reach_bar le_rfl) hlow)
  intro t ht i hi hi2
  have hi1 : i = 1 := by fin_cases i <;> simp_all
  subst hi1
  have hup := cue_upper G 1 (by decide) (C := 0)
    (fun s _ ↦ (unopposed_reference s).2.2.le) t ht
  norm_num [raceSmall] at hup ⊢
  linarith

/-- Opposed by a negative life link: no answer in the window. -/
theorem opposed_good : ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
    ∀ ω ∈ good, ∀ k, ω ∉ cueAnswer hB hnull hn (-8) 0 k := by
  obtain ⟨good, hm, hp, hg⟩ := cue_event hB hnull hn (w₀ := -8) (w₁ := 0)
    (by norm_num [abs_of_neg]) (by norm_num)
  refine ⟨good, hm, hp, fun ω hω k ↦ ?_⟩
  obtain ⟨G⟩ := hg ω hω
  apply cue_silent G
  intro t ht i hi
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, cueRefTarget (-8) 0 s i ≤ 0 := by
    intro s hs
    fin_cases i
    · exact (opposed_reference hs).2.1.le
    · exact (opposed_reference hs).2.2.le
    · exact absurd rfl hi
  have hup := cue_upper G i hi (C := 0) hb t ht
  norm_num [raceSmall] at hup ⊢
  linarith

/-- The two interviews' reads: unopposed, the agreeing (premise-based)
answer with probability at least `1 - price`; opposed, every read at most
`price`. -/
theorem opposition_reads :
    1 - pagePrice noise ≤ μ.real (cueRead hB hnull hn 0 0 ReportKind.agrees) ∧
      (∀ p : ReportKind → Bool, μ.real (cueRead hB hnull hn (-8) 0 p) ≤ pagePrice noise) := by
  obtain ⟨good, hm, hp, hw⟩ := unopposed_good hB hnull hn
  obtain ⟨good', hm', hp', hs⟩ := opposed_good hB hnull hn
  exact ⟨mass_lower hp fun ω hω ↦ ⟨0, .premise, hw ω hω, rfl, rfl⟩,
    fun p ↦ mass_upper hm' hp' fun ω hω ⟨k, _, hk, _⟩ ↦ hs ω hω k hk⟩

/-- The routes: both interviews hear the asked conclusion as unit input to
the agreeing reply; the opposed preparation differs only by the negative
life link from the heard item to that reply. -/
theorem opposition_routes :
    cueU 0 = 1 ∧ cueU 1 = 0 ∧ cueU 2 = 0 ∧
      mindRelation (pageStart (-8) 0).val 0 2 = -8 ∧ mindRelation (pageStart 0 0).val 0 2 = 0 ∧
      SameExceptLink 0 (pageStart (-8) 0).val (pageStart 0 0).val ∧
      cueKind 0 = some .premise ∧ ReportKind.agrees .premise = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, sameExcept_agreeing _ _, rfl, rfl⟩

/-- 25.6.3; L733. P: the admitted TR1.19 interview mind (two replies V can
say and the told item, sensed; both II writers, surprise gain, III, D4,
native focus and V clocks, eighteen positive original noises) on any
completed original Brownian ground; the asked conclusion heard as unit
input to the agreeing reply throughout the reply window (the told
problem's premise route, not strong enough to beat opposition); the heard
item at activity and trace one half. Two preparations differ only in the
item's life link to the agreeing reply: none, or -8 (opposing experience;
by the Lab table the strengths and signs of life links are assumed
preparations, entering here, not acquired in the window). C: with no link
the agreeing reply's reference input is 1 and its target 2/5, above the bar
1/5, and natively the agreeing answer is given with probability at least
`1 - price(noise)`; with the negative link its reference input rectifies to
zero and its target is zero throughout, and natively every read
(agreement, justification, any answer) has probability at most
`price(noise)`. The negative sign defeats an answer the mind gives without
it. Supplied steps: none. -/
@[clause "25.6" 3]
theorem result_25_6_3_L733 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @opposition_routes) ∧
    (type_of% @unopposed_reference) ∧
    (type_of% @opposed_reference) ∧
    (type_of% @opposition_reads) ∧
    (type_of% @pagePrice_small) :=
  ⟨@raceMind_admitted, @opposition_routes, @unopposed_reference, @opposed_reference,
    @opposition_reads, @pagePrice_small⟩

end
end MindFormal.A733ReadRepairs
