import MindFormal.Chapters.Ch11.A728ReadRepairs.PageReplies
import MindTag
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 25.6.2, .3, .4 and .7 on the constructed interview mind. -/

namespace MindFormal.A728ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces A695LogicPaper
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Two preparations agree everywhere except possibly on the link from the
heard item (content 2) to reply `k`. -/
def SameExceptLink (k : Fin 3) (s s' : MindState (Fin 3) 2 Unit Unit) : Prop :=
  ∀ c, c ≠ .inl (k, 2) → s c = s' c

theorem sameExcept_agreeing (w w' : ℝ) :
    SameExceptLink 0 (pageStart w 0).val (pageStart w' 0).val := by
  intro c hc
  rcases c with ⟨i, j⟩ | (i | (ibt | il))
  · have : (i, j) ≠ (0, 2) := fun h ↦ hc (by rw [h])
    change (if (i, j) = (0, 2) then w else if (i, j) = (1, 2) then (0 : ℝ) else 0) =
      (if (i, j) = (0, 2) then w' else if (i, j) = (1, 2) then (0 : ℝ) else 0)
    rw [ite_eq_right this, ite_eq_right this]
  · rfl
  · rfl
  · rfl

/-- The familiar interview's routes: a positive life link from the heard
item to the agreeing reply, and no route at all into the premise-based
reply (no incoming link, no input). The repertoire reads reply 0 as
agreement with an experiential reason and reply 1 as premise-based. -/
theorem familiar_routes :
    mindRelation (pageStart 8 0).val 0 2 = 8 ∧
      (∀ j, mindRelation (pageStart 8 0).val 1 j = 0) ∧
      pageKind false 0 = some .experience ∧ pageKind false 1 = some .premise ∧
      ReportKind.agrees .experience = true ∧ ReportKind.justified .experience = false ∧
      ReportKind.justified .premise = true := by
  refine ⟨rfl, fun j ↦ ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [pageStart_relation]
  fin_cases j <;> simp

/-- 25.6.2; L728. P: the admitted TR1.19 interview mind (two replies V can
say and the told item, sensed; both II writers, surprise gain, III with two
rates, D4, native focus and V clocks, eighteen positive original noises),
on any completed original Brownian ground; the familiar preparation: the
item just heard (activity and trace one half), a learned life link 8 from
it to the agreeing reply, and no route into the premise-based reply; no
input in the reply window. C: the agreeing reply's reference support is
the life link times the heard item's fading activity, its reference
target at least 49/100 throughout the window while the premise reply's is
zero; natively, on the actual learner, the first answer within the window
agrees with the conclusion with its experiential reason with probability at
least `1 - price(noise)`, and premise-based justification has probability
at most `price(noise)`, where `price = min 1 (36 exp(-10⁻¹²/(2 noise²)))`
(below one half at noise 10⁻⁸). Familiar experience supplies the agreeing
answer without a premise route. Supplied steps: none. -/
@[clause "25.6" 2]
theorem result_25_6_2_L728 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @familiar_routes) ∧
    (type_of% @familiar_reference) ∧
    (type_of% @familiar_reads) ∧
    (type_of% @pagePrice_small) :=
  ⟨@raceMind_admitted, @familiar_routes, @familiar_reference, @familiar_reads,
    @pagePrice_small⟩

/-- The opposing interview's route: the same preparation with the life
link's sign reversed. -/
theorem opposing_routes :
    mindRelation (pageStart (-8) 0).val 0 2 = -8 ∧
      SameExceptLink 0 (pageStart (-8) 0).val (pageStart 8 0).val := ⟨rfl, sameExcept_agreeing _ _⟩

/-- 25.6.3; L728. P: the admitted interview mind and ground of 25.6.2; the
opposing preparation, identical to the familiar one except that the life
link from the heard item to the agreeing reply is -8 (an acquired
opposition), with no premise route. C: through that signed link the
agreeing reply's reference input is zero and its reference target zero
throughout, while with the positive link it is at least 49/100; natively,
under opposition every read (agreement, justification, any answer) has
probability at most `price(noise)`, while under the familiar sign agreement
has probability at least `1 - price(noise)`. Opposing experience defeats
the conclusion through the signed link, at the same heard item and pool.
Supplied steps: none. -/
@[clause "25.6" 3]
theorem result_25_6_3_L728 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @opposing_routes) ∧
    (type_of% @opposing_reference) ∧
    (type_of% @familiar_reference) ∧
    (type_of% @opposing_reads) ∧
    (type_of% @familiar_reads) ∧
    (type_of% @pagePrice_small) :=
  ⟨@raceMind_admitted, @opposing_routes, @opposing_reference, @familiar_reference,
    @opposing_reads, @familiar_reads, @pagePrice_small⟩

/-- The refusal interview's routes: both replies positively supported from
the heard item and no negative link anywhere; reply 1 is the explicit
refusal. -/
theorem refusal_routes :
    (∀ i j, 0 ≤ mindRelation (pageStart 4 16).val i j) ∧
      mindRelation (pageStart 4 16).val 0 2 = 4 ∧ mindRelation (pageStart 4 16).val 1 2 = 16 ∧
      pageKind true 0 = some .experience ∧ pageKind true 1 = some .refusal := by
  refine ⟨fun i j ↦ ?_, rfl, rfl, rfl, rfl⟩
  rw [pageStart_relation]
  split_ifs <;> norm_num

/-- 25.6.4; L728. P: the admitted interview mind and ground of 25.6.2; the
refusal preparation: the heard item supports the agreeing reply by a life
link 4 and the explicit refusal by a life link 16, every link nonnegative,
no premise route. C: at entry the agreeing reply's complete target would be
17/30 on its own share but is 9/110 with the refusal's charge in the shared
pool, below the bar 1/5; through the window its reference target stays at
most 9/110 while the refusal's is at least 13/25; natively the first answer
is the explicit refusal with probability at least `1 - price(noise)`, and
agreement and premise-based justification each have probability at most
`price(noise)`. A supported experiential refusal wins through the shared
pool, with no inhibitory link. Supplied steps: none. -/
@[clause "25.6" 4]
theorem result_25_6_4_L728 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @refusal_routes) ∧
    (type_of% @refusal_pool) ∧
    (type_of% @refusal_reference) ∧
    (type_of% @refusal_reads) ∧
    (type_of% @pagePrice_small) :=
  ⟨@raceMind_admitted, @refusal_routes, @refusal_pool, @refusal_reference,
    @refusal_reads, @pagePrice_small⟩

/-- 06.20's support condition (GI3.1) at entry: the familiar life link's
support of the agreeing reply pays its whole pool bill. -/
theorem familiarity_support_condition :
    pageRef 0 0 0 0 = 0 ∧ pageRef 8 0 0 0 = 4 ∧ pool 1 (pageRef 0 0 0) = 1 ∧
      pageRef 0 0 0 0 * 0 < (pool 1 (pageRef 0 0 0) - pageRef 0 0 0 0) *
        (pageRef 8 0 0 0 - pageRef 0 0 0 0) := by
  have hy : pageY 0 = 1 / 2 := by simp [pageY]
  have h0 : pageRef 0 0 0 = ![0, 0, 0] := by funext j; fin_cases j <;> simp [pageRef]
  have h8 : pageRef 8 0 0 0 = 4 := by
    simp only [pageRef, Matrix.cons_val_zero, hy]
    norm_num
  refine ⟨by rw [h0]; rfl, h8, ?_, ?_⟩
  · rw [h0]; simp [pool, Fin.sum_univ_three]
  · rw [h0, h8]; simp [pool, Fin.sum_univ_three]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}

/-- Familiarity raises agreement by at least `1 - 2 price` while
premise-based justification stays at most `price` in both interviews. -/
theorem familiarity_separation (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {noise : ℝ} (hn : 0 < noise) :
    1 - 2 * pagePrice noise ≤
        μ.real (pageRead hB hnull hn false 8 0 ReportKind.agrees) -
          μ.real (pageRead hB hnull hn false 0 0 ReportKind.agrees) ∧
      μ.real (pageRead hB hnull hn false 8 0 ReportKind.justified) ≤ pagePrice noise ∧
      μ.real (pageRead hB hnull hn false 0 0 ReportKind.justified) ≤ pagePrice noise := by
  have hf := familiar_reads hB hnull hn
  have hu := unfamiliar_reads hB hnull hn false ReportKind.agrees
  exact ⟨by linarith [hf.1], hf.2, unfamiliar_reads hB hnull hn false ReportKind.justified⟩

/-- 25.6.7; L728. P: the admitted interview mind and ground of 25.6.2; a
familiar and an unfamiliar interview with the same heard item, differing
only in the learned life link to the agreeing reply (8 versus 0), no
premise route. C: 06.20's support condition holds at entry (the familiar
support of the agreeing reply pays its whole pool bill, GI3.1), the
familiar reference target clears the bar while the unfamiliar is zero;
natively, with agreement and premise-based justification as separate reads
of the same completed first answer, familiarity raises the agreement
probability by at least `1 - 2 price(noise)`, and premise-based
justification has probability at most `price(noise)` in both interviews.
Familiarity raises conclusion agreement without raising premise-based
justification beyond the error allowance. Supplied steps: none. -/
@[clause "25.6" 7]
theorem result_25_6_7_L728 :
    (type_of% @raceMind_admitted) ∧
    (type_of% @familiarity_support) ∧
    (type_of% @familiarity_support_condition) ∧
    (type_of% @familiar_routes) ∧
    (type_of% @sameExcept_agreeing) ∧
    (type_of% @familiar_reference) ∧
    (type_of% @unfamiliar_reference) ∧
    (type_of% @familiar_reads) ∧
    (type_of% @unfamiliar_reads) ∧
    (type_of% @familiarity_separation) ∧
    (type_of% @pagePrice_small) :=
  ⟨@raceMind_admitted, @familiarity_support, @familiarity_support_condition,
    @familiar_routes, @sameExcept_agreeing, @familiar_reference, @unfamiliar_reference,
    @familiar_reads, @unfamiliar_reads, @familiarity_separation, @pagePrice_small⟩

end
end MindFormal.A728ReadRepairs
