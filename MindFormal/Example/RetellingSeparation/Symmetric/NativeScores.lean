import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RatingNative
import MindFormal.Run.NativeRecordSpace
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def confidenceCategory (margin : ℝ) : ℝ :=
  if margin ≤ 0 then 1 else if margin ≤ 1/20 then 2 else if margin ≤ 1/10 then 3
  else if margin ≤ 3/20 then 4 else if margin ≤ 1/5 then 5 else if margin ≤ 2/5 then 6 else 7

def rawConfidence (second : Bool) (label : Contents ⊕ Unit) : ℝ :=
  if label = Sum.inl (ratingHigh second) then (if second then 1 else 7)
  else if label = Sum.inl (ratingLow second) then (if second then 7 else 1) else 4

def scoredConfidence (second : Bool) (label : Contents ⊕ Unit) : ℝ :=
  if second then 8-rawConfidence second label else rawConfidence second label

theorem scoredConfidence_range (second : Bool) (label : Contents ⊕ Unit) :
    scoredConfidence second label ∈ Icc (1 : ℝ) 7 := by
  cases second <;> unfold scoredConfidence rawConfidence <;> split_ifs <;>
    constructor <;> norm_num

theorem scoredConfidence_high (second : Bool) :
    scoredConfidence second (Sum.inl (ratingHigh second)) = 7 := by
  cases second <;> norm_num [scoredConfidence,rawConfidence]

theorem confidenceCategory_top {margin : ℝ} (h : 2 / 5 < margin) : confidenceCategory margin = 7
  := by
  unfold confidenceCategory
  have h0 : ¬margin ≤ 0 := by linarith
  have h1 : ¬margin ≤ 1/20 := by linarith
  have h2 : ¬margin ≤ 1/10 := by linarith
  have h3 : ¬margin ≤ 3/20 := by linarith
  have h4 : ¬margin ≤ 1/5 := by linarith
  simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right
    h4,ite_eq_right (not_le.mpr h)]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation

def nativeConfidence (second : Bool) (ω : Ω) : ℝ :=
  scoredConfidence second (((ℰ).supportRecord horizon false (ratingIndex second) ω).2)

def nativeConfidenceMean (ω : Ω) : ℝ :=
  (nativeConfidence s hs G hG use sourceQuery high false ω+
    nativeConfidence s hs G hG use sourceQuery high true ω)/2

def nativeConsistency (ω : Ω) : ℝ :=
  if ((ℰ).supportRecord horizon false 1 ω).2 = Sum.inl original then 1 else 0

theorem nativeConfidence_range (second : Bool) (ω : Ω) :
    nativeConfidence s hs G hG use sourceQuery high second ω ∈ Icc (1 : ℝ) 7 :=
  scoredConfidence_range second _

theorem nativeConfidenceMean_range (ω : Ω) :
    nativeConfidenceMean s hs G hG use sourceQuery high ω ∈ Icc (1 : ℝ) 7 := by
  have h0 := nativeConfidence_range s hs G hG use sourceQuery high false ω
  have h1 := nativeConfidence_range s hs G hG use sourceQuery high true ω
  unfold nativeConfidenceMean
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem nativeConsistency_range (ω : Ω) :
    nativeConsistency s hs G hG use sourceQuery high ω ∈ Icc (0 : ℝ) 1 := by
  unfold nativeConsistency
  split_ifs <;> constructor <;> norm_num

theorem nativeConfidence_measurable (second : Bool) :
    Measurable (nativeConfidence s hs G hG use sourceQuery high second) :=
  (measurable_of_finite (scoredConfidence second)).comp
    (measurable_snd.comp ((ℰ).support_record_measurable horizon false (ratingIndex second)))

theorem nativeConfidenceMean_measurable :
    Measurable (nativeConfidenceMean s hs G hG use sourceQuery high) :=
  ((nativeConfidence_measurable s hs G hG use sourceQuery high false).add
    (nativeConfidence_measurable s hs G hG use sourceQuery high true)).div_const 2

theorem nativeConsistency_measurable :
    Measurable (nativeConsistency s hs G hG use sourceQuery high) := by
  let f := fun label : Contents ⊕ Unit ↦ if label = Sum.inl original then (1 : ℝ) else 0
  exact (measurable_of_finite f).comp
    (measurable_snd.comp ((ℰ).support_record_measurable horizon false 1))

theorem nativeConfidenceMean_integrable :
    Integrable (nativeConfidenceMean s hs G hG use sourceQuery high) G.μ := by
  let := G.probability
  apply Integrable.mono' (integrable_const (7 : ℝ))
    (nativeConfidenceMean_measurable s hs G hG use sourceQuery high).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(nativeConfidenceMean_range s hs G hG use
    sourceQuery high ω).1])]
  exact (nativeConfidenceMean_range s hs G hG use sourceQuery high ω).2

theorem nativeConsistency_integrable :
    Integrable (nativeConsistency s hs G hG use sourceQuery high) G.μ := by
  let := G.probability
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (nativeConsistency_measurable s hs G hG use sourceQuery high).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (nativeConsistency_range s hs G hG use sourceQuery high ω).1]
  exact (nativeConsistency_range s hs G hG use sourceQuery high ω).2

theorem nativeConsistency_answer (ω : Ω) {i : Contents}
    (he : ((((ℰ).supportHistory ω).native horizon false).search 1).event = some (100, i)) :
    nativeConsistency s hs G hG use sourceQuery high ω = if i = original then 1 else 0 := by
  have hh := ((ℰ).support_record_event_iff horizon false 1 ω 100 i).mpr he
  simp only [nativeConsistency,hh,Sum.inl.injEq]

theorem native_ratings_scored (ω : Ω)
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |((ℰ).supportHistory ω).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {a : Contents}
    (he : ((((ℰ).supportHistory ω).native horizon false).search 1).event = some (100, a)) :
    (∀ second,nativeConfidence s hs G hG use sourceQuery high second ω = 7) ∧
      nativeConfidenceMean s hs G hG use sourceQuery high ω = 7 := by
  have hh := complete_native_ratings s hs G hG use sourceQuery high ω hω hb hu he
  have hslot (second : Bool) :
      ((ℰ).supportRecord horizon false (ratingIndex second) ω).2 = Sum.inl (ratingHigh second) := by
    have hrecord : (ℰ).supportRecord horizon false (ratingIndex second) ω =
        (ratingTime second,Sum.inl (ratingHigh second)) := by
      apply ((ℰ).support_record_event_iff horizon false (ratingIndex second) ω (ratingTime second)
        (ratingHigh second)).mpr
      cases second
      · exact hh.1
      · exact hh.2
    exact congrArg Prod.snd hrecord
  have hscore (second : Bool) : nativeConfidence s hs G hG use sourceQuery high second ω = 7 := by
    rw [nativeConfidence,hslot]
    exact scoredConfidence_high second
  refine ⟨hscore,?_⟩
  unfold nativeConfidenceMean
  rw [hscore false,hscore true]
  norm_num

theorem native_rating_measures_margin (ω : Ω)
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |((ℰ).supportHistory ω).driver t c| ≤ innovationAllowance)
    (hu : use = Use.original ∨ use = Use.replacement ∨ use = Use.none)
    {a : Contents}
    (he : ((((ℰ).supportHistory ω).native horizon false).search 1).event = some (100, a))
    (second : Bool) :
    nativeConfidence s hs G hG use sourceQuery high second ω = confidenceCategory
      (((ℰ).supportHistory ω).x (ratingTime second) event-((ℰ).supportHistory ω).x (ratingTime
        second) rival) := by
  rw [(native_ratings_scored s hs G hG use sourceQuery high ω hω hb hu he).1 second]
  symm
  apply confidenceCategory_top
  exact complete_confidence_margin s hs G hG use sourceQuery high ω hω hb hu _
    (by cases second <;> norm_num [ratingTime,horizon])

theorem native_confidence_expectation {good : Set Ω} (hm : MeasurableSet good)
    {failure : ℝ} (hp : 1 - failure ≤ G.μ.real good)
    (hgood : ∀ ω ∈ good, nativeConfidenceMean s hs G hG use sourceQuery high ω = 7) :
    |(∫ ω,nativeConfidenceMean s hs G hG use sourceQuery high ω ∂G.μ)-7| ≤ 6*failure := by
  let := G.probability
  have htot := measureReal_add_measureReal_compl (μ := G.μ) hm
  rw [probReal_univ] at htot
  have hfail : G.μ.real goodᶜ ≤ failure := by linarith
  have hi := nativeConfidenceMean_integrable s hs G hG use sourceQuery high
  have hlo := bounded_read_gap G.μ good hm
    (fun ω ↦ nativeConfidenceMean s hs G hG use sourceQuery high ω-7) (hi.sub (integrable_const 7))
    (gap := 0) le_rfl (by norm_num : (0 : ℝ) ≤ 6) hfail
    (by intro ω hω; rw [hgood ω hω]; norm_num)
    (by intro ω _; linarith [(nativeConfidenceMean_range s hs G hG use sourceQuery high ω).1])
  rw [integral_sub hi (integrable_const 7)] at hlo
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hlo
  have hup : (∫ ω,nativeConfidenceMean s hs G hG use sourceQuery high ω ∂G.μ) ≤ 7 := by
    calc
      _ ≤ ∫ _ω : Ω,(7 : ℝ) ∂G.μ := integral_mono hi (integrable_const 7)
        (fun ω ↦ (nativeConfidenceMean_range s hs G hG use sourceQuery high ω).2)
      _ = 7 := by simp
  have hf0 : 0 ≤ failure := by linarith [measureReal_nonneg (μ := G.μ) (s := goodᶜ)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end MindFormal.RetellingSeparation.Symmetric
