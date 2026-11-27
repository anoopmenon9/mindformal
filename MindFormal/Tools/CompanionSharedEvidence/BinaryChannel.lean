import MindFormal.Tools.CompanionSharedEvidence.EvidentEvents
import MindFormal.Tools.CompanionSocial.FiniteChannels
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- A fair fresh source followed by the two declared independent reception
channels. A coordinate is a received report, not an internal-state read. -/
structure BinaryReception where
  leftError : ℝ
  rightError : ℝ
  left_nonneg : 0 ≤ leftError
  right_nonneg : 0 ≤ rightError
  left_small : leftError < 1/2
  right_small : rightError < 1/2

namespace BinaryReception
abbrev World := Bool × Bool × Bool

def reception (e : ℝ) (source report : Bool) : ℝ := if source = report then 1-e else e

def weight (C : BinaryReception) (x : World) : ℝ :=
  (1/2)*reception C.leftError x.1 x.2.1 * reception C.rightError x.1 x.2.2

theorem reception_nonneg {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (z r : Bool) :
    0 ≤ reception e z r := by unfold reception; split_ifs <;> linarith

theorem weight_nonneg (C : BinaryReception) (x : World) : 0 ≤ C.weight x := by
  apply mul_nonneg
  · exact mul_nonneg (by norm_num) (reception_nonneg C.left_nonneg
      (by linarith [C.left_small]) _ _)
  · exact reception_nonneg C.right_nonneg (by linarith [C.right_small]) _ _

theorem sum_weight (C : BinaryReception) : ∑ x, C.weight x = 1 := by
  simp [weight, reception, Fintype.sum_prod_type]
  ring

def pmf (C : BinaryReception) : PMF World := PMF.ofFintype
  (fun x ↦ ENNReal.ofReal (C.weight x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ C.weight_nonneg x), C.sum_weight]
    norm_num)

def law (C : BinaryReception) : Measure World := C.pmf.toMeasure

instance (C : BinaryReception) : IsProbabilityMeasure C.law := inferInstanceAs
  (IsProbabilityMeasure C.pmf.toMeasure)

theorem real_event (C : BinaryReception) (E : Set World) :
    C.law.real E = ∑ x, if x ∈ E then C.weight x else 0 := by
  classical
  rw [law, Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases h : x ∈ E <;> simp [indicator, h, pmf])]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ E <;> simp [indicator, h, pmf, C.weight_nonneg x]

def disagreement (C : BinaryReception) : ℝ :=
  C.leftError+C.rightError-2*C.leftError*C.rightError

def allOne : Set World := {x | x.2.1 = true ∧ x.2.2 = true}
def sourceOne : Set World := {x | x.1 = true}
def report (i : Bool) (x : World) : Bool := if i then x.2.2 else x.2.1
def partition (i : Bool) : Setoid World := Setoid.ker (report i)

theorem report_table (C : BinaryReception) :
    C.law.real {x | x.2.1 = false ∧ x.2.2 = false} = (1-C.disagreement)/2 ∧
    C.law.real {x | x.2.1 = true ∧ x.2.2 = true} = (1-C.disagreement)/2 ∧
    C.law.real {x | x.2.1 = false ∧ x.2.2 = true} = C.disagreement/2 ∧
    C.law.real {x | x.2.1 = true ∧ x.2.2 = false} = C.disagreement/2 ∧
    C.law.real {x | x.2.1 = x.2.2} = 1-C.disagreement ∧
    C.law.real {x | x.2.1 = x.1 ∧ x.2.2 = x.1} =
      (1-C.leftError)*(1-C.rightError) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp [real_event, weight, reception, disagreement, Fintype.sum_prod_type] <;> ring

theorem report_marginal (C : BinaryReception) (i r : Bool) :
    C.law.real {x | report i x = r} = 1/2 := by
  rw [real_event]
  cases i <;> cases r <;>
    simp [weight, reception, report, Fintype.sum_prod_type] <;> ring

theorem posterior_source (C : BinaryReception) (i : Bool) (x : World) :
    posterior C.law (partition i) sourceOne x =
      if report i x then 1-(if i then C.rightError else C.leftError)
      else (if i then C.rightError else C.leftError) := by
  unfold posterior
  change C.law.real (sourceOne ∩ {y | report i x = report i y}) /
    C.law.real {y | report i x = report i y} = _
  have hm : C.law.real {y | report i x = report i y} = 1/2 := by
    simpa only [eq_comm] using C.report_marginal i (report i x)
  rw [hm]
  rw [real_event]
  rcases x with ⟨z,a,b⟩
  cases i <;> cases a <;> cases b <;>
    simp [sourceOne, report, weight, reception, Fintype.sum_prod_type] <;> ring

theorem posterior_allOne (C : BinaryReception) (i : Bool) (x : World)
    (one : report i x = true) :
    posterior C.law (partition i) allOne x = 1-C.disagreement := by
  unfold posterior
  change C.law.real (allOne ∩ {y | report i x = report i y}) /
    C.law.real {y | report i x = report i y} = _
  rw [one]
  have hm : C.law.real {y | true = report i y} = 1/2 := by
    simpa only [eq_comm] using C.report_marginal i true
  rw [hm]
  rw [real_event]
  cases i <;> simp [allOne, report, weight, reception, disagreement,
    Fintype.sum_prod_type] <;> ring

def threshold (C : BinaryReception) : ℝ :=
  min (min (1-C.leftError) (1-C.rightError)) (1-C.disagreement)

theorem threshold_gt_half (C : BinaryReception) : 1/2 < C.threshold := by
  have hd : C.disagreement < 1/2 := by
    have h := mul_pos (show 0 < 1-2*C.leftError by linarith [C.left_small])
      (show 0 < 1-2*C.rightError by linarith [C.right_small])
    dsimp [disagreement]
    nlinarith
  simp only [threshold, lt_min_iff]
  exact ⟨⟨by linarith [C.left_small], by linarith [C.right_small]⟩, by linarith⟩

theorem first_order (C : BinaryReception) (p : ℝ)
    (above : max C.leftError C.rightError < p)
    (below : p ≤ min (1-C.leftError) (1-C.rightError)) :
    everyoneBelieves C.law partition p sourceOne = allOne := by
  ext x
  constructor
  · intro h
    have hl := h false
    have hr := h true
    rw [C.posterior_source] at hl hr
    change x.2.1 = true ∧ x.2.2 = true
    constructor
    · cases hx : x.2.1
      · simp only [report, Bool.false_eq_true, ↓reduceIte, hx] at hl
        exact False.elim (not_le_of_gt ((le_max_left _ _).trans_lt above) hl)
      · rfl
    · cases hx : x.2.2
      · simp only [report, ↓reduceIte, hx, Bool.false_eq_true] at hr
        exact False.elim (not_le_of_gt ((le_max_right _ _).trans_lt above) hr)
      · rfl
  · intro h i
    rcases h with ⟨hl,hr⟩
    rw [C.posterior_source]
    cases i
    · simpa only [report, Bool.false_eq_true, ↓reduceIte, hl] using (le_min_iff.mp below).1
    · simpa only [report, ↓reduceIte, hr] using (le_min_iff.mp below).2

theorem allOne_evident (C : BinaryReception) (p : ℝ) :
    allOne ⊆ everyoneBelieves C.law partition p allOne ↔ p ≤ 1-C.disagreement := by
  constructor
  · intro h
    have hx : (true,true,true) ∈ allOne := ⟨rfl,rfl⟩
    have hh := h hx false
    rwa [C.posterior_allOne false _ rfl] at hh
  · intro h x hx i
    rw [C.posterior_allOne]
    · exact h
    · cases i <;> simp only [report, Bool.false_eq_true, ↓reduceIte] <;>
        first | exact hx.1 | exact hx.2

theorem allOne_supports (C : BinaryReception) (p : ℝ)
    (h : p ≤ min (1-C.leftError) (1-C.rightError)) :
    allOne ⊆ everyoneBelieves C.law partition p sourceOne := by
  intro x hx i
  rw [C.posterior_source]
  cases i
  · simpa only [report, Bool.false_eq_true, ↓reduceIte, hx.1] using (le_min_iff.mp h).1
  · simpa only [report, ↓reduceIte, hx.2] using (le_min_iff.mp h).2

/-- The maximum common-belief degree is derived from the evident set and
the first-order test. No truth intersection is added to the recursion. -/
theorem common_threshold (C : BinaryReception) (p : ℝ) (x : World) (hx : x ∈ allOne) :
    x ∈ commonBelief (everyoneBelieves C.law partition p) sourceOne ↔ p ≤ C.threshold := by
  constructor
  · rintro ⟨F,hxF,evident,supports⟩
    have hb : p ≤ min (1-C.leftError) (1-C.rightError) := by
      have hl := supports hxF false
      have hr := supports hxF true
      rw [C.posterior_source] at hl hr
      simp only [report, Bool.false_eq_true, ↓reduceIte, hx.1] at hl
      simp only [report, ↓reduceIte, hx.2] at hr
      exact le_min hl hr
    have hd : p ≤ 1-C.disagreement := by
      by_cases above : max C.leftError C.rightError < p
      · have sub : F ⊆ allOne := by
          rw [← C.first_order p above hb]
          exact supports
        have he := evident hxF false
        have hm := posterior_mono C.law (partition false) sub x
        rw [C.posterior_allOne false x (by simpa only [report, Bool.false_eq_true,
          ↓reduceIte] using hx.1)] at hm
        exact he.trans hm
      · have he : max C.leftError C.rightError < 1/2 :=
          max_lt C.left_small C.right_small
        have ht := C.threshold_gt_half
        exact (not_lt.mp above).trans (by
          have h := (min_le_right (min (1-C.leftError) (1-C.rightError))
            (1-C.disagreement))
          change C.threshold ≤ 1-C.disagreement at h
          linarith)
    exact le_min hb hd
  · intro h
    have hh := le_min_iff.mp h
    exact ⟨allOne,hx,(C.allOne_evident p).mpr hh.2,C.allOne_supports p hh.1⟩

theorem positive_report_pairs (C : BinaryReception) (positive : 0 < C.disagreement) :
    ∀ a b : Bool, CompanionSocial.supportPair C.law (fun x ↦ x.2.1) (fun x ↦ x.2.2) a b := by
  intro a b hz
  have hd : C.disagreement < 1 := by
    have h := C.threshold_gt_half
    have ht : C.threshold ≤ 1-C.disagreement := min_le_right _ _
    linarith
  have hm : 0 < C.law.real {x | x.2.1 = a ∧ x.2.2 = b} := by
    rcases C.report_table with ⟨h00,h11,h01,h10,_,_⟩
    cases a <;> cases b
    · rw [h00]; linarith
    · rw [h01]; linarith
    · rw [h10]; linarith
    · rw [h11]; linarith
  have he : C.law.real {x | x.2.1 = a ∧ x.2.2 = b} = 0 := by
    exact congrArg ENNReal.toReal hz
  linarith

end BinaryReception
end
end MindFormal.CompanionSharedEvidence
