import MindFormal.Chapters.Ch03.InspectionTiming.Native

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The aspiration, order, scalar read and maximizer are declared from
the preparation. The native labels above are connected to those benchmarks. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

def aspiration : ℝ := 2/5-(3/10)*(1-Real.exp (-1))

theorem aspiration_between : (utility 0:ℝ) < aspiration ∧ aspiration < (utility 1:ℝ) := by
  have he := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1)
  have hp := Real.exp_pos (-(1:ℝ))
  have hb : Real.exp (-(1:ℝ)) < 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div,div_lt_iff₀ (Real.exp_pos _)]
    norm_num at he
    linarith
  norm_num [utility,aspiration]
  constructor <;> linarith

/-- Unit matched inspections give exactly the independently chosen cutoff,
including endpoint equality. This is the expressly held comparison only. -/
theorem aspiration_classifier (U : ℝ) :
    2/5 ≤ U+(3/10)*(1-Real.exp (-1)) ↔ aspiration ≤ U := by
  dsimp [aspiration]
  constructor <;> intro h <;> linarith

theorem first_acceptable :
    aspiration ≤ (utility 1:ℝ) ∧
      ∀ i : Fin 4, i<1 → (utility i:ℝ)<aspiration := by
  refine ⟨aspiration_between.2.le,?_⟩
  intro i hi
  have he : i=0 := Fin.ext (by exact Nat.eq_zero_of_le_zero (by exact Nat.le_of_lt_succ hi))
  subst i
  exact aspiration_between.1

theorem unique_maximizer : ∀ i : Fin 4, i.val<3 → i≠2 →
    (utility i:ℝ)<(utility 2:ℝ) := by
  intro i hi hn
  fin_cases i <;> norm_num [utility] at *

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The current two-element values preserve the preparation's strict
maximum at every pre-act time; no value bank is held on the actual path. -/
theorem current_maximizer (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (sequential : Bool) (ω : Ω)
    (hω : (experiment B hB sequential).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤2 → ∀ c,
      |((experiment B hB sequential).supportHistory ω).driver t c|<allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime ((experiment B hB sequential).supportHistory ω) 2))
    (i : Fin 4) (hi : i.val<3) (hne : i≠2) :
    mindValue (((experiment B hB sequential).supportHistory ω).state t) i 0 ()-
        mindValue (((experiment B hB sequential).supportHistory ω).state t) i 1 () <
      mindValue (((experiment B hB sequential).supportHistory ω).state t) 2 0 ()-
        mindValue (((experiment B hB sequential).supportHistory ω).state t) 2 1 () := by
  have hv := (prefix_box B hB sequential ω hω hnoise t ht).2.2
  have h0 := hv i 0 ()
  have h1 := hv i 1 ()
  have h2 := hv 2 0 ()
  have h3 := hv 2 1 ()
  have hgap : (utility i:ℝ)+4*EV < (utility 2:ℝ) := by
    fin_cases i <;> norm_num [utility,EV,epsilon,allowance] at *
  norm_num [start_v,utility] at h0 h1 h2 h3
  norm_num [utility] at hgap
  linarith [(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).2]

/-- The sequential native act occurs inside option 2's actual inspection,
and therefore differs from the independently declared maximum-value label. -/
theorem sequential_choice_time (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (ω : Ω) (hω : (experiment B hB true).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t≤2 → ∀ c,
      |((experiment B hB true).supportHistory ω).driver t c|<allowance) :
    ∃ t ∈ Ioc (11/10:ℝ) 2,
      ((((experiment B hB true).supportHistory ω).native 2 false).search 0).event = some (t,1) := by
  obtain ⟨t,ht,he⟩ := native_winner B hB true ω hω hnoise
  change ((((experiment B hB true).supportHistory ω).native 2 false).search 0).event =
    some (t,1) at he
  refine ⟨t,⟨?_,ht.2⟩,he⟩
  by_contra hn
  let G := (experiment B hB true).supportHistory ω
  have hp : t ∈ Icc 0 (firstActTime G 2) := by
    rw [firstActTime_of_event G 2 he]; exact ⟨ht.1,le_rfl⟩
  have hs := prefix_score B hB true ω hω hnoise hp 1
  rw [sequential_unoffered ⟨ht.1,not_lt.mp hn⟩] at hs
  have hg := (((G).native 2 false).search 0).attained t 1 he |>.2.2
  have hreads : G.reads=mind.reads := rfl
  rw [hreads,guard_action] at hg
  norm_num at hg
  change |G.reads.output (physicalReadState 1 (G.realPath t))-(0+(utility 1:ℝ))|≤EO at hs
  rw [hreads] at hs
  norm_num [utility] at hs
  have herr : EO<1/100 := by norm_num [EO,EX,Q,EW,EV,epsilon,allowance]
  linarith [(abs_le.mp hs).2]

end
end MindFormal.InspectionTiming
