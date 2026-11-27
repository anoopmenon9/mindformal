import MindFormal.Example.A630GameLearning.ValueBounds
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Run.StateRun

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem action_score (a : Fin 2) (epsilon : ℝ) (s : State)
    (hp : PhysicalMindState s) (i : Fin 4) :
    (mind a epsilon).reads.scores false (physicalRetract s) i =
      epsilon*mindActivity s i+mindValue s i 0 ()-mindValue s i 1 () := by
  change output epsilon (mindActivity (physicalRetract s).val i,
    mindValue (physicalRetract s).val i) = _
  rw [physicalRetract_of_physical hp]
  rfl

theorem action_guard (a : Fin 2) (epsilon : ℝ) (s : State)
    (hp : PhysicalMindState s) (i : Fin 4) :
    (mind a epsilon).reads.guards false (physicalRetract s) i =
      if i=0 ∨ i=1 then epsilon*mindActivity s i+mindValue s i 0 ()-
        mindValue s i 1 ()-1/25 else -1 := by
  simp only [PhysicalNativeReads.guards,mind,withFunctions,RationalMind.toInstance,
    groupData,data,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split_ifs
  · change output epsilon (mindActivity (physicalRetract s).val i,
      mindValue (physicalRetract s).val i)-(1/25:ℚ)=_
    rw [physicalRetract_of_physical hp]
    norm_num [output]
  · rfl

theorem focus_guard (a : Fin 2) (epsilon : ℝ) (s : State)
    (hp : PhysicalMindState s) (i : Fin 4) :
    (mind a epsilon).reads.guards true (physicalRetract s) i =
      min (mindActivity s i-1/20)
        (mindActivity s i+epsilon*(mindValue s i 0 ()-mindValue s i 1 ())-1/20) := by
  simp only [PhysicalNativeReads.guards,mind,withFunctions,RationalMind.toInstance,
    groupData,data,ContinuousMap.coe_mk,ite_true]
  change min (mindActivity (physicalRetract s).val i-(1/20:ℚ))
    (attention epsilon (mindActivity (physicalRetract s).val i,
      mindValue (physicalRetract s).val i)-(1/20:ℚ))=_
  rw [physicalRetract_of_physical hp]
  norm_num [attention,A640SharedReports.Source.output]

def armZ (reminder : Bool) : ℝ := if reminder then 1/10 else -1/10
def nextLabel (reminder : Bool) : Fin 4 := if reminder then 1 else 0

theorem armZ_bounds (arm : Bool) : armZ arm∈Icc (-(1/10):ℝ) (1/10) := by
  cases arm <;> norm_num [armZ]

theorem comparison_winner (arm : Bool) :
    21/100 < Comparison.bank (armZ arm) 1 (nextLabel arm) 0-
      Comparison.bank (armZ arm) 1 (nextLabel arm) 1 ∧
    ∀ j : Fin 4, (j=0 ∨ j=1) → j≠nextLabel arm →
      (9/100:ℝ) <
        (Comparison.bank (armZ arm) 1 (nextLabel arm) 0-Comparison.bank (armZ arm) 1 (nextLabel arm) 1)-
        (Comparison.bank (armZ arm) 1 j 0-Comparison.bank (armZ arm) 1 j 1) := by
  have hd := Comparison.endpoint_doses
  have hg := Comparison.endpoint_gaps
  cases arm
  · constructor
    · rw [Comparison.signed_bank]
      norm_num [armZ,nextLabel,Comparison.presence]
      linarith [hd.2.2.1]
    · intro j hj hn
      rcases hj with rfl | rfl
      · exact (hn rfl).elim
      · have hh := Comparison.score_gap (-1/10)
        norm_num [armZ,nextLabel] at *
        linarith [hg.2]
  · constructor
    · rw [Comparison.signed_bank]
      norm_num [armZ,nextLabel,Comparison.presence]
      linarith [hd.1]
    · intro j hj hn
      rcases hj with rfl | rfl
      · have hh := Comparison.score_gap (1/10)
        norm_num [armZ,nextLabel] at *
        linarith [hg.1]
      · exact (hn rfl).elim

variable (G : SharpPath 4 2 Unit Unit) {epsilon z : ℝ}
    (he : epsilon ∈ Ioc (0:ℝ) (1/10000000))
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hd : G.data = nativeData epsilon) (hs : G.state 0 = start z)
    (hξ : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |G.driver t.toNNReal c| ≤ epsilon)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, G.input t i ≤ 13/40)
    (hheld : ∀ t ∈ Ioo (0:ℝ) 1, G.input t = heldInput z)

include he hz hd hs hξ hu hheld in
theorem output_enclosure {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (a : Fin 2) (i : Fin 4) :
    |(mind a epsilon).reads.scores false (physicalRetract (G.state t)) i-
      (Comparison.bank z t i 0-Comparison.bank z t i 1)| ≤ 10001*epsilon := by
  rw [action_score _ _ _ (G.physical t)]
  have hx := activity_unit G he hz hd hs hξ ht i
  have hv0 := value_enclosure G he hz hd hs hξ hu hheld ht i 0
  have hv1 := value_enclosure G he hz hd hs hξ hu hheld ht i 1
  have ha : |epsilon*mindActivity (G.state t) i|≤epsilon := by
    rw [abs_mul,abs_of_nonneg he.1.le,abs_of_nonneg ((G.physical t).1 i)]
    nlinarith [mul_le_mul_of_nonneg_left hx he.1.le]
  have heq : epsilon*mindActivity (G.state t) i+mindValue (G.state t) i 0 ()-
      mindValue (G.state t) i 1 ()-(Comparison.bank z t i 0-Comparison.bank z t i 1)=
      epsilon*mindActivity (G.state t) i+(mindValue (G.state t) i 0 ()-Comparison.bank z t i 0)-
        (mindValue (G.state t) i 1 ()-Comparison.bank z t i 1) := by ring
  rw [heq]
  have hh := abs_add_le (epsilon*mindActivity (G.state t) i)
    (mindValue (G.state t) i 0 ()-Comparison.bank z t i 0)
  exact (abs_sub _ _).trans (by linarith)

include he hz hd hs hξ hu hheld in
theorem focus_qualified {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (a : Fin 2) (i : Fin 4) :
    0 < (mind a epsilon).reads.guards true (physicalRetract (G.state t)) i := by
  rw [focus_guard _ _ _ (G.physical t),lt_min_iff]
  have hx := abs_le.mp (activity_enclosure G he hz hd hs hξ hu hheld ht i)
  have hp := presence_bounds hz i
  have hv (b : Fin 2) : |mindValue (G.state t) i b ()|≤1+5000*epsilon := by
    have he' := value_enclosure G he hz hd hs hξ hu hheld ht i b
    have hb := comparison_bank_bound hz ht i b
    have hh := abs_add_le (mindValue (G.state t) i b ()-Comparison.bank z t i b)
      (Comparison.bank z t i b)
    rw [sub_add_cancel,abs_of_nonneg hb.1] at hh
    linarith [hb.2]
  have hvals := (abs_sub _ _).trans (add_le_add (hv 0) (hv 1))
  have he2 := mul_le_mul_of_nonneg_left he.2 he.1.le
  have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hvals).1 he.1.le
  constructor <;> nlinarith [he.2,hx.1,hp.1]

end
end MindFormal.A630GameLearning.Source
