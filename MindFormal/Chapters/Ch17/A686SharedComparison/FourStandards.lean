import MindFormal.Chapters.Ch17.A686SharedComparison.Utility
import MindFormal.Chapters.Ch17.A686SharedComparison.Game

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A686SharedComparison
noncomputable section
open Set A640Standards.HeldPool A640Standards.HeldPool.Worked
open A640SharedReports.HeldStandards
open scoped BigOperators

/-- RM1.18-19's endpoint vectors are the actual reference functions
searched by heldSearch, at the common deadline, without renormalization. -/
theorem endpoint_activities :
    (fun i ↦ heldActivity 3 3 i) = ![rise 1 3 * (13 / 30), rise 1 3 * (7 / 30)] ∧
    (fun i ↦ heldActivity (9 / 2) 3 i) = ![rise 1 3 * (23 / 90), rise 1 3 * (11 / 90)] := by
  obtain ⟨hd0, hd1, hf0, hf1⟩ := example_activities
  constructor <;> funext i <;> fin_cases i
  all_goals change referenceActivity 1 _ 0 3 = _
  all_goals rw [activity_reference]
  · simpa [exampleSupport] using hd0
  · simpa [exampleSupport] using hd1
  · simpa [exampleSupport] using hf0
  · simpa [exampleSupport] using hf1

/-- Each positive tolerance is evaluated with its own declared unit,
frequency and atom bands; no endpoint is normalized after its read. -/
theorem endpoint_tolerance (χ : ℝ) (p ε : Fin 2 → ℝ) (hχ : 0 < χ)
    (hp : ∀ i, 0 ≤ p i) (hε : ∀ i, 0 ≤ ε i) (P : ℝ) (hP : 0 < P) :
    (∀ i, |heldActivity P 3 i / χ - p i| ≤ ε i) ↔
      ∀ i, exampleSupport i / (1 / 10 + χ * (p i + ε i) / rise 1 3) ≤ P ∧
        (ε i < p i → P ≤ exampleSupport i / (1 / 10 + χ * (p i - ε i) / rise 1 3)) := by
  apply forall_congr'
  intro i
  rw [heldActivity, activity_reference]
  exact tolerance_iff (by norm_num) hP (rise_bounds (by norm_num) (by norm_num)).1 hχ (hp i) (hε i)

/-- P: exactly RM1.18's common held endpoint activities and the actual
held searches, their completed decoder and the two identical repeated
profiles. H: each semantic annotation, probability unit/frequency, utility
(including stipulated outcome probabilities) and payoff table is declared
before its comparison; zero starts, release zero, deadline three and fixed
Fin priority. Steps: none. C: one conjunction supplies all four RM1.19
nonadvantages: opposite-only logic and probability examples, both/neither
logic cases, incompatible common normalization, the newly bound arbitrary
utility tests and priority/early-deadline cases, and the newly bound full-menu
product point-law Nash cases. Exact equality uses the declared fixed unit;
positive tolerance uses the separate RM1.10 intersection. A finite native
majority requires its own full enclosure event with failure below one half;
settled membership requires its own invariant/convergence/payoff tests.
This exact deterministic conjunction supplies neither of those hypotheses. -/
@[clause "19.27" 75]
theorem result_19_27_75_L687 (u : Fin 2 → ℝ) :
    ((fun i ↦ heldActivity 3 3 i) = ![rise 1 3 * (13 / 30), rise 1 3 * (7 / 30)] ∧
     (fun i ↦ heldActivity (9 / 2) 3 i) = ![rise 1 3 * (23 / 90), rise 1 3 * (11 / 90)]) ∧
    ((∀ i:Fin 2,((1/5:ℝ) ≤ activity (1/10) 3 (rise 1 3) (exampleSupport i) ↔
      (![true,true]:Fin 2→Bool) i=true)) ∧
    (∀ i:Fin 2,((1/5:ℝ) ≤ activity (1/10) (9/2) (rise 1 3) (exampleSupport i) ↔
      (![true,false]:Fin 2→Bool) i=true)) ∧
    (correct ![true,true] ![true,true] ∧ ¬correct ![true,false] ![true,true]) ∧
    (correct ![true,false] ![true,false] ∧ ¬correct ![true,true] ![true,false]) ∧
    ((![true,true]:Fin 2→Bool) 0=true ∧ (![true,false]:Fin 2→Bool) 0=true) ∧
    (¬correct ![true,true] ![false,true] ∧ ¬correct ![true,false] ![false,true])) ∧
    (let h:=rise 1 3
    let D:Fin 2→ℝ:=![h*(13/30),h*(7/30)]
    let F:Fin 2→ℝ:=![h*(23/90),h*(11/90)]
    (D 0/(2*h/3)=13/20 ∧ D 1/(2*h/3)=7/20) ∧
    ¬(F 0/(2*h/3)=13/20 ∧ F 1/(2*h/3)=7/20) ∧
    (F 0/(17*h/45)=23/34 ∧ F 1/(17*h/45)=11/34) ∧
    ¬(D 0/(17*h/45)=23/34 ∧ D 1/(17*h/45)=11/34) ∧
    (∀ χ:ℝ,0<χ → ¬((D 0+D 1)/χ=1 ∧ (F 0+F 1)/χ=1)) ∧
    (D 0+D 1≠1 ∧ F 0+F 1≠1)) ∧
    (((∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity 3 t i)
      A640Standards.HeldPool.Worked.exampleNeed t 1) ∧
     (∃ t ≤ 3, FirstAt (fun i t ↦ heldActivity (9 / 2) t i)
      A640Standards.HeldPool.Worked.exampleNeed t 0)) ∧
    ((heldSearch 3 3).event = some (Real.log (7 / 4), 1) ∧
     (heldSearch (9 / 2) 3).event = some (Real.log (23 / 5), 0) ∧
     heldChoice 3 3 = some 1 ∧ heldChoice (9 / 2) 3 = some 0 ∧
     heldAct 3 = 1 ∧ heldAct (9 / 2) = 0) ∧
    (maximum u (heldAct 3) ↔ u 0 ≤ u 1) ∧
    (maximum u (heldAct (9 / 2)) ↔ u 1 ≤ u 0) ∧
    (u 0 < u 1 → maximum u (heldAct 3) ∧ ¬maximum u (heldAct (9 / 2))) ∧
    (u 1 < u 0 → maximum u (heldAct (9 / 2)) ∧ ¬maximum u (heldAct 3)) ∧
    (u 0 = u 1 → maximum u (heldAct 3) ∧ maximum u (heldAct (9 / 2))) ∧
    (u 0 = u 1 → ∀ priority : Fin 2,
      (priorityMaximum u priority (heldAct 3) ↔ priority = 1) ∧
      (priorityMaximum u priority (heldAct (9 / 2)) ↔ priority = 0)) ∧
    (∀ H : ℝ, H < Real.log (7 / 4) → H < Real.log (23 / 5) →
      (heldSearch 3 H).event = none ∧ (heldSearch (9 / 2) H).event = none)) ∧
    (((heldSearch 3 3).event = some (Real.log (7 / 4), 1) ∧
     (heldSearch (9 / 2) 3).event = some (Real.log (23 / 5), 0) ∧
     heldChoice 3 3 = some 1 ∧ heldChoice (9 / 2) 3 = some 0 ∧
     heldAct 3 = 1 ∧ heldAct (9 / 2) = 0) ∧
    repeatedProfile 3 = (fun _ ↦ 1) ∧ repeatedProfile (9 / 2) = (fun _ ↦ 0) ∧
    (∀ P : ℝ, FiniteDecision.Probability (repeatedJoint P) ∧
      ∀ i, FiniteDecision.Probability (repeatedMarginal P i)) ∧
    (∀ P : ℝ, ∀ s : Fin 2 → Fin 2,
      repeatedJoint P s = ∏ i, repeatedMarginal P i (s i)) ∧
    (∀ P : ℝ, ∀ u : Fin 2 → Fin 2 → ℝ,
      repeatedNash P u ↔ ∀ i d,
        pairPayoff u i (Function.update (repeatedProfile P) i d) ≤
          pairPayoff u i (repeatedProfile P)) ∧
    (repeatedNash 3 (dominant 1) ∧ ¬repeatedNash (9 / 2) (dominant 1)) ∧
    (repeatedNash (9 / 2) (dominant 0) ∧ ¬repeatedNash 3 (dominant 0)) ∧
    (repeatedNash 3 coordinate ∧ repeatedNash (9 / 2) coordinate) ∧
    (¬repeatedNash 3 anticordinate ∧ ¬repeatedNash (9 / 2) anticordinate)) ∧
    (∀ (χ : ℝ) (p ε : Fin 2 → ℝ), 0 < χ → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ ε i) →
      ∀ P : ℝ, 0 < P →
      ((∀ i, |heldActivity P 3 i / χ - p i| ≤ ε i) ↔
        ∀ i, exampleSupport i / (1 / 10 + χ * (p i + ε i) / rise 1 3) ≤ P ∧
          (ε i < p i → P ≤ exampleSupport i / (1 / 10 + χ * (p i - ε i) / rise 1 3)))) := by
  exact ⟨endpoint_activities, result_logic_19_27_75_L642,
    result_probability_19_27_80_L642, result_19_27_81_L687 u,
    result_19_27_82_L687, endpoint_tolerance⟩

end
end MindFormal.A686SharedComparison
