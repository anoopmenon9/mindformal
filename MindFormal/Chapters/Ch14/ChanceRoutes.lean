import MindFormal.Chapters.Ch14.ChanceCycle
import MindFormal.Equations.RationalMind
set_option linter.style.header false

namespace MindFormal.ChanceCycle
noncomputable section
open Set

/-- PC1.3's three complete pools before contrast feedback. -/
def controlPool : Fin 3 → ℝ := ![239 / 200, 237 / 200, 129 / 100]

/-- The proof's common contrast calibration, with the two displayed gaps. -/
def controlContrast (χ : ℝ) (q : Fin 3) : ℝ :=
  contrastEquilibrium (controlPool q) (1 / 10) χ
    ((6 / 5) * (![1 / 12, 1 / 12, 1 / 6] q))

/-- The two preparations use this same admitted mind. The differing
chance coefficient is in the entering relation bank, not in a replacement
experiment or a supplied native-law assertion. -/
def routeData : RationalMind 3 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 3 / 5
  g := 1 / 10
  β := 1 / 2
  η := ![1, 2]
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1 / 10
  gainCap := 1
  sensed := Finset.univ
  primary := {0}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := ![true, true, false]
  awarenessBar := 1 / 20
  attentionBar := 1 / 20
  actionBar := 1 / 20
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem routeData_admissible : routeData.Admissible := by
  constructor <;> norm_num [routeData, Fin.forall_fin_succ]

/-- The common money/sector display input for the three queries. -/
def controlInput (q : Fin 3) : Fin 3 → ℝ :=
  ![1 / 5 + (1 / 100) * (![5, 9 / 2, 5] q),
    1 / 5 + (1 / 100) * (![9 / 2, 4, 4] q),
    (6 / 5) * (![1 / 12, 1 / 12, 1 / 6] q)]

/-- PC1.3's attribute route has no option-to-option relation. The source's
two controls differ only in the contrast-to-larger-sector coefficient. -/
def routeState (χ : ℝ) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i, j) => if i = 1 ∧ j = 2 then χ else 0
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1,
    by constructor <;> intros <;> norm_num [mindActivity, mindTrace]⟩

/-- The proof's χ=1/2 and χ=1/10 controls disagree on PC1.4 while
keeping the displayed amounts, sectors, prize gain, contrast gain, baseline
and background pool. This is a reference-route nonidentification, not a
claim about a native choice probability of either preparation. -/
theorem controls_separate :
    (max (2 * controlContrast (1 / 2) 0) (2 * controlContrast (1 / 2) 1) <
      (1 / 100) / (1 / 2) ∧ (1 / 100) / (1 / 2) < controlContrast (1 / 2) 2) ∧
    ¬ (max (2 * controlContrast (1 / 10) 0) (2 * controlContrast (1 / 10) 1) <
      (1 / 100) / (1 / 10) ∧ (1 / 100) / (1 / 10) < controlContrast (1 / 10) 2) := by
  norm_num [controlContrast, controlPool, contrastEquilibrium]
  have h₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 1211 by norm_num)
  have h₂ := Real.sqrt_nonneg (1211 : ℝ)
  have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 1074 by norm_num)
  have h₄ := Real.sqrt_nonneg (1074 : ℝ)
  constructor <;> nlinarith

/-- Two fully admitted preparations agreeing on the lab's display and
ordinary common attribute routes need not agree on their quantitative
chance-route calibration. All required noise and both writers are live.
The preparation-level scope matches clause 6; native incidence is separate. -/
theorem route_not_identified :
    let I := routeData.toInstance routeData_admissible 1
    InstanceAdmission I ∧
    mindRelation (routeState (1 / 2)).val 1 2 ≠
      mindRelation (routeState (1 / 10)).val 1 2 ∧
    (∀ i j, (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) →
      mindRelation (routeState (1 / 2)).val i j = 0 ∧
        mindRelation (routeState (1 / 10)).val i j = 0) ∧
    (∀ i, mindActivity (routeState (1 / 2)).val i =
      mindActivity (routeState (1 / 10)).val i) ∧
    (∀ i b a, mindValue (routeState (1 / 2)).val i b a =
      mindValue (routeState (1 / 10)).val i b a) ∧
    (∀ q i, 0 ≤ controlInput q i) ∧
    (max (2 * controlContrast (1 / 2) 0) (2 * controlContrast (1 / 2) 1) <
      (1 / 100) / (1 / 2) ∧ (1 / 100) / (1 / 2) < controlContrast (1 / 2) 2) ∧
    ¬ (max (2 * controlContrast (1 / 10) 0) (2 * controlContrast (1 / 10) 1) <
      (1 / 100) / (1 / 10) ∧ (1 / 100) / (1 / 10) < controlContrast (1 / 10) 2) := by
  refine ⟨RationalMind.admission _ routeData_admissible zero_lt_one, ?_, ?_, ?_, ?_, ?_,
    controls_separate⟩
  · norm_num [routeState, mindRelation]
  · intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [routeState, mindRelation]
  · intro i; rfl
  · intro i b a; rfl
  · intro q i
    fin_cases q <;> fin_cases i <;> norm_num [controlInput]

end
end MindFormal.ChanceCycle
