import MindFormal.Example.OmissionTests.SmoothResidue
import MindFormal.Example.OmissionTests.CompensatedRows

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Primitive finite minds for 04.18 and 04.33. Six contents: two responses,
the question and alternative cues, an instruction, and a primary channel.
Every required innovation is present; the single primary channel can receive zero. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set
open scoped BigOperators NNReal

/-- The source's linear-presence, identity-response, constant-gain family.
The last argument is the permitted small linear residue coefficient. -/
def omissionData (ν lam σ g β m η focus α ι ω ρ θ ell residue : ℚ) :
    RationalMind 6 1 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := ν
  σ := σ
  g := g
  β := β
  η := fun _ ↦ η
  τ := fun _ ↦ 1
  rate := fun _ ↦ lam
  driveInput := 1
  driveFocus := focus
  residue := fun _ ↦ residue
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1
  response := fun _ _ ↦ 1
  gainFloor := m
  gainWeight := fun _ _ ↦ 0
  gainCap := 1
  sensed := Finset.univ
  primary := {5}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ ell
  outputs := fun i ↦ decide (i.val < 2)
  awarenessBar := α
  attentionBar := ι
  actionBar := ω
  pause := fun b ↦ if b then ρ else θ
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

/-- All C1--C3 admission obligations follow from the printed primitive
signs. The response map and both relation terms remain in the admitted drift. -/
theorem omissionData_admissible (ν lam σ g β m η focus α ι ω ρ θ ell residue : ℚ)
    (hν : 0 < ν) (hlam : 0 < lam) (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hm : 0 < m) (hη : 0 < η)
    (hf : 0 < focus) (hα : 0 ≤ α) (hρ : 0 < ρ) (hθ : 0 < θ) :
    (omissionData ν lam σ g β m η focus α ι ω ρ θ ell residue).Admissible := by
  constructor <;> (try dsimp only [omissionData]) <;> try assumption
  all_goals first | decide +kernel | simp_all

/-- Every relation, activity and value coordinate has the chosen positive
loading, independently of state, input and focus. Traces retain D4's zero noise. -/
theorem omissionData_noise (D : RationalMind 6 1 Unit Unit Unit)
    (hD : D.Admissible) (ε : ℝ)
    (hload : ∀ c, D.loading c () = match c with
      | .inr (.inr (.inr _)) => 0
      | _ => 1) (z : InstanceArguments 6 1 Unit Unit) :
    (∀ i j, (D.toInstance hD ε).amplitude z (.inl (i,j)) () = ε) ∧
    (∀ i, (D.toInstance hD ε).amplitude z (.inr (.inl i)) () = ε) ∧
    (∀ i, (D.toInstance hD ε).amplitude z (.inr (.inr (.inl (i,0,())))) () = ε) ∧
    (∀ i, (D.toInstance hD ε).amplitude z (.inr (.inr (.inr (i,())))) () = 0) := by
  simp only [RationalMind.toInstance,hload,Rat.cast_one,mul_one,Rat.cast_zero,mul_zero]
  simp

/-- The finite distinct TC7 activity levels, with the wrong response
uniquely highest. Their sum plus all offsets is strictly below one. -/
def tc7Levels (i : Fin 6) : ℝ := (6-i.val : ℝ)/50

theorem tc7Levels_properties :
    (∀ i, 0 < tc7Levels i) ∧ Function.Injective tc7Levels ∧
      (∀ i, i ≠ 0 → tc7Levels i < tc7Levels 0) ∧
      (∑ i, (tc7Levels i+(1/100:ℝ))) < 1 ∧
      (1/1000:ℝ) < squareMass tc7Levels := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [tc7Levels]
  · intro i j he
    apply Fin.ext
    have hv : (i.val:ℝ) = (j.val:ℝ) := by
      dsimp [tc7Levels] at he
      linarith
    exact_mod_cast hv
  · intro i hi
    have hv : i.val ≠ 0 := fun he ↦ hi (Fin.ext he)
    have hp : (0:ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero hv
    dsimp [tc7Levels]
    linarith
  · norm_num [tc7Levels,Fin.sum_univ_succ]
  · norm_num [squareMass,tc7Levels,Fin.sum_univ_succ]

end
end MindFormal.OmissionTests
