import MindTag
import MindFormal.Run.A640Standards.MenuLaw
import MindFormal.Chapters.Ch17.A640Standards.GameTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows FiniteDecision MenuGames
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i))
  (positive : 0 < (p.marks E π).accepted Prod.fst) (fallback : (i : A) → C i)

def MenuNash (u : A → ((i : A) → C i) → ℝ) : Prop :=
  p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Nash u

/-- Full original-menu UO1.10. Different players can have different
menus; no artificial action becomes an allowed deviation. The actual
free law retains every absent or off-menu mark in its separate guard. -/
@[clause "19.22" 28]
theorem result_menu_19_22_28_L641 (u : A → ((i : A) → C i) → ℝ) :
    MenuNash E p π decode positive fallback u ↔
      p.menuInvalid E π decode ∧
      (p.menuLaw E π decode positive fallback).Product ∧ ∀ i,
        Finset.univ.sup' Finset.univ_nonempty
            ((p.menuLaw E π decode positive fallback).payoff u i)-
          mean ((p.menuLaw E π decode positive fallback).marginal i)
            ((p.menuLaw E π decode positive fallback).payoff u i)=0 := by
  rw [MenuNash,Law.nash_iff]

def MenuResponse (u : A → ((i : A) → C i) → ℝ)
    (response : (i : A) → (C i → ℝ) → C i → ℝ) : Prop :=
  p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Product ∧
    ∀ i, (p.menuLaw E π decode positive fallback).marginal i=
      response i ((p.menuLaw E π decode positive fallback).payoff u i)

omit [∀ i, Nonempty (C i)] in
/-- The independent response-family label retains its own fixed-point
test in the declared payoff units, rather than substituting Nash regret. -/
@[clause "19.22" 30]
theorem result_menu_19_22_30_L641 (u : A → ((i : A) → C i) → ℝ)
    (response : (i : A) → (C i → ℝ) → C i → ℝ) :
    MenuResponse E p π decode positive fallback u response ↔
      p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Product ∧
        ∀ i, (p.menuLaw E π decode positive fallback).marginal i=
          response i ((p.menuLaw E π decode positive fallback).payoff u i) := Iff.rfl

def MenuCorrelated (u : A → ((i : A) → C i) → ℝ) : Prop :=
  p.menuInvalid E π decode ∧ (p.menuLaw E π decode positive fallback).Correlated u

omit [∀ i, Nonempty (C i)] in
theorem menu_correlated_tests (u : A → ((i : A) → C i) → ℝ) :
    MenuCorrelated E p π decode positive fallback u ↔
      p.menuInvalid E π decode ∧
        ∀ i (q : C i → C i → ℝ), (∀ a b, 0 ≤ q a b) →
          0 ≤ ∑ a, ∑ b, q a b*(p.menuLaw E π decode positive fallback).gain u i a b := by
  rw [MenuCorrelated,Law.correlated_iff]

section Controlled
variable {Y : Type*} [MeasurableSpace Y]
  (controls : (i : A) → C i → Law.Opponents (C := C) i →
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (protocols : (i : A) → C i → Law.Opponents (C := C) i →
    EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (entering : (i : A) → C i → Law.Opponents (C := C) i → Measure X)
  [∀ i a s, IsProbabilityMeasure (entering i a s)]
  (feedback : OfferRecord A N n V Λ Unit → Y) (hm : Measurable feedback)

def menuControlledLaw (i : A) (a : C i) (s : Law.Opponents (C := C) i) :
    ProbabilityMeasure Y := by
  letI := Kernel.IsMarkovKernel.map ((protocols i a s).kernel (controls i a s)) hm
  exact ⟨(((protocols i a s).kernel (controls i a s)).map feedback) ∘ₘ entering i a s,
    inferInstance⟩

def menuFeedback (i : A) (a : C i) :
    (Law.Opponents (C := C) i → ℝ) →ₗ[ℝ] ({s : Set Y // MeasurableSet s} → ℝ) :=
  completeFeedback (fun s ↦ (menuControlledLaw controls protocols entering feedback hm i a s).val)

def MenuUnitary (u : A → ((i : A) → C i) → ℝ) : Prop :=
  let S := p.menuLaw E π decode positive fallback
  p.menuInvalid E π decode ∧ S.Product ∧
    ∃ belief : (i : A) → Law.Opponents (C := C) i → ℝ,
      (∀ i, Probability (belief i)) ∧ ∀ i a, 0 < S.marginal i a →
        (∀ b, (∑ s, belief i s*u i (Law.insert i b s)) ≤
          ∑ s, belief i s*u i (Law.insert i a s)) ∧
        menuFeedback controls protocols entering feedback hm i a (belief i)=
          menuFeedback controls protocols entering feedback hm i a
            (fun s ↦ ∏ j, S.marginal j.val (s j))

omit [∀ i, Nonempty (C i)] in
/-- Unitary self-confirmation uses one common conjecture for a player,
played-act optimality and every measurable complete controlled-feedback
event. The feedback alphabet and its extra signals may be infinite. -/
@[clause "19.22" 32]
theorem result_menu_19_22_32_L641 (u : A → ((i : A) → C i) → ℝ) :
    MenuUnitary E p π decode positive fallback controls protocols entering feedback hm u ↔
      let S := p.menuLaw E π decode positive fallback
      p.menuInvalid E π decode ∧ S.Product ∧
        ∃ belief : (i : A) → Law.Opponents (C := C) i → ℝ,
          (∀ i, Probability (belief i)) ∧ ∀ i a, 0 < S.marginal i a →
            (∀ b, (∑ s, belief i s*u i (Law.insert i b s)) ≤
              ∑ s, belief i s*u i (Law.insert i a s)) ∧
            belief i-(fun s ↦ ∏ j, S.marginal j.val (s j)) ∈ LinearMap.ker
              (menuFeedback controls protocols entering feedback hm i a) := by
  simp only [MenuUnitary,feedback_fiber]

end Controlled

omit [∀ i, Nonempty (C i)] in
/-- SM1.4 uses actual met-opponent contrasts. Complete product play and
absence of invalid mass remain separate exact tests. The converse retains
the weaker necessary maximizing-support condition. -/
@[clause "19.61" 5]
theorem result_menu_19_61_5_L641 (u : A → ((i : A) → C i) → ℝ)
    (learned : (i : A) → C i → ℝ)
    (zero : p.menuInvalid E π decode)
    (product : (p.menuLaw E π decode positive fallback).Product)
    (contrasts : ∀ i a b, learned i a - learned i b =
      (p.menuLaw E π decode positive fallback).payoff u i a -
        (p.menuLaw E π decode positive fallback).payoff u i b)
    (selects : ∀ i a, 0 < (p.menuLaw E π decode positive fallback).marginal i a →
      ∀ b, learned i b ≤ learned i a) :
    MenuNash E p π decode positive fallback u ∧
      (MenuNash E p π decode positive fallback u ↔
        ∀ i a, 0 < (p.menuLaw E π decode positive fallback).marginal i a →
          ∀ b, (p.menuLaw E π decode positive fallback).payoff u i b ≤
            (p.menuLaw E π decode positive fallback).payoff u i a) := by
  refine ⟨⟨zero,Law.contrast_nash _ u learned product contrasts selects⟩,?_⟩
  simp only [MenuNash,Law.nash_support_iff,zero,product,true_and]

end
end MindFormal.A640Standards
