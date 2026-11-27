import MindTag
import MindFormal.Chapters.Ch17.A640Standards.EncounterLaw
import MindFormal.Chapters.Ch17.StageTests
import MindFormal.Tools.A640Standards.SemanticBattery

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows Games FiniteDecision StageFlow
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X C : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Fintype C] [Nonempty C]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  (decode : (a : A) → Fin (N a) → Option C)
  (positive : 0 < (p.marks E π).accepted Prod.fst) (fallback : C)

/-- The original-menu Nash label is guarded by the test on all native
invalid profiles. The fallback has no effect under that exact guard. -/
def NativeNash (u : A → (A → C) → ℝ) : Prop :=
  (p.stage E π decode positive).NoActZero ∧
    StageNash ((p.stage E π decode positive).originalView fallback) u

/-- UO1.10 on the internally constructed complete native free-act law:
no invalid mass, the actual product test, and zero regret against the
actual product marginals. The imported finite decision theorem proves all
mixed deviations as averages of pure deviations, in both directions. -/
theorem result_19_22_28_L641 (u : A → (A → C) → ℝ) :
    NativeNash E p π decode positive fallback u ↔
      (∀ s : A → Option C, (∃ i, s i=none) → (p.stage E π decode positive).joint s=0) ∧
      ProductLaw ((p.stage E π decode positive).originalView fallback).joint
        ((p.stage E π decode positive).originalView fallback).marginal ∧
      ∀ i, Finset.univ.sup' Finset.univ_nonempty
          (gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i) -
        mean (((p.stage E π decode positive).originalView fallback).marginal i)
          (gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i)=0 := by
  rw [NativeNash,(p.stage E π decode positive).noActZero_iff,stage_nash_iff]

/-- A specified response family and its payoff units are declared before
testing the native law. They are not fitted from its observed frequencies. -/
def NativeResponse (response : A → (C → ℝ) → (C → ℝ))
    (u : A → (A → C) → ℝ) : Prop :=
  (p.stage E π decode positive).NoActZero ∧
    ProductLaw ((p.stage E π decode positive).originalView fallback).joint
      ((p.stage E π decode positive).originalView fallback).marginal ∧
    ∀ i, ((p.stage E π decode positive).originalView fallback).marginal i=
      response i (gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i)

omit [Nonempty C] in
/-- The specified-response label has its own no-invalid-mass, product,
and response-family fixed-point test. Zero Nash regret is not substituted.
The response may be any independently specified family; Gaussian
identification, when requested, is supplied by stage_quantal_calibration. -/
theorem result_19_22_30_L641
    (response : A → (C → ℝ) → (C → ℝ)) (u : A → (A → C) → ℝ) :
    NativeResponse E p π decode positive fallback response u ↔
      (∀ s : A → Option C, (∃ i, s i=none) → (p.stage E π decode positive).joint s=0) ∧
      ProductLaw ((p.stage E π decode positive).originalView fallback).joint
        ((p.stage E π decode positive).originalView fallback).marginal ∧
      ∀ i, ((p.stage E π decode positive).originalView fallback).marginal i=
        response i
          (gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i) := by
  rw [NativeResponse,(p.stage E π decode positive).noActZero_iff]

/-- The actual complete controlled-feedback operator. Its rows can be
arbitrary measurable record laws, so finite feedback alphabets and finite
quotient sufficiency are not imposed on the source's controlled experiment. -/
def completeFeedback {O Y : Type*} [Fintype O] [MeasurableSpace Y]
    (law : O → Measure Y) : (O → ℝ) →ₗ[ℝ] ({s : Set Y // MeasurableSet s} → ℝ) where
  toFun b s := ∑ o, b o*(law o).real s.val
  map_add' b c := by ext s; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r b := by ext s; simp [smul_eq_mul,Finset.mul_sum,mul_assoc]

section Controlled
variable {Y : Type*} [MeasurableSpace Y]
  (controls : (i : A) → C → Opponents (C := C) i →
    CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (protocols : (i : A) → C → Opponents (C := C) i →
    EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))
  (entering : (i : A) → C → Opponents (C := C) i → Measure X)
  [∀ i a s, IsProbabilityMeasure (entering i a s)]
  (feedback : OfferRecord A N n V Λ Unit → Y) (hm : Measurable feedback)

/-- Hidden-state and preparation averaging are performed on the complete
native controlled record kernel before any conjecture is compared. -/
def controlledFeedbackLaw (i : A) (a : C) (s : Opponents (C := C) i) :
    ProbabilityMeasure Y := by
  letI := Kernel.IsMarkovKernel.map ((protocols i a s).kernel (controls i a s)) hm
  exact ⟨(((protocols i a s).kernel (controls i a s)).map feedback) ∘ₘ entering i a s,
    inferInstance⟩

def controlledNativeFeedback (i : A) (a : C) :
    (Opponents (C := C) i → ℝ) →ₗ[ℝ] ({s : Set Y // MeasurableSet s} → ℝ) :=
  completeFeedback (fun s ↦
    (controlledFeedbackLaw controls protocols entering feedback hm i a s).val)

/-- Unitary self-confirmation requires one common conjecture per player;
optimality and every measurable complete controlled-feedback event are
tested for every played act. The operator is computed from the source's
controlled experiments, rather than a guessed feedback matrix. -/
def NativeUnitary (u : A → (A → C) → ℝ) : Prop :=
  let S := (p.stage E π decode positive).originalView fallback
  (p.stage E π decode positive).NoActZero ∧ ProductLaw S.joint S.marginal ∧
    ∃ belief : (i : A) → Opponents (C := C) i → ℝ,
      (∀ i, Probability (belief i)) ∧ ∀ i a, 0 < S.marginal i a →
        (∀ b, beliefPayoff u i (belief i) b ≤ beliefPayoff u i (belief i) a) ∧
        controlledNativeFeedback controls protocols entering feedback hm i a (belief i)=
          controlledNativeFeedback controls protocols entering feedback hm i a (S.opponents i)

omit [Nonempty C] in
/-- The unitary self-confirming label is exactly probability conjecture,
played-act optimality and membership in the complete feedback kernel
fiber. No correctness of unobserved beliefs or act-specific conjectures
is silently added. Product play and zero invalid mass remain separate. -/
theorem result_19_22_32_L641 (u : A → (A → C) → ℝ) :
    NativeUnitary E p π decode positive fallback controls protocols entering feedback hm u ↔
      let S := (p.stage E π decode positive).originalView fallback
      (p.stage E π decode positive).NoActZero ∧ ProductLaw S.joint S.marginal ∧
        ∃ belief : (i : A) → Opponents (C := C) i → ℝ,
          (∀ i, Probability (belief i)) ∧ ∀ i a, 0 < S.marginal i a →
            (∀ b, beliefPayoff u i (belief i) b ≤ beliefPayoff u i (belief i) a) ∧
            belief i-S.opponents i ∈ LinearMap.ker
              (controlledNativeFeedback controls protocols entering feedback hm i a) := by
  simp only [NativeUnitary,FiniteDecision.feedback_fiber]

end Controlled

omit [Nonempty C] in
theorem native_nash_support_iff (u : A → (A → C) → ℝ) :
    NativeNash E p π decode positive fallback u ↔
      let S := (p.stage E π decode positive).originalView fallback
      (p.stage E π decode positive).NoActZero ∧ ProductLaw S.joint S.marginal ∧
        ∀ i a, 0 < S.marginal i a → ∀ b,
          gamePayoff S.marginal u i b ≤ gamePayoff S.marginal u i a := by
  simp only [NativeNash,StageNash,NashTest]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    bestReply_support_iff _ _
      (((p.stage E π decode positive).originalView fallback).marginal_probability i)

omit [Nonempty C] in
/-- SM1.4 transfers the source's complete native maximizing-comparator
selection through calibrated contrasts against the actual free opponents.
Product play and the exact invalid-mass guard are still checked. -/
theorem result_19_61_5_L641 (u : A → (A → C) → ℝ) (learned : A → C → ℝ)
    (zero : (p.stage E π decode positive).NoActZero)
    (product : ProductLaw ((p.stage E π decode positive).originalView fallback).joint
      ((p.stage E π decode positive).originalView fallback).marginal)
    (selects : ∀ i a, 0 < ((p.stage E π decode positive).originalView fallback).marginal i a →
      ∀ b, learned i b ≤ learned i a)
    (contrasts : ∀ i a b, learned i a - learned i b =
      gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i a -
        gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i b) :
    NativeNash E p π decode positive fallback u ∧
      (NativeNash E p π decode positive fallback u ↔
        ∀ i a, 0 < ((p.stage E π decode positive).originalView fallback).marginal i a →
          ∀ b, gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i b ≤
            gamePayoff ((p.stage E π decode positive).originalView fallback).marginal u i a) := by
  constructor
  · refine ⟨zero,product,fun i ↦ ?_⟩
    exact bestReply_of_contrasts _ _ _
      (((p.stage E π decode positive).originalView fallback).marginal_probability i)
      (contrasts i) (selects i)
  · simpa [zero,product] using native_nash_support_iff E p π decode positive fallback u

end
end MindFormal.A640Standards
