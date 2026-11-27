import MindFormal.Run.A617Choice.Paired
import MindFormal.Chapters.Ch13.DescriptionWeightsAlgebra.Fields
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld DescriptionWeights
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {I : Type*} [Fintype I]
  {E : I → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : I → A} {H : I → ℝ≥0}

def PairConclusion (T : ∀ i, A595Finite.Template (E i) (a i) (H i))
    (preparation : Bool → I)
    (D : ∀ q, BinaryHeldRead (T (preparation q)).comparison) (slot : Bool → ℕ) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧
    1 - min 1 (∑ i, (T i).noise.failure) ≤ μ.real good ∧
    ∀ ω ∈ good, (∀ i, (T i).comparison.Certified ω) ∧
      ∀ q, ∃ t ∈ Icc 0 (H (preparation q) : ℝ),
        ((E (preparation q)).observed.records (H (preparation q)) ω
          (a (preparation q)) (D q).clock).val.val (slot q) = (t, Sum.inl ((D q).port 0))

/-- 16.12.21: port zero denotes S in the full pair and R' in the
reduced pair. The held positive target / requirement ratios are compared
after raising each winner's requirement and lowering its rival's by the
complete score error. Strict deadlines give the stated paired actual
native pattern. The full two - query bill is charged per preparation;
repeated questions can share one run without a reset or independence.
The representation, prior learned advantage, off - menu guards and carried
eligibility are primitive conditional calibrations, not inferred from
the questionnaire's payoffs. Ties are excluded by the strict tests. -/
@[clause "16.12" 21]
theorem result_16_12_21_L621 [Finite J]
    (T : ∀ i, A595Finite.Template (E i) (a i) (H i)) (preparation : Bool → I)
    (D : ∀ q, BinaryHeldRead (T (preparation q)).comparison) (slot : Bool → ℕ)
    (positive : ∀ q b, 0 < (D q).target ((D q).port b))
    (released : ∀ q ω, ω ∈ (T (preparation q)).parameters.stream →
      (E (preparation q)).observed.nativeRelease (H (preparation q)) ω
        (a (preparation q)) (D q).clock (slot q) = 0)
    (deadline : ∀ q, (D q).need ((D q).port 0) + (D q).error <
      held (D q).ν ((D q).target ((D q).port 0)) (H (preparation q)))
    (ratios : ∀ q,
      ((D q).need ((D q).port 0) + (D q).error) / (D q).target ((D q).port 0) <
      ((D q).need ((D q).port 1) - (D q).error) / (D q).target ((D q).port 1)) :
    PairConclusion T preparation D slot := by
  apply held_battery T preparation D slot released deadline
  intro q
  exact (div_lt_div_iff₀ (positive q 0) (positive q 1)).mp (ratios q)

/-- 16.12.23: the known bet is port zero in each Ellsberg query.
Equal positive targets and matched appetitive reads leave the aversive
bank difference gamma * Delta in its rival's requirement. Above twice the
complete moving score error and with a strict known - bet deadline, both
literal native races select the known bet. Every other output, original
innovation, both writers, actual release, pulse and causal return is
charged by the same F1 comparison. The adverse bank and format route are
stated learned calibrations; never having seen the urn supplies neither. -/
@[clause "16.12" 23]
theorem result_16_12_23_L621 [Finite J]
    (T : ∀ i, A595Finite.Template (E i) (a i) (H i)) (preparation : Bool → I)
    (D : ∀ q, BinaryHeldRead (T (preparation q)).comparison) (slot : Bool → ℕ)
    (γ Δ : Bool → ℝ) (hγ : ∀ q, 0 < γ q) (hΔ : ∀ q, 0 < Δ q)
    (positive : ∀ q, 0 < (D q).target ((D q).port 0))
    (targets : ∀ q, (D q).target ((D q).port 1) = (D q).target ((D q).port 0))
    (calibration : ∀ q, (D q).need ((D q).port 1) =
      (D q).need ((D q).port 0) + γ q * Δ q)
    (margin : ∀ q, 2 * (D q).error < γ q * Δ q)
    (released : ∀ q ω, ω ∈ (T (preparation q)).parameters.stream →
      (E (preparation q)).observed.nativeRelease (H (preparation q)) ω
        (a (preparation q)) (D q).clock (slot q) = 0)
    (deadline : ∀ q, (D q).need ((D q).port 0) + (D q).error <
      held (D q).ν ((D q).target ((D q).port 0)) (H (preparation q))) :
    PairConclusion T preparation D slot ∧
    ∀ q, (D q).need ((D q).port 0) < (D q).need ((D q).port 1) := by
  constructor
  · apply held_battery T preparation D slot released deadline
    intro q
    rw [targets q]
    apply mul_lt_mul_of_pos_right _ (positive q)
    rw [calibration q]
    linarith [margin q]
  · intro q
    rw [calibration q]
    exact lt_add_of_pos_right _ (mul_pos (hγ q) (hΔ q))

def linearAllaisGap {σ : ℝ} (F : Field (Fin 3) σ) (g : ℝ) : ℝ :=
  100 * F.weight 1 g 0 - 2400 * F.weight 1 g 1

theorem linearAllaisGap_eq {σ χ g : ℝ} (F : Field (Fin 3) σ)
    (support₀ : F.z 0 = 33 * χ / 100) (support₁ : F.z 1 = χ / 100)
    (active₀ : 0 ≤ F.z 0 / F.total - g) (active₁ : 0 ≤ F.z 1 / F.total - g) :
    linearAllaisGap F g = 9 * χ / F.total + 2300 * g := by
  unfold linearAllaisGap
  rw [Field.weight_eq, Field.weight_eq,
    DescriptionWeightsAlgebra.read_active active₀,
    DescriptionWeightsAlgebra.read_active active₁, support₀, support₁]
  ring

/-- 16.12.22: common outside loading alone cannot reverse this calibrated
linear - money Allais forecast. The two differing state contrasts are 100
and -2400 with proportional supports .33 * chi and .01 * chi. On the stated
active branches their complete - pool gap is 9 * chi / P + 2300 * g, strictly
positive before and after any changed outside load. All remaining
supports and the positive floor stay in P. This is a forecast obstruction,
not a claim that a global forecast controls an arbitrary local O. -/
@[clause "16.12" 22]
theorem result_16_12_22_L621 {σ χ g : ℝ} (F G : Field (Fin 3) σ)
    (hσ : 0 < σ) (hχ : 0 < χ) (hg : 0 < g)
    (support : ∀ K ∈ ({F, G} : Set (Field (Fin 3) σ)),
      K.z 0 = 33 * χ / 100 ∧ K.z 1 = χ / 100)
    (active : ∀ K ∈ ({F, G} : Set (Field (Fin 3) σ)),
      0 ≤ K.z 0 / K.total - g ∧ 0 ≤ K.z 1 / K.total - g) :
    linearAllaisGap F g = 9 * χ / F.total + 2300 * g ∧
    linearAllaisGap G g = 9 * χ / G.total + 2300 * g ∧
    0 < linearAllaisGap F g ∧ 0 < linearAllaisGap G g := by
  have hf := linearAllaisGap_eq F (support F (by simp)).1
    (support F (by simp)).2 (active F (by simp)).1 (active F (by simp)).2
  have hh := linearAllaisGap_eq G (support G (by simp)).1
    (support G (by simp)).2 (active G (by simp)).1 (active G (by simp)).2
  have hF := F.total_pos hσ
  have hG := G.total_pos hσ
  refine ⟨hf, hh, ?_, ?_⟩
  · rw [hf]
    positivity
  · rw [hh]
    positivity

end
end MindFormal.A617Choice
