import MindFormal.Example.A695LearningValue.LargeNoiseBudget
import MindFormal.Example.A695LearningValue.LargeTail

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def pairAmplitudeLimit (H : ℝ≥0) (δ : ℝ) : ℝ :=
  min (smallAmplitude 0 Neutral.pairStart H δ) (smallAmplitude 1 Neutral.pairStart H δ)

theorem pairAmplitudeLimit_pos (H : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    0 < pairAmplitudeLimit H δ := lt_min (smallAmplitude_pos _ _ _ hδ)
  (smallAmplitude_pos _ _ _ hδ)

variable {Ω : Type*} [MeasurableSpace Ω]

def actualBank (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (ω : Ω) (i : Fin 2) : ℝ :=
  mindValue ((actual eps heps winner Neutral.pairStart G hG ω).state H) i 0 ()

theorem state_value_error (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (ω : Ω) (i : Fin 2) {δ : ℝ}
    (hh : ‖(actual eps heps winner Neutral.pairStart G hG ω).state H -
      (R 1 winner Neutral.pairStart).state H‖ < δ) :
    |actualBank eps heps winner G hG H ω i-v 1 winner Neutral.pairStart i H| < δ :=
  (norm_le_pi_norm
    ((actual eps heps winner Neutral.pairStart G hG ω).state H -
      (R 1 winner Neutral.pairStart).state H) (.inr (.inr (.inl (i,0,()))))).trans_lt hh

/-- Both events use the same ground and the same positive amplitude.
A finite union bound pays each branch once. Its conclusion is at H. -/
theorem finite_pair (eps : ℝ) (heps : 0 < eps) (H : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 2 / 25) (hH : settledAt ≤ H)
    (htail : δ + tailError 1 0 Neutral.pairStart H < 1 / 10)
    (hsmall : eps ≤ pairAmplitudeLimit H δ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-2*Neutral.finiteFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (noiseData eps heps 0 Neutral.pairStart G hG).Good ω ∧
        (noiseData eps heps 1 Neutral.pairStart G hG).Good ω ∧
        (actual eps heps 0 Neutral.pairStart G hG ω).input =
          (actual eps heps 1 Neutral.pairStart G hG ω).input ∧
        ∀ i : Fin 2,
          |actualBank eps heps 0 G hG H ω i-limitBank 1 0 1 Neutral.pairStart i| < 1/10 ∧
          |actualBank eps heps 1 G hG H ω i-limitBank 1 1 0 Neutral.pairStart i| < 1/10 ∧
          47/10 < |actualBank eps heps 0 G hG H ω i-actualBank eps heps 1 G hG H ω i| := by
  let : IsProbabilityMeasure G.μ := G.probability
  have ha : (Neutral.pairStart:ℝ) ≤ 1 := Neutral.pairStart_bound.trans (by norm_num)
  have hz1 : Neutral.pairStart=0 → (1:Fin 2)=0 :=
    fun hz ↦ False.elim ((ne_of_gt Neutral.pairStart_pos) hz)
  obtain ⟨g0,hm0,hp0,h0⟩ := finite_event eps heps 0 Neutral.pairStart H ha
    (fun _ ↦ rfl) G hG hδ hδsmall (hsmall.trans (min_le_left _ _))
  obtain ⟨g1,hm1,hp1,h1⟩ := finite_event eps heps 1 Neutral.pairStart H ha hz1 G hG
    hδ hδsmall (hsmall.trans (min_le_right _ _))
  refine ⟨g0 ∩ g1,hm0.inter hm1,?_,?_⟩
  · have hh := measureReal_union_add_inter (μ := G.μ) (s := g0) hm1
    have hb : G.μ.real (g0 ∪ g1) ≤ 1 := measureReal_le_one
    linarith
  intro ω hω
  have hA := h0 ω hω.1
  have hB := h1 ω hω.2
  refine ⟨hA.1,hB.1,?_,?_⟩
  · funext t
    rw [actual_input eps heps 0 Neutral.pairStart G hG ω hA.1,
      actual_input eps heps 1 Neutral.pairStart G hG ω hB.1]
  intro i
  have he0 := state_value_error eps heps 0 G hG H ω i (hA.2.1 H ⟨H.coe_nonneg,le_rfl⟩)
  have he1 := state_value_error eps heps 1 G hG H ω i (hB.2.1 H ⟨H.coe_nonneg,le_rfl⟩)
  have ht0 := value_error 1 0 1 Neutral.pairStart ha (by decide) hH i
  have ht1 := value_error 1 1 0 Neutral.pairStart ha (by decide) hH i
  rw [swapped_tail 1 Neutral.pairStart ha Neutral.pairStart_pos] at ht1
  have hv0 : |actualBank eps heps 0 G hG H ω i-limitBank 1 0 1 Neutral.pairStart i| <
      1/10 := by
    have hh := abs_sub_le (actualBank eps heps 0 G hG H ω i)
      (v 1 0 Neutral.pairStart i H) (limitBank 1 0 1 Neutral.pairStart i)
    rw [ht0] at hh
    linarith
  have hv1 : |actualBank eps heps 1 G hG H ω i-limitBank 1 1 0 Neutral.pairStart i| <
      1/10 := by
    have hh := abs_sub_le (actualBank eps heps 1 G hG H ω i)
      (v 1 1 Neutral.pairStart i H) (limitBank 1 1 0 Neutral.pairStart i)
    rw [ht1] at hh
    linarith
  refine ⟨hv0,hv1,?_⟩
  have hg := pair_limit_gap 1 i
  have htri0 := abs_sub_le (limitBank 1 0 1 Neutral.pairStart i)
    (actualBank eps heps 0 G hG H ω i) (limitBank 1 1 0 Neutral.pairStart i)
  have htri1 := abs_sub_le (actualBank eps heps 0 G hG H ω i)
    (actualBank eps heps 1 G hG H ω i) (limitBank 1 1 0 Neutral.pairStart i)
  rw [hg,abs_sub_comm (limitBank 1 0 1 Neutral.pairStart i)] at htri0
  linarith [(largeDelta_bounds 1).1]

end
end MindFormal.A695LearningValue.Large
