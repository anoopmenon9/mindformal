import MindFormal.Example.ChanceControls.Replies
set_option linter.style.header false

/-! PC1.9 from actual response laws, averaged over the common uniform
finite side/order/payment plan and the twenty critical repetitions. The
population measures below vary preparation, not the supplied gamble data. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

def responseLaw (z : Preparation) (q : Fin 3) (i : Fin 2) : ℝ :=
  (∑ r : Sample, G.μ.real (reply G hG z r.1 (occurrence r.1 q r.2) i)) /
    (Fintype.card Sample : ℝ)

theorem responseLaw_lower (z : Preparation) (q : Fin 3) (i : Fin 2) {a : ℝ}
    (ha : ∀ r : Sample, a ≤ G.μ.real (reply G hG z r.1 (occurrence r.1 q r.2) i)) :
    a ≤ responseLaw G hG z q i := by
  have hc : (0 : ℝ) < Fintype.card Sample := Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ hc).mpr
  calc
    _ = ∑ _ : Sample, a := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun r _ ↦ ha r

theorem responseLaw_upper (z : Preparation) (q : Fin 3) (i : Fin 2) {a : ℝ}
    (ha : ∀ r : Sample, G.μ.real (reply G hG z r.1 (occurrence r.1 q r.2) i) ≤ a) :
    responseLaw G hG z q i ≤ a := by
  have hc : (0 : ℝ) < Fintype.card Sample := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _ : Sample, a := Finset.sum_le_sum fun r _ ↦ ha r
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem classified_laws :
    (∀ z : Preparation, z ≠ 3 → ∀ q : Fin 3,
      99/100 ≤ responseLaw G hG z q (Arithmetic.controlWinner (control z) q)) ∧
    (∀ q : Fin 3, 99/100 ≤ responseLaw G hG 3 q 0) ∧
    responseLaw G hG 1 2 1 ≤ 1/100 ∧ responseLaw G hG 3 2 1 ≤ 1/100 := by
  let := G.probability
  obtain ⟨good,hgood,hmass,hpath⟩ := common_event G hG
  have hhigh (z : Preparation) (hz : z ≠ 3) (q : Fin 3) (r : Sample) :
      good ⊆ reply G hG z r.1 (occurrence r.1 q r.2)
        (Arithmetic.controlWinner (control z) q) :=
    fun ω hω ↦ good_reply G hG z hz r.1 _ q (occurrence_pair _ _ _) (hpath ω hω z r.1)
  have hscalar (q : Fin 3) (r : Sample) :
      good ⊆ reply G hG 3 r.1 (occurrence r.1 q r.2) 0 :=
    fun ω hω ↦ scalar_good_reply G hG r.1 _ q (occurrence_pair _ _ _) (hpath ω hω 3 r.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz q
    apply responseLaw_lower
    intro r
    exact hmass.le.trans (measureReal_mono (hhigh z hz q r))
  · intro q
    apply responseLaw_lower
    intro r
    exact hmass.le.trans (measureReal_mono (hscalar q r))
  · apply responseLaw_upper
    intro r
    have hhi : good ⊆ reply G hG 1 r.1 (occurrence r.1 2 r.2) 0 := by
      simpa [control, Arithmetic.controlWinner] using hhigh 1 (by decide) 2 r
    have hdis := reply_disjoint G hG 1 r.1 (occurrence r.1 2 r.2)
      (i := 0) (l := 1) (by decide)
    have hsub : reply G hG 1 r.1 (occurrence r.1 2 r.2) 1 ⊆ goodᶜ := by
      intro ω hω hg
      exact disjoint_left.mp hdis (hhi hg) hω
    have hm := measureReal_mono (μ := G.μ) hsub
    rw [measureReal_compl hgood] at hm
    rw [probReal_univ] at hm
    linarith
  · apply responseLaw_upper
    intro r
    have hdis := reply_disjoint G hG 3 r.1 (occurrence r.1 2 r.2)
      (i := 0) (l := 1) (by decide)
    have hsub : reply G hG 3 r.1 (occurrence r.1 2 r.2) 1 ⊆ goodᶜ := by
      intro ω hω hg
      exact disjoint_left.mp hdis (hscalar 2 r hg) hω
    have hm := measureReal_mono (μ := G.μ) hsub
    rw [measureReal_compl hgood] at hm
    rw [probReal_univ] at hm
    linarith

def q_AC (z : Preparation) : ℝ := responseLaw G hG z 0 0
def q_CE (z : Preparation) : ℝ := responseLaw G hG z 1 0
def q_EA (z : Preparation) : ℝ := responseLaw G hG z 2 1
def cyclicMajority (z : Preparation) : Prop :=
  1/2 < q_AC G hG z ∧ 1/2 < q_CE G hG z ∧ 1/2 < q_EA G hG z
def cyclicIndicator (z : Preparation) : ℝ := if cyclicMajority G hG z then 1 else 0
def populationFraction (μ : Measure Preparation) : ℝ := ∫ z, cyclicIndicator G hG z ∂μ

theorem classified_controls : cyclicMajority G hG 0 ∧ ¬ cyclicMajority G hG 1 ∧
    cyclicMajority G hG 2 ∧ ¬ cyclicMajority G hG 3 := by
  obtain ⟨h,h3,h1e,h3e⟩ := classified_laws G hG
  have h0a := h 0 (by decide) 0
  have h0c := h 0 (by decide) 1
  have h0e := h 0 (by decide) 2
  have h2a := h 2 (by decide) 0
  have h2c := h 2 (by decide) 1
  have h2e := h 2 (by decide) 2
  norm_num [control, Arithmetic.controlWinner, Arithmetic.winner] at h0a h0c h0e h2a h2c h2e
  dsimp only [cyclicMajority, q_AC, q_CE, q_EA]
  refine ⟨⟨by linarith,by linarith,by linarith⟩,?_,
    ⟨by linarith,by linarith,by linarith⟩,?_⟩
  · intro hc
    linarith [hc.2.2]
  · intro hc
    linarith [hc.2.2]

theorem cyclicIndicator_measurable : Measurable (cyclicIndicator G hG) :=
  measurable_of_countable _

theorem population_integral (μ : Measure Preparation) :
    populationFraction G hG μ = μ.real {z | cyclicMajority G hG z} := by
  have hs : MeasurableSet {z | cyclicMajority G hG z} := Set.to_countable _ |>.measurableSet
  change (∫ z, (if cyclicMajority G hG z then (1 : ℝ) else 0) ∂μ) = _
  have he : (fun z ↦ if cyclicMajority G hG z then (1 : ℝ) else 0) =
      {z | cyclicMajority G hG z}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [he, integral_indicator hs, integral_const]
  simp [Measure.real]

theorem different_preparation_fractions :
    populationFraction G hG (Measure.dirac (0 : Preparation)) = 1 ∧
    populationFraction G hG (Measure.dirac (1 : Preparation)) = 0 := by
  have hc := classified_controls G hG
  simp [populationFraction, integral_dirac, cyclicIndicator, hc.1, hc.2.1]

theorem same_presentations (p : Plan) :
    presentation 0 p = presentation 1 p ∧ presentation 2 p = presentation 3 p := by
  constructor <;> rfl

end
end MindFormal.ChanceControls.Native
