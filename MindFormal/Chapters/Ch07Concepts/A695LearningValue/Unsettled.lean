import MindFormal.Example.A695LearningValue.CrossResponse
import MindFormal.Chapters.Ch08.EnteringNullContrast
import MindFormal.Run.A630TwoRaces.Variation
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem contrast_increment_law {N : ℕ}
    (G : EquationGround Ω (EnteringNullContrast.CoordN N)) (i : Fin N)
    (ap am : ℝ) (u v : ℝ≥0) :
    HasLaw (fun ω ↦ EnteringNullContrast.innovation G i ap am v ω -
      EnteringNullContrast.innovation G i ap am u ω)
      (gaussianReal 0 (NNReal.mk (ap ^ 2) (sq_nonneg ap) * nndist (v : ℝ) (u : ℝ) +
        NNReal.mk ((-am) ^ 2) (sq_nonneg (-am)) * nndist (v : ℝ) (u : ℝ))) G.μ := by
  have hp := (G.isBrownian (.inr (.inr (.inl (i, 0, ()))))).hasLaw_sub v u
  have hm := (G.isBrownian (.inr (.inr (.inl (i, 1, ()))))).hasLaw_sub v u
  have hi := (G.joint_independent.indepFun (show
    (Sum.inr (Sum.inr (Sum.inl (i, 0, ()))) : EnteringNullContrast.CoordN N) ≠
      .inr (.inr (.inl (i, 1, ()))) by simp)).comp
        (show Measurable (fun f : ℝ≥0 → ℝ ↦ f v - f u) by fun_prop)
        (show Measurable (fun f : ℝ≥0 → ℝ ↦ f v - f u) by fun_prop)
  have hl := gaussianReal_add_gaussianReal_of_indepFun
    (hi.comp (show Measurable (fun x : ℝ ↦ ap * x) by fun_prop)
      (show Measurable (fun x : ℝ ↦ -am * x) by fun_prop))
    (gaussianReal_const_mul hp ap) (gaussianReal_const_mul hm (-am))
  have hf : HasLaw (fun ω ↦
      ap * (G.brownian (.inr (.inr (.inl (i, 0, ())))) v ω -
        G.brownian (.inr (.inr (.inl (i, 0, ())))) u ω) -
      am * (G.brownian (.inr (.inr (.inl (i, 1, ())))) v ω -
        G.brownian (.inr (.inr (.inl (i, 1, ())))) u ω))
      (gaussianReal 0 (NNReal.mk (ap ^ 2) (sq_nonneg ap) * nndist (v : ℝ) (u : ℝ) +
        NNReal.mk ((-am) ^ 2) (sq_nonneg (-am)) * nndist (v : ℝ) (u : ℝ))) G.μ := by
    refine ⟨(hp.aemeasurable.const_mul ap).sub (hm.aemeasurable.const_mul am), ?_⟩
    convert hl using 2 <;> first | rfl | (simp only [Function.comp_def, Pi.add_def,
      mul_zero, add_zero, neg_mul, sub_eq_add_neg])
  apply hf.congr
  exact .of_forall fun ω ↦ by dsimp [EnteringNullContrast.innovation]; ring

/-- The contrast is nonconstant on every interval of the actual experiment.
The countable rational reduction permits intervals chosen from the path. -/
theorem cross_no_flat_interval
    (G : EquationGround Ω CrossResponse.Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 3 2 Unit Unit) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    let E := CrossResponse.experiment G hG X hε θ
    ∀ᵐ ω ∂G.μ, ∀ u v : ℝ≥0, u < v →
      ¬∀ t ∈ Icc u v, (EnteringNullContrast.historyOf E ω).state t =
        (EnteringNullContrast.historyOf E ω).state u := by
  dsimp only
  let E := CrossResponse.experiment G hG X hε θ
  have heq : ∀ z, E.mind.response z 0 = E.mind.response z 1 := by
    intro z
    rw [show E.mind = CrossResponse.mind ε θ from rfl,
      CrossResponse.response, CrossResponse.response]
  have hrows : ∀ i b j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then (if b = 0 then ε else ε) else 0 := by
    simpa only [E, CrossResponse.experiment, ite_self] using CrossResponse.value_rows ε θ
  have hn := EnteringNullContrast.weighted_native_identity E ε ε heq hrows
  have hne (u v : ℝ≥0) (huv : u < v) : ∀ᵐ ω ∂G.μ,
      EnteringNullContrast.innovation G 0 (ε/E.mind.η 0) (ε/E.mind.η 1) v ω ≠
        EnteringNullContrast.innovation G 0 (ε/E.mind.η 0) (ε/E.mind.η 1) u ω := by
    have hη : 0 < E.mind.η 0 := E.admission.learning_positive 0
    have hvar : 0 <
        NNReal.mk ((ε/E.mind.η 0) ^ 2) (sq_nonneg (ε/E.mind.η 0)) *
          nndist (v : ℝ) (u : ℝ) +
        NNReal.mk ((-(ε/E.mind.η 1)) ^ 2) (sq_nonneg (-(ε/E.mind.η 1))) *
          nndist (v : ℝ) (u : ℝ) := by
      exact add_pos_of_pos_of_nonneg
        (mul_pos (by exact sq_pos_of_pos (div_pos hε hη))
          (by exact_mod_cast dist_pos.mpr (show (v : ℝ) ≠ u by exact_mod_cast huv.ne'))) (by positivity)
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hvar.ne'
    have hl := contrast_increment_law G 0 (ε/E.mind.η 0) (ε/E.mind.η 1) u v
    have hz : G.μ {ω | EnteringNullContrast.innovation G 0 (ε/E.mind.η 0)
        (ε/E.mind.η 1) v ω - EnteringNullContrast.innovation G 0 (ε/E.mind.η 0)
          (ε/E.mind.η 1) u ω = 0} = 0 := by
      simpa only [ofPred_eq_eq_singleton, measure_singleton] using
        hl.measure_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)
    have ha : ∀ᵐ ω ∂G.μ, ¬(EnteringNullContrast.innovation G 0 (ε/E.mind.η 0)
        (ε/E.mind.η 1) v ω - EnteringNullContrast.innovation G 0 (ε/E.mind.η 0)
          (ε/E.mind.η 1) u ω = 0) := by
      simpa only [ae_iff, not_not] using hz
    filter_upwards [ha] with ω hω
    simpa only [sub_ne_zero] using hω
  have hr (p q : ℚ) : ∀ᵐ ω ∂G.μ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal →
      ¬∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
        (EnteringNullContrast.historyOf E ω).state t =
          (EnteringNullContrast.historyOf E ω).state (p : ℝ).toNNReal := by
    by_cases hpq : (p : ℝ).toNNReal < (q : ℝ).toNNReal
    · filter_upwards [hn, hne _ _ hpq] with ω hn hne _ hc
      have hp := hn (p : ℝ).toNNReal (p : ℝ).toNNReal.coe_nonneg 0
      have hq := hn (q : ℝ).toNNReal (q : ℝ).toNNReal.coe_nonneg 0
      rw [Real.toNNReal_coe] at hp hq
      change _ = _ + EnteringNullContrast.innovation G 0 _ _ _ ω at hp hq
      rw [hc _ ⟨hpq.le, le_rfl⟩] at hq
      exact hne (by linarith)
    · exact .of_forall fun _ h ↦ (hpq h).elim
  filter_upwards [ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hr p q]
    with ω hr u v huv hc
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn (show (u : ℝ) < v from huv)
  obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
  have hp : 0 ≤ (p : ℝ) := u.coe_nonneg.trans hup.le
  have hq : 0 ≤ (q : ℝ) := hp.trans hpq.le
  have hup' : u ≤ (p : ℝ).toNNReal := by
    change (u : ℝ) ≤ ((p : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp] using hup.le
  have hpq' : (p : ℝ).toNNReal < (q : ℝ).toNNReal := by
    change ((p : ℝ).toNNReal : ℝ) < ((q : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using hpq
  have hqv' : (q : ℝ).toNNReal ≤ v := by
    change ((q : ℝ).toNNReal : ℝ) ≤ (v : ℝ)
    simpa only [Real.coe_toNNReal _ hq] using hqv.le
  apply hr p q hpq'
  intro t ht
  exact (hc t ⟨hup'.trans ht.1, ht.2.trans hqv'⟩).trans
    (hc _ ⟨hup', hpq'.le.trans hqv'⟩).symm

/-- The moving cross-element subclass in CC9.11, on its actual native
world and original independent positive rows, for every entering law.
There is no moment premise on the entering whole state. -/
@[clause "10.17" 11]
theorem result_10_17_11_L698
    (G : EquationGround Ω CrossResponse.Coord) (hG : CompletedEquationGround G)
    (X : EquationStart G 3 2 Unit Unit) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    let E := CrossResponse.experiment G hG X hε θ
    (∀ z b, E.mind.response z b = z 0 + z 1) ∧
    (E.mind.η 0 = 1 ∧ E.mind.η 1 = 2) ∧
    (∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 3,
      EnteringNullContrast.projectionOf E i ((EnteringNullContrast.historyOf E ω).state t) =
        EnteringNullContrast.projectionOf E i (X.state ω).val +
          EnteringNullContrast.innovation G i
            (ε / E.mind.η 0) (ε / E.mind.η 1) t.toNNReal ω) ∧
    (∀ i t, HasLaw (EnteringNullContrast.innovation G i
        (ε / E.mind.η 0) (ε / E.mind.η 1) t)
      (gaussianReal 0 ((t : ℝ) *
        (ε ^ 2 / E.mind.η 0 ^ 2 + ε ^ 2 / E.mind.η 1 ^ 2)).toNNReal) G.μ ∧
      Var[EnteringNullContrast.innovation G i
        (ε / E.mind.η 0) (ε / E.mind.η 1) t; G.μ] =
        (t : ℝ) * (ε ^ 2 / E.mind.η 0 ^ 2 + ε ^ 2 / E.mind.η 1 ^ 2) ∧
      (0 < t → 0 < (t : ℝ) *
        (ε ^ 2 / E.mind.η 0 ^ 2 + ε ^ 2 / E.mind.η 1 ^ 2))) ∧
    (∀ i t, IndepFun (fun ω ↦ EnteringNullContrast.projectionOf E i (X.state ω).val)
      (EnteringNullContrast.innovation G i
        (ε / E.mind.η 0) (ε / E.mind.η 1) t) G.μ) ∧
    (∀ t : ℝ≥0, 0 < t → ¬IdentDistrib (fun ω ↦ (X.state ω).val)
      (fun ω ↦ (EnteringNullContrast.historyOf E ω).state t) G.μ G.μ) ∧
    (∀ᵐ ω ∂G.μ, ∀ u v : ℝ≥0, u < v →
      ¬∀ t ∈ Icc u v, (EnteringNullContrast.historyOf E ω).state t =
        (EnteringNullContrast.historyOf E ω).state u) := by
  dsimp only
  let E := CrossResponse.experiment G hG X hε θ
  have heq : ∀ z, E.mind.response z 0 = E.mind.response z 1 := by
    intro z
    rw [show E.mind = CrossResponse.mind ε θ from rfl,
      CrossResponse.response, CrossResponse.response]
  have hrows : ∀ i b j, E.constant.matrix (.inr (.inr (.inl (i, b, ())))) j =
      if j = .inr (.inr (.inl (i, b, ()))) then (if b = 0 then ε else ε) else 0 := by
    simpa only [E, CrossResponse.experiment, ite_self] using CrossResponse.value_rows ε θ
  obtain ⟨hn, hl, hi, hs⟩ :=
    EnteringNullContrast.weighted_contrast_result E 0 ε ε ⟨hε, hε⟩ heq hrows
  exact ⟨CrossResponse.response ε θ, CrossResponse.rates ε θ, hn, hl, hi, hs,
    cross_no_flat_interval G hG X hε θ⟩

end
end MindFormal.A695LearningValue
