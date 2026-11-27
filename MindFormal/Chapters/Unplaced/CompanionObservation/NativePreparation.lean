import MindTag
import MindFormal.Example.CompanionObservation.Aperture

set_option linter.style.header false

namespace MindFormal.CompanionObservation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared two-point initial law mixes full admitted native runs,
independently of all original Brownian paths. Its success read is the
actual time-zero V search with bar one. -/
@[clause "11.5" 1]
theorem result_11_5_1 (G : EquationGround Ω Preparation.Coord)
    (hG : CompletedEquationGround G) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    InstanceAdmission (Preparation.mind 1) ∧
    (∀ high,
      (Preparation.experiment 1 high G hG).data.toPhysicalBrownianData.EvaluatedCompleteRun) ∧
    IsProbabilityMeasure ((preparationCoin ε).prod G.μ) ∧
    ((preparationCoin ε).prod G.μ).map (fun p : Bool × Ω ↦ Preparation.initial p.1) =
      (preparationCoin ε).map Preparation.initial ∧
    IndepFun (fun p : Bool × Ω ↦ p.1)
      (fun p : Bool × Ω ↦ fun j t ↦ G.brownian j t p.2)
      ((preparationCoin ε).prod G.μ) ∧
    (∀ p, Preparation.reading G hG p = if p.1 then 2 else 0) ∧
    ((preparationCoin ε).prod G.μ).real {p | Preparation.reading G hG p = 2} = ε ∧
    ((preparationCoin ε).prod G.μ).real
      {p | Preparation.verdict 1 G hG p = some (0, 0)} = ε := by
  exact ⟨Preparation.admission 1, fun high ↦ Preparation.complete 1 high G hG,
    (Preparation.rare_native_verdict G hG hε).1, Preparation.initial_law G ε,
    Preparation.initial_sources_independent G hε, Preparation.reading_eq G hG,
    Preparation.reading_high_probability G hG hε.1,
    (Preparation.rare_native_verdict G hG hε).2.2.1⟩

/-- The maximum reading two is bounded above everywhere and attained
on a set of positive probability. Its margin stays one as V success tends
arbitrarily close to zero. This is the declared time-zero instrument. -/
@[clause "11.5" 2]
theorem result_11_5_2 (G : EquationGround Ω Preparation.Coord)
    (hG : CompletedEquationGround G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) δ ∧ ε ≤ 1 ∧
      IsProbabilityMeasure ((preparationCoin ε).prod G.μ) ∧
      (∀ p, Preparation.reading G hG p ≤ 2) ∧
      ((preparationCoin ε).prod G.μ).real {p | Preparation.reading G hG p = 2} = ε ∧
      ((preparationCoin ε).prod G.μ).real
        {p | Preparation.verdict 1 G hG p = some (0, 0)} = ε ∧ (2 : ℝ) - 1 = 1 := by
  let ε := min (δ / 2) (1 / 2)
  have hp : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr := result_11_5_1 G hG ⟨hp.le, hε1⟩
  rcases hr with ⟨_, _, hprob, _, _, _, hread, hverdict⟩
  refine ⟨ε, ⟨hp, hεδ⟩, hε1, hprob, ?_, hread, hverdict, by norm_num⟩
  intro p
  rw [Preparation.reading_eq]
  cases p.1 <;> norm_num

/-- The passive native V verdict is identical for two admitted minds.
The expressly allowed initial activity preparation two distinguishes their
opportunities, without setting an internal coordinate during either run. -/
@[clause "11.2" 2]
theorem result_11_2_2 (G : EquationGround Ω Preparation.Coord)
    (hG : CompletedEquationGround G) :
    InstanceAdmission (Preparation.mind 1) ∧ InstanceAdmission (Preparation.mind 3) ∧
    G.μ.map (fun ω ↦ (Preparation.verdict 1 G hG (false, ω)).isSome) =
      G.μ.map (fun ω ↦ (Preparation.verdict 3 G hG (false, ω)).isSome) ∧
    G.μ.map (fun ω ↦ (Preparation.verdict 1 G hG (true, ω)).isSome) ≠
      G.μ.map (fun ω ↦ (Preparation.verdict 3 G hG (true, ω)).isSome) := by
  have := G.probability
  have hp := Preparation.passive_and_prepared G hG
  refine ⟨Preparation.admission 1, Preparation.admission 3, ?_, ?_⟩
  · apply congrArg (fun f : Ω → Bool ↦ G.μ.map f)
    exact funext (fun ω ↦ congrArg Option.isSome (hp.1 ω))
  · have h1 : (fun ω ↦ (Preparation.verdict 1 G hG (true, ω)).isSome) =
        (fun _ : Ω ↦ true) := funext (fun ω ↦ by rw [(hp.2 ω).1]; rfl)
    have h3 : (fun ω ↦ (Preparation.verdict 3 G hG (true, ω)).isSome) =
        (fun _ : Ω ↦ false) := funext (fun ω ↦ by rw [(hp.2 ω).2]; rfl)
    rw [h1, h3]
    intro he
    have ht := congrArg (fun μ : Measure Bool ↦ μ {true}) he
    simp at ht

/-- Sensed erasure is a legal D=q/κ=0 comparison of the full held
I/II/III/D4 field. D11 erases nonsensed coordinates before that field. -/
@[clause "07.3" 2]
theorem result_07_3_2 :
    (∀ S, InstanceAdmission (Aperture.mind S)) ∧
    (∀ S (raw : Fin 1 → ℝ) i, i ∉ S → Aperture.received S raw i = 0) ∧
    (∀ S (raw raw' q : Fin 1 → ℝ) (s : MindState (Fin 1) 1 Unit Unit),
      assembledDrift (Aperture.mind S).drift (Aperture.received S raw) q s =
        assembledDrift (Aperture.mind S).drift (Aperture.received S raw') q s) ∧
    ((Aperture.mind Finset.univ).sensed = Finset.univ ∧
      (Aperture.mind Finset.univ).drive 0 0 0 = (Aperture.mind Finset.univ).drive 1 0 0) :=
  ⟨Aperture.admission, Aperture.off_sensed, Aperture.held_drift, rfl, rfl⟩

/-- At the printed held comparison, equal drifts do not even give equal
laws of the original innovations. The admitted loading depends on raw sensed
input; its two relation variances are four and nine per unit time. -/
@[clause "07.3" 3]
theorem result_07_3_3 (G : EquationGround Ω Aperture.Coord) (t : ℝ≥0) (ht : 0 < t) :
    InstanceAdmission (Aperture.mind Finset.univ) ∧
    (∀ (q : Fin 1 → ℝ) (s : MindState (Fin 1) 1 Unit Unit),
      assembledDrift (Aperture.mind Finset.univ).drift
        (Aperture.received Finset.univ 0) q s =
      assembledDrift (Aperture.mind Finset.univ).drift
        (Aperture.received Finset.univ (fun _ ↦ Real.pi / 2)) q s) ∧
    G.μ.map (Aperture.heldInnovation G 0 t) ≠
      G.μ.map (Aperture.heldInnovation G (fun _ ↦ Real.pi / 2) t) :=
  ⟨Aperture.admission _, fun q s ↦ Aperture.held_drift _ _ _ q s,
    Aperture.held_innovation_laws_ne G t ht⟩

end
end MindFormal.CompanionObservation
