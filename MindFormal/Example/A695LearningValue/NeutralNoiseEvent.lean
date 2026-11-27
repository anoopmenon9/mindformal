import MindFormal.Example.A695LearningValue.NeutralNoiseControl

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Neutral
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def finiteFailure : ℝ := 20*Real.exp (-25)

theorem finiteFailure_small : finiteFailure < 1 / 4 := by
  have hh := Real.add_one_le_exp (25/2 : ℝ)
  have he : 80 < Real.exp (25 : ℝ) := by
    rw [show (25 : ℝ)=25/2+25/2 by ring,Real.exp_add]
    nlinarith [sq_nonneg (Real.exp (25/2)-27/2)]
  unfold finiteFailure
  rw [Real.exp_neg]
  change 20/Real.exp (25 : ℝ) < 1/4
  rw [div_lt_iff₀ (Real.exp_pos _)]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem finite_event (eps : ℝ) (heps : 0 < eps) (winner : Fin 2) (a : ℝ≥0)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (hzero : a = 0 → winner = 0) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : eps ≤ smallAmplitude winner a δ) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-finiteFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) 2,
        ‖(actual eps heps winner a G hG ω).state t-(R 1 winner a).state t‖ < δ := by
  let S := noiseData eps heps winner a G hG
  let : IsProbabilityMeasure S.μ := G.probability
  let P := finiteControl eps heps winner a G hG hzero δ hδ hsmall
  have hfail : P.failure = finiteFailure := by
    change min 1 (0+sourceExcursionFailure (2 : ℝ≥0) (fun _ : Coord ↦ 10)) = finiteFailure
    have he : sourceExcursionFailure (2 : ℝ≥0) (fun _ : Coord ↦ 10) = finiteFailure := by
      norm_num [sourceExcursionFailure,Coord,CoordinateIndex,finiteFailure]
      ring
    rw [he,zero_add,min_eq_right (finiteFailure_small.le.trans (by norm_num))]
  obtain ⟨good,hgm,hmass,hgood,_⟩ := physical_learning_event S
    (fun _ ↦ ref 1 winner a 2) P
  rw [hfail] at hmass
  refine ⟨good,hgm,hmass,?_⟩
  intro ω hω t ht
  have hh := (hgood ω hω t ht).1.trans_lt P.closure
  rw [ResponsivePerturbation.reference_state (R 1 winner a) rfl 2 t ht] at hh
  exact hh

def actualContrast (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) : ℝ :=
  mindValue ((actual eps heps winner pairStart G hG ω).state 2) 0 0 ()-
    mindValue ((actual eps heps winner pairStart G hG ω).state 2) 1 0 ()

theorem actualContrast_measurable (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    Measurable (actualContrast eps heps winner G hG) := by
  let S := noiseData eps heps winner pairStart G hG
  have hp := ((physicalBrownian_adapted_stopping S).1 (2 : ℝ≥0)).mono (S.filtration.le 2) le_rfl
  have hz := measurable_subtype_coe.comp hp
  convert ((measurable_pi_apply (.inr (.inr (.inl (0,0,()))))).comp hz).sub
    ((measurable_pi_apply (.inr (.inr (.inl (1,0,()))))).comp hz) using 1
  ext ω
  norm_num [actualContrast,actual,PhysicalGlobalData.state,PhysicalGlobalData.realPath,
    mindValue,S]

theorem state_contrast_error (eps : ℝ) (heps : 0 < eps) (winner : Fin 2)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    {δ : ℝ} (hh : ‖(actual eps heps winner pairStart G hG ω).state 2 -
      (R 1 winner pairStart).state 2‖ < δ) :
    |actualContrast eps heps winner G hG ω-
      (v 1 winner pairStart 0 2-v 1 winner pairStart 1 2)| < 2*δ := by
  let c0 : Coord := .inr (.inr (.inl (0,0,())))
  let c1 : Coord := .inr (.inr (.inl (1,0,())))
  have h0 := (norm_le_pi_norm
    ((actual eps heps winner pairStart G hG ω).state 2-(R 1 winner pairStart).state 2)
    c0).trans_lt hh
  have h1 := (norm_le_pi_norm
    ((actual eps heps winner pairStart G hG ω).state 2-(R 1 winner pairStart).state 2)
    c1).trans_lt hh
  change |mindValue ((actual eps heps winner pairStart G hG ω).state 2) 0 0 ()-
    v 1 winner pairStart 0 2| < δ at h0
  change |mindValue ((actual eps heps winner pairStart G hG ω).state 2) 1 0 ()-
    v 1 winner pairStart 1 2| < δ at h1
  have heq : actualContrast eps heps winner G hG ω-
      (v 1 winner pairStart 0 2-v 1 winner pairStart 1 2) =
      (mindValue ((actual eps heps winner pairStart G hG ω).state 2) 0 0 ()-
        v 1 winner pairStart 0 2)-
      (mindValue ((actual eps heps winner pairStart G hG ω).state 2) 1 0 ()-
        v 1 winner pairStart 1 2) := by
    unfold actualContrast
    ring
  rw [heq]
  exact (abs_sub _ _).trans_lt (by linarith)

end
end MindFormal.A695LearningValue.Neutral
