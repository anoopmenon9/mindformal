import MindFormal.Tools.A699Shared.GaussianGrid
import MindFormal.Tools.A699Shared.FiniteQuorumGrid
import MindFormal.Tools.A699Shared.ProductDensity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory ReflectedOU
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : I → ℝ≥0 → Ω → ℝ}

def sourceMovingDriver (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (start χ : I → ℝ) (ω : Ω) (i : I) : C(HorizonTime (H : ℝ), ℝ) :=
  A617Judgment.weightedTarget H.coe_nonneg ν (start i) (T i) (hT i) +
    lift H.coe_nonneg ν (loadedCompactPath (χ i) H (sourcePaths hB H ω i))

omit [Finite I] [IsProbabilityMeasure μ] in
theorem sourceMovingDriver_measurable (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ) :
    Measurable (sourceMovingDriver hB H ν T hT start χ) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.add ((lift_measurable H.coe_nonneg ν).comp
    ((loadedCompactPath_measurable (χ i) H).comp
      ((measurable_pi_apply i).comp (sourcePaths_measurable hB H))))

omit [Finite I] [IsProbabilityMeasure μ] in
theorem sourceMovingDriver_grid (hB : BrownianFiltration μ ℱ B) (H ν : ℝ≥0)
    (T : I → ℝ → ℝ) (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start χ : I → ℝ)
    {n : ℕ} (t : Fin (n + 1) → HorizonTime (H : ℝ))
    (ht0 : t 0 = ⟨0, le_rfl, H.coe_nonneg⟩) (ω : Ω) (i : I) (l : Fin (n + 1)) :
    sourceMovingDriver hB H ν T hT start χ ω i (t l) =
      gridPrimitive (fun k ↦ start i + ν * ∫ s in (0 : ℝ)..(t k : ℝ),
        Real.exp ((ν : ℝ) * s) * T i s)
        (sourceGridIncrements hB ν χ H t i ω) l := by
  let f := lift H.coe_nonneg (ν : ℝ)
    (loadedCompactPath (χ i) H (sourcePaths hB H ω i))
  have hf0 : f (t 0) = 0 := by
    dsimp [f]
    rw [ht0, lift_zero, loadedCompactPath_source, loadedPath_zero]
  have he := partialSum_increments (fun k ↦ f (t k)) l
  rw [hf0, sub_zero] at he
  change A617Judgment.weightedTarget H.coe_nonneg ν (start i) (T i) (hT i) (t l) + f (t l) = _
  rw [A617Judgment.weightedTarget_eq]
  exact congrArg (fun x ↦ start i + ν *
    (∫ s in (0 : ℝ)..(t l : ℝ), Real.exp ((ν : ℝ) * s) * T i s) + x) he.symm

/-- Exact finite-dimensional Gaussian integral for the sampled quorum
survival event, with the actual start and the full integrated target.
The finite reflection includes every earlier grid value and zero. -/
theorem sampledQuorum_gaussian_integral (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) (χ : I → ℝ) (hχ : ∀ i, 0 < χ i)
    (H : ℝ≥0) (T : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H) (start b : I → ℝ) (m : ℕ)
    {n : ℕ} (t : Fin (n + 1) → HorizonTime (H : ℝ)) (ht : StrictMono t)
    (ht0 : t 0 = ⟨0, le_rfl, H.coe_nonneg⟩) :
    letI := Fintype.ofFinite I
    let a := fun i k ↦ start i + ν * ∫ s in (0 : ℝ)..(t k : ℝ),
      Real.exp ((ν : ℝ) * s) * T i s
    let v := fun i (k : Fin n) ↦
      clockNN (show (0 : ℝ) < ν from hν) (χ i) ⟨t k.succ, (t k.succ).property.1⟩ -
        clockNN (show (0 : ℝ) < ν from hν) (χ i) ⟨t k.castSucc, (t k.castSucc).property.1⟩
    μ.real {ω | ¬sampledQuorum ν (Finset.univ.image t)
      (sourceMovingDriver hB H ν T hT start χ ω) b m} =
      ∫ z in {z : I → Fin n → ℝ | ¬finiteGridQuorum ν (fun k ↦ t k)
        (fun i ↦ gridPrimitive (a i) (z i)) b m},
        ∏ i, ∏ k, gaussianPDFReal 0 (v i k) (z i k) := by
  let := Fintype.ofFinite I
  intro a v
  let A := {z : I → Fin n → ℝ | ¬finiteGridQuorum ν (fun k ↦ t k)
    (fun i ↦ gridPrimitive (a i) (z i)) b m}
  have hA : MeasurableSet A :=
    ((finiteGridQuorum_measurable (ν : ℝ) (fun k ↦ t k) b m).preimage
      (gridPrimitive_measurable a)).compl
  have hv (i : I) (k : Fin n) : v i k ≠ 0 := by
    apply ne_of_gt
    apply tsub_pos_iff_lt.mpr
    exact clockNN_strictMono (show (0 : ℝ) < ν from hν) (hχ i)
      (ht Fin.castSucc_lt_succ)
  have he : {ω | ¬sampledQuorum ν (Finset.univ.image t)
      (sourceMovingDriver hB H ν T hT start χ ω) b m} =
      (fun ω i ↦ sourceGridIncrements hB ν χ H t i ω) ⁻¹' A := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, A,
      sampledQuorum_finite ν t ht.monotone]
    have he : (fun i k ↦ sourceMovingDriver hB H ν T hT start χ ω i (t k)) =
        (fun i ↦ gridPrimitive (a i) (sourceGridIncrements hB ν χ H t i ω)) :=
      funext fun i ↦ funext fun k ↦ sourceMovingDriver_grid hB H ν T hT start χ t ht0 ω i k
    rw [he]
  rw [he]
  have hl := sourceGridIncrements_joint_law hB (show (0 : ℝ) < ν from hν) χ hχ H t ht.monotone
  have hp := congrArg ENNReal.toReal (hl.measure_eq hA)
  exact hp.trans (double_gaussian_probability_integral v hv A hA)

theorem dyadicPoint_strictMono {H : ℝ} (hH : 0 < H) (n : ℕ) :
    StrictMono (dyadicPoint hH.le n) := by
  intro a b hab
  change H * (a : ℝ) / (2 ^ n : ℕ) < H * (b : ℝ) / (2 ^ n : ℕ)
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_left _ hH
  exact_mod_cast hab

theorem dyadicPoint_zero {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    dyadicPoint hH n 0 = ⟨0, le_rfl, hH⟩ := by
  apply Subtype.ext
  simp [dyadicPoint]

end
end MindFormal.A699Shared
