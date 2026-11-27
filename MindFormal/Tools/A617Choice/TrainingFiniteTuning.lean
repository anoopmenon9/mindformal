import MindFormal.Tools.A617Choice.TrainingBudgetLimit
import MindFormal.Tools.A617Choice.TrainingComputedBounds

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.Tuning
noncomputable section
open Set Filter Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

theorem exists_positive_of_eventually {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ t : ℝ, 0 < t ∧ p t := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r / 2, by positivity, hp ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r / 2)]
  linarith

def ceiling (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (t : ℝ) : ℝ :=
  referenceCeiling (averagedCoefficient η Q π (1 / 2) t)
    (averagedForce ε η reward Q π (1 / 2) t) 1

theorem ceiling_continuous (ε : ℝ) (η : Fin 2 → ℝ) (reward : Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) :
    Continuous (ceiling ε η reward Q π) := by
  have hA := averagedCoefficient_continuous η Q π (1 / 2)
  have hf := averagedForce_continuous ε η reward Q π (1 / 2)
  unfold ceiling referenceCeiling rowBound
  fun_prop

/-- A single positive tuning variable pays the finite family of
computed training bills. The common caps are selected from the actual
matrix references; no actual history or acquired bank is supplied. -/
theorem finite_training_tests {J : Type*} [Finite J]
    {ε X δ p : ℝ} (hε : 0 < ε) (hX : 1 / 2 < X) (hδ : 0 < δ) (hp : 0 < p)
    (σ η D : ℝ) (reward : J → Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      let L := 2 * D + M + 1
      let K := M + 2
      let V := M + 2
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 / 2 + 2 * t < X ∧ (d + 3 : ℝ) * K * X * t < ε ∧
        ∀ j, ceiling ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η) (reward j) Q π t < M ∧
          M + error ε L σ η D X K V (reward j) Q π t < K ∧
          M + error ε L σ η D X K V (reward j) Q π t < V ∧
          error ε L σ η D X K V (reward j) Q π t < δ ∧
          occupationPrice ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
            (reward j) Q π q t < p := by
  let := Fintype.ofFinite J
  let rates := fun b : Fin 2 ↦ if b = 0 then η else 2 * η
  let C := fun j ↦ ceiling ε rates (reward j) Q π
  let M := 1 + ∑ j, |C j 0|
  have hM : 0 < M := by dsimp [M]; positivity
  have hC0 (j) : C j 0 < M := by
    have hh := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (C i 0))
      (Finset.mem_univ j)
    have ha := le_abs_self (C j 0)
    dsimp [M]
    linarith
  let L := 2 * D + M + 1
  let K := M + 2
  let V := M + 2
  have hC : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, C j t < M := eventually_all.mpr fun j ↦
    (ceiling_continuous ε rates (reward j) Q π).continuousAt.tendsto.eventually
      (gt_mem_nhds (hC0 j))
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      error ε L σ η D X K V (reward j) Q π t < min δ 1 :=
    eventually_all.mpr fun j ↦
      (error_tendsto hε.ne' L σ η D X K V (reward j) Q π).eventually
        (gt_mem_nhds (lt_min hδ (by norm_num)))
  have ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      occupationPrice ε rates (reward j) Q π q t < p :=
    eventually_all.mpr fun j ↦
      (occupationPrice_tendsto ε rates (reward j) Q π q).eventually (gt_mem_nhds hp)
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 + 2 * t < X := by
    have hc : Continuous (fun t : ℝ ↦ 1 / 2 + 2 * t) := by fun_prop
    exact hc.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using hX))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), (d + 3 : ℝ) * K * X * t < ε := by
    have hc : Continuous (fun t : ℝ ↦ (d + 3 : ℝ) * K * X * t) := by fun_prop
    exact hc.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using hε))
  have hu : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds (by norm_num)
  obtain ⟨t, ht, hu, hx, hs, hC, he, ho⟩ := exists_positive_of_eventually
    (hu.and (hx.and (hs.and (hC.and (he.and ho)))))
  refine ⟨M, hM, t, ht, hu, hx, hs, fun j ↦ ⟨hC j, ?_, ?_, (he j).trans_le (min_le_left _ _), ho j⟩⟩
  · have hh := (he j).trans_le (min_le_right _ _)
    linarith
  · have hh := (he j).trans_le (min_le_right _ _)
    linarith

end
end MindFormal.A617Choice.Training.Tuning
