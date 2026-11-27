import MindFormal.Example.A617Choice.TrainingCertificateExistence

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

/-- One positive mind-parameter tuple supplies arbitrarily accurate
training certificates for a finite family of bounded nonnegative delivered
outcomes. All original nontrace Brownian rows have positive loadings. -/
theorem finite_scaled_certificates {J : Type*} [Finite J]
    {ε σ η γ D X δ p q : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hη : 0 < η) (hγ : 0 < γ) (hD : 0 ≤ D) (hX : 1 / 2 < X)
    (hδ : 0 < δ) (hp : 0 < p) (hq : 0 ≤ q)
    (reward : J → Fin 2 → Fin d → ℝ)
    (hr : ∀ j b i, 0 ≤ reward j b i ∧ reward j b i ≤ D) :
    ∃ L : ℝ, ∃ hL : 0 < L, ∃ t : ℝ, ∃ ht : 0 < t, ∃ ht1 : t < 1,
      ∃ s : ℝ, ∃ hs : 0 < s,
      let P := scaledParameters (d := d) ε L σ η γ s t hε hL hσ hη hγ hs ht ht1
      ∃ C : (j : J) → TrainingCertificate P (reward j) (Training.resetGenerator q hq)
        (fun _ ↦ 1 / (d : ℝ)) (1 / t ^ 4),
        ∀ j, (C j).U = 1 / t ∧ (C j).error < δ ∧ (C j).price q.toNNReal < p := by
  let Q := Training.resetGenerator q hq (I := Fin d)
  let π : Fin d → ℝ := fun _ ↦ 1 / (d : ℝ)
  obtain ⟨M, hM, t, ht, ht1, hx, hsat, hj⟩ := Training.Tuning.finite_training_tests
    hε hX hδ (half_pos hp) σ η D reward Q π q
  let L := 2 * D + M + 1
  let K := M + 2
  let V := M + 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hX0 : 0 ≤ X := by linarith
  have hDL : 2 * D ≤ L := by dsimp [L]; linarith
  obtain ⟨s, hs, hprice⟩ := Training.Tuning.finite_noise_price
    (I := PageFamily.Coord (d + 3)) (fun _ ↦ t) (fun _ ↦ 1 / t ^ 4)
    (fun _ ↦ ht) (fun _ ↦ by positivity) (half_pos hp)
  let P := scaledParameters (d := d) ε L σ η γ s t hε hL hσ hη hγ hs ht ht1
  let C := fun j ↦ certificateOfScaledTests hε hL hσ hη hγ hs ht ht1 hq
    (reward j) hD hX0 hK hV hM.le (hr j) hx.le hsat hDL
    (hj j).1.le (hj j).2.1 (hj j).2.2.1
  have hn : trainingNoisePrice P (1 / t ^ 4) t t t < p / 2 := by
    let f := fun _ : PageFamily.Coord (d + 3) ↦
      2 * Real.exp (-(t ^ 2 / (2 * s ^ 2 * (1 / t ^ 4))))
    calc
      _ = ∑ c ∈ Finset.univ.filter
          (fun c : PageFamily.Coord (d + 3) ↦ trainingLoading P c ≠ 0), f c := by
        unfold trainingNoisePrice
        apply Finset.sum_congr rfl
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        rcases c with c|(c|(c|c))
        all_goals simp only [trainingLoading, trainingAllowance] at hc' ⊢
        all_goals first | rfl | exact False.elim (hc' rfl)
      _ ≤ ∑ c, f c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by dsimp [f]; positivity)
      _ < p / 2 := hprice
  refine ⟨L, hL, t, ht, ht1, s, hs, C, fun j ↦ ⟨rfl, ?_, ?_⟩⟩
  · have hκ : t ^ 2 / P.dp = t := by dsimp [P, scaledParameters]; field_simp
    change acquisitionError P (reward j) Q π
      ((block P (1 / t)).prefixAllowance (reward j) Q π P.base.activity.ν
        (1 - P.base.activity.g) (fun _ ↦ t))
      (1 / t ^ 4) (1 / t) D (t ^ 2) (t ^ 2 / P.dp) X K V t t t < δ
    rw [hκ, scaled_error hε hL hσ hη hγ hs ht ht1]
    exact (hj j).2.2.2.1
  · change min 1 ((block P (1 / t)).occupationFailure (reward j) Q π P.base.activity.ν
      (1 - P.base.activity.g) (1 / t ^ 4) q.toNNReal (fun _ ↦ t) +
      trainingNoisePrice P (1 / t ^ 4) t t t) < p
    rw [scaled_occupation_price hε hL hσ hη hγ hs ht ht1, Real.coe_toNNReal q hq]
    exact (min_le_right _ _).trans_lt (by linarith [(hj j).2.2.2.2, hn])

end
end MindFormal.A617Choice.TrainingFamily
