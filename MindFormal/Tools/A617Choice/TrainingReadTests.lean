import MindFormal.Tools.A617Choice.TrainingReadScale

set_option linter.style.header false

namespace MindFormal.A617Choice.Training.GeneralTuning
noncomputable section
open Set Filter A617Judgment.Episodes A617Judgment.SupportLearning
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ}

/-- Strict numerical continuation tests, before choosing the original
Brownian loadings. All entries are functions of the computed training bill. -/
def Ready (S : ReadScale d) (A bmin tol e t : ℝ) : Prop :=
  A + 4 * t < S.X ∧ max (S.cleared t S.blank) A + 2 * t < S.X ∧
    S.ΔW e t < 2 ∧ S.Δv e t < 2 ∧ S.error e t < tol ∧
    S.cleared t (S.blank - 1) + 2 * S.γ * S.Δv e t < bmin

set_option maxHeartbeats 1600000 in
-- Elaborating the full finite native records requires this budget.
/-- Training and continuation admit common strictly positive numerical
parameters for every finite delivered family. The query scale and cutoff
are prescribed, and no training or query history is supplied. -/
theorem finite_read_tests {J : Type*} [Finite J]
    {A ε η γ D σstar Qu δ tol bmin p : ℝ}
    (hA1 : A < 1) (hε : 0 < ε) (hδ : 0 < δ) (htol : 0 < tol)
    (hbmin : 0 < bmin) (hp : 0 < p)
    (query : ℝ) (reward : J → Fin 2 → Fin d → ℝ)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (q : ℝ) :
    ∃ M σ blank t : ℝ, 0 < M ∧ 0 < σ ∧ 1 < blank ∧ 0 < t ∧ t < 1 ∧
      let L := D / A + M + 1
      let K := M + 2
      let S : ReadScale d := ⟨ε, L, σ, η, γ, 1, K, K, blank, query, σ / σstar * Qu⟩
      S.rate < 1 ∧ A + 2 * t < 1 ∧ (d + 3 : ℝ) * K * t < ε ∧
      ∀ j, ceiling A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
          (reward j) Q π t < M ∧
        error A ε L σ η D 1 K K (reward j) Q π t < min δ 1 ∧
        occupationPrice A ε (fun b : Fin 2 ↦ if b = 0 then η else 2 * η)
          (reward j) Q π q t < p ∧
        Ready S A bmin tol (error A ε L σ η D 1 K K (reward j) Q π t) t := by
  let := Fintype.ofFinite J
  let rates := fun b : Fin 2 ↦ if b = 0 then η else 2 * η
  obtain ⟨M, hM, hc⟩ := finite_reference_margin A ε rates reward Q π
  let L := D / A + M + 1
  let K := M + 2
  have hK : 0 < K := by dsimp [K]; linarith
  let cut := min tol (min bmin (1 / 4))
  have hcut : 0 < cut := lt_min htol (lt_min hbmin (by norm_num))
  have hct : cut ≤ tol := min_le_left _ _
  have hcb : cut ≤ bmin := (min_le_right _ _).trans (min_le_left _ _)
  have hc1 : cut ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let n : ℝ := d + 3
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨σ, hσgt⟩ := exists_gt (max (2 * n * K) (4 * (n + 1) * n * K / cut))
  have hσK : 2 * n * K < σ := (le_max_left _ _).trans_lt hσgt
  have hσcut : 4 * (n + 1) * n * K / cut < σ := (le_max_right _ _).trans_lt hσgt
  have hσ : 0 < σ := (mul_pos (mul_pos (by norm_num) hn) hK).trans hσK
  have hr : n * K / σ < 1 / 2 := (div_lt_iff₀ hσ).2 (by linarith)
  have hpool : (n + 1) / σ * (n * K) < cut / 4 := by
    have hh := (div_lt_iff₀ hcut).1 hσcut
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hσ).2
    nlinarith
  have hdec : Tendsto (fun b : ℝ ↦ Real.exp (-(1 - n * K / σ) * (b - 1)))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun b : ℝ ↦ b - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    have hh : Tendsto (fun b : ℝ ↦ (1 - n * K / σ) * (b - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) hb
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hh
  obtain ⟨blank, hb1, hbdec⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hdec.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < cut / 4)))).exists
  let S : ReadScale d := ⟨ε, L, σ, η, γ, 1, K, K, blank, query, σ / σstar * Qu⟩
  have hdecay1 : S.decay (blank - 1) < cut / 4 := by
    simpa only [ReadScale.decay, ReadScale.rate, S, one_mul, n] using hbdec
  have hdecay : S.decay blank < cut / 4 := by
    apply lt_of_le_of_lt ?_ hdecay1
    dsimp [ReadScale.decay]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    change - (1 - n * K / σ) * blank ≤ -(1 - n * K / σ) * (blank - 1)
    nlinarith
  have hpool' : S.poolError < cut / 4 := by
    simpa only [ReadScale.poolError, S, mul_one, n] using hpool
  have hpost : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      Ready S A bmin tol (error A ε L σ η D 1 K K (reward j) Q π t) t := by
    apply eventually_all.mpr
    intro j
    have hh := S.limits (error_tendsto hε.ne' A L σ η D 1 K K (reward j) Q π)
    have hx : ∀ᶠ t : ℝ in 𝓝 0, A + 4 * t < S.X := by
      have he : Tendsto (fun t : ℝ ↦ A + 4 * t) (𝓝 0) (𝓝 A) := by
        have hh : Continuous (fun t : ℝ ↦ A + 4 * t) := by fun_prop
        simpa only [mul_zero, add_zero] using
          hh.continuousAt.tendsto (x := 0)
      exact he.eventually (gt_mem_nhds hA1)
    have hqx : ∀ᶠ t : ℝ in 𝓝 0, max (S.cleared t S.blank) A + 2 * t < S.X := by
      have he := ((hh.2.2.1 S.blank).max (tendsto_const_nhds (x := A))).add
        (tendsto_id.const_mul 2)
      have hlim : max (S.decay S.blank) A + 2 * (0 : ℝ) < S.X := by
        change max (S.decay blank) A + 2 * (0 : ℝ) < 1
        rw [mul_zero, add_zero]
        exact max_lt (by linarith) hA1
      exact he.eventually (gt_mem_nhds hlim)
    have hw := hh.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
    have hv := hh.2.1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))
    have he := hh.2.2.2.2.eventually (gt_mem_nhds (by linarith :
      S.decay S.blank + S.poolError < tol))
    have helim := (hh.2.2.1 (S.blank - 1)).add (hh.2.1.const_mul (2 * S.γ))
    have hel : ∀ᶠ t in 𝓝 (0 : ℝ),
        S.cleared t (S.blank - 1) + 2 * S.γ *
          S.Δv (error A ε L σ η D 1 K K (reward j) Q π t) t < bmin :=
      helim.eventually (gt_mem_nhds (by simpa only [mul_zero, add_zero] using
        (hdecay1.trans_le (by linarith : cut / 4 ≤ bmin))))
    exact hx.and (hqx.and (hw.and (hv.and (he.and hel))))
  obtain ⟨t, ht, ht1, hx, hsat, hpost, htests⟩ := finite_training_tests_with hε hA1
    (show 0 < min δ 1 from lt_min hδ (by norm_num)) hp L σ η D K K M reward Q π q hc _ hpost
  refine ⟨M, σ, blank, t, hM, hσ, hb1, ht, ht1, ?_, hx, ?_, fun j ↦ ?_⟩
  · change n * K / σ < 1
    linarith
  · simpa only [mul_one] using hsat
  · exact ⟨(htests j).1, (htests j).2.1, (htests j).2.2, hpost j⟩

end
end MindFormal.A617Choice.Training.GeneralTuning
