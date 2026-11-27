import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.16 (history integration): the learned success link as the recency-weighted average of the
forcing-to-damping ratio over success and failure feedback, at every reliability in [0,1]; a
part of zero weight carries zero forcing, so the endpoints need no separate convention.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is `result_11_16_clause_1`. -/
theorem result_11_16_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (succ j : Fin N)
    {tp : ℝ} (htp : 0 < tp) (htpH : tp ≤ H) (success : Set ℝ) (hS : MeasurableSet success) :
    let d := experiment.data.toPhysicalNoiseData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let Ω' := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) succ)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s succ) (R.mode s succ) (mindValue (x s) succ))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) succ l * mindActivity (x s) l)
      (mindActivity (x s) succ)
    let K := ∫ u in (0:ℝ)..tp, Ω' u
    let Q := fun s ↦ Ω' s * Real.exp ((∫ u in (0:ℝ)..s, Ω' u) - K) / (1 - Real.exp (-K))
    let π := ∫ s in (0:ℝ)..tp, success.indicator Q s
    let Lp := (∫ s in (0:ℝ)..tp, success.indicator (fun s ↦ Q s * (F s / Ω' s)) s) / π
    let Lm := (∫ s in (0:ℝ)..tp, successᶜ.indicator (fun s ↦ Q s * (F s / Ω' s)) s) / (1 - π)
    (∀ s ∈ Icc 0 tp, 0 < Ω' s) →
    0 < K ∧ (∫ s in (0:ℝ)..tp, Q s) = 1 ∧ 0 ≤ π ∧ π ≤ 1 ∧
    mindRelation (x tp) succ j =
      Real.exp (-K) * mindRelation (x 0) succ j + (1 - Real.exp (-K)) * (Lm + π * (Lp - Lm)) ∧
    (π = 1 → 0 ≤ mindRelation (x 0) succ j → 0 < Lp → 0 < mindRelation (x tp) succ j) := by
  intro d x m Ω' F K Q π Lp Lm hpos
  have hint := reference_writer_integrable experiment R succ j htp.le htpH
  have hμ : IntervalIntegrable Ω' volume 0 tp := hint.1
  have hF : IntervalIntegrable F volume 0 tp := hint.2
  have hK : 0 < K := intervalIntegral.intervalIntegral_pos_of_pos_on hμ
    (fun s hs ↦ hpos s ⟨hs.1.le, hs.2.le⟩) htp
  have hE1 : 0 < 1 - Real.exp (-K) := by
    have : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set V : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, Ω' u with hV
  have hVc : ContinuousOn V (uIcc 0 tp) :=
    (hμ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  -- ∫ Ω e^V = e^K - 1, from the variation formula for the constant path
  have hunit := linear_variation (W0 := 1) htp.le (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) Ω' Ω' hμ hμ
    continuous_const continuous_const (fun s _ ↦ by simp)
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero] at hunit
  change 1 = Real.exp (-K) * (1 + ∫ s in (0:ℝ)..tp, Real.exp (V s) * Ω' s) at hunit
  have hEV : (∫ s in (0:ℝ)..tp, Real.exp (V s) * Ω' s) = Real.exp K - 1 := by
    have hinv : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp K = Real.exp K * Real.exp (-K) *
        (1 + ∫ s in (0:ℝ)..tp, Real.exp (V s) * Ω' s) := by
      calc Real.exp K = Real.exp K * 1 := (mul_one _).symm
        _ = Real.exp K * (Real.exp (-K) * (1 + ∫ s in (0:ℝ)..tp, Real.exp (V s) * Ω' s)) := by
          rw [← hunit]
        _ = _ := by ring
    rw [hinv, one_mul] at h2
    linarith
  have hQ (s : ℝ) : Q s = Real.exp (-K) / (1 - Real.exp (-K)) * (Real.exp (V s) * Ω' s) := by
    change Ω' s * Real.exp (V s - K) / (1 - Real.exp (-K)) = _
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  have hQint : (∫ s in (0:ℝ)..tp, Q s) = 1 := by
    simp only [hQ, intervalIntegral.integral_const_mul, hEV]
    have he : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add]; simp
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hE1.ne']
    linear_combination he
  have hQpos : ∀ s ∈ Icc 0 tp, 0 < Q s := fun s hs ↦ by
    rw [hQ]
    exact mul_pos (div_pos (Real.exp_pos _) hE1) (mul_pos (Real.exp_pos _) (hpos s hs))
  have hEVμ : IntervalIntegrable (fun s ↦ Real.exp (V s) * Ω' s) volume 0 tp :=
    hμ.continuousOn_mul (Real.continuous_exp.comp_continuousOn hVc)
  have hQi : IntervalIntegrable Q volume 0 tp :=
    (hEVμ.const_mul (Real.exp (-K) / (1 - Real.exp (-K)))).congr (fun s _ ↦ (hQ s).symm)
  have hind (A : Set ℝ) (hA : MeasurableSet A) :
      IntervalIntegrable (A.indicator Q) volume 0 tp := ⟨hQi.1.indicator hA, hQi.2.indicator hA⟩
  have hind_nn (A : Set ℝ) : ∀ s ∈ Icc 0 tp, 0 ≤ A.indicator Q s := by
    intro s hs
    by_cases h : s ∈ A
    · rw [Set.indicator_of_mem h]; exact (hQpos s hs).le
    · rw [Set.indicator_of_notMem h]
  have hπsplit : π + (∫ s in (0:ℝ)..tp, successᶜ.indicator Q s) = 1 := by
    rw [← hQint, ← intervalIntegral.integral_add (hind success hS) (hind successᶜ hS.compl)]
    congr 1
    funext s
    exact congrFun (Set.indicator_self_add_compl success Q) s
  have hπ0 : 0 ≤ π := intervalIntegral.integral_nonneg htp.le (hind_nn success)
  have hπc0 : 0 ≤ ∫ s in (0:ℝ)..tp, successᶜ.indicator Q s :=
    intervalIntegral.integral_nonneg htp.le (hind_nn successᶜ)
  -- a part of zero weight carries zero forcing: its set is null on (0,tp]
  have zero_part (A : Set ℝ) (hA : MeasurableSet A) (h0 : ∫ s in (0:ℝ)..tp, A.indicator Q s = 0) :
      ∫ s in (0:ℝ)..tp, A.indicator (fun s ↦ Q s * (F s / Ω' s)) s = 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 tp)] A.indicator Q := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun s hs ↦ hind_nn A s ⟨hs.1.le, hs.2⟩
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae htp.le hnn
      (hind A hA)).mp h0
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
    apply intervalIntegral.integral_zero_ae
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le htp.le] at hsI
    have h1 := hs hsI
    by_cases hsA : s ∈ A
    · rw [Set.indicator_of_mem hsA] at h1
      exact absurd h1 (hQpos s ⟨hsI.1.le, hsI.2⟩).ne'
    · rw [Set.indicator_of_notMem hsA]
  refine ⟨hK, hQint, hπ0, by linarith, ?_⟩
  have hw := (result_05_26_clause_2_hw2_general experiment R succ j htp.le htpH).1
  -- the weighted forcing integral in terms of the normalized density
  have hEVF : IntervalIntegrable (fun s ↦ Real.exp (V s) * F s) volume 0 tp :=
    hF.continuousOn_mul (Real.continuous_exp.comp_continuousOn hVc)
  have hG : ∀ s ∈ uIcc 0 tp, Q s * (F s / Ω' s) =
      Real.exp (-K) / (1 - Real.exp (-K)) * (Real.exp (V s) * F s) := by
    intro s hs
    rw [uIcc_of_le htp.le] at hs
    have hp := hpos s hs
    rw [hQ]
    field_simp
  have hGint : IntervalIntegrable (fun s ↦ Q s * (F s / Ω' s)) volume 0 tp :=
    (hEVF.const_mul (Real.exp (-K) / (1 - Real.exp (-K)))).congr
      (fun s hs ↦ (hG s (uIoc_subset_uIcc hs)).symm)
  have hsplit : (∫ s in (0:ℝ)..tp, success.indicator (fun s ↦ Q s * (F s / Ω' s)) s) +
      (∫ s in (0:ℝ)..tp, successᶜ.indicator (fun s ↦ Q s * (F s / Ω' s)) s) =
      ∫ s in (0:ℝ)..tp, Q s * (F s / Ω' s) := by
    rw [← intervalIntegral.integral_add]
    · congr 1
      funext s
      exact congrFun (Set.indicator_self_add_compl success _) s
    · exact ⟨(hGint.1.indicator hS), (hGint.2.indicator hS)⟩
    · exact ⟨(hGint.1.indicator hS.compl), (hGint.2.indicator hS.compl)⟩
  have hwhole : (∫ s in (0:ℝ)..tp, Q s * (F s / Ω' s)) =
      Real.exp (-K) / (1 - Real.exp (-K)) * ∫ s in (0:ℝ)..tp, Real.exp (V s) * F s := by
    rw [intervalIntegral.integral_congr hG, intervalIntegral.integral_const_mul]
  have hLp : π * Lp = ∫ s in (0:ℝ)..tp, success.indicator (fun s ↦ Q s * (F s / Ω' s)) s := by
    by_cases h0 : π = 0
    · rw [h0, zero_mul]
      exact (zero_part success hS h0).symm
    · simp only [Lp]
      field_simp
  have hLm : (1 - π) * Lm =
      ∫ s in (0:ℝ)..tp, successᶜ.indicator (fun s ↦ Q s * (F s / Ω' s)) s := by
    by_cases h1 : π = 1
    · rw [h1, sub_self, zero_mul]
      exact (zero_part successᶜ hS.compl (by linarith)).symm
    · simp only [Lm]
      have : 1 - π ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      field_simp
  have hcomb : Lm + π * (Lp - Lm) = Real.exp (-K) / (1 - Real.exp (-K)) *
      ∫ s in (0:ℝ)..tp, Real.exp (V s) * F s := by
    rw [← hwhole, ← hsplit, ← hLp, ← hLm]
    ring
  have hid : mindRelation (x tp) succ j =
      Real.exp (-K) * mindRelation (x 0) succ j + (1 - Real.exp (-K)) * (Lm + π * (Lp - Lm)) := by
    rw [hw, hcomb]
    field_simp
    ring
  refine ⟨hid, fun h1 hW0 hLp0 ↦ ?_⟩
  rw [hid, h1]
  have he0 := Real.exp_pos (-K)
  have := mul_pos hE1 hLp0
  nlinarith [mul_nonneg he0.le hW0]

end
end MindFormal
