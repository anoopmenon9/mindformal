import MindFormal.Example.CompanionNativeSupport.ReleaseDeadline
import MindFormal.Example.A705SupportPrograms.SharedCaps
import MindFormal.Example.A705SupportPrograms.SharedGate
set_option linter.style.header false

namespace MindFormal.CompanionNativeSupport.ReleaseDeadline
noncomputable section
open Set MeasureTheory A705SupportPrograms
open scoped NNReal BigOperators
open A617PaperConsumers.Formation (Billed billedRow ValueRows valueRow)
attribute [local instance] Classical.decEq Classical.propDecidable

variable (R : PhysicalGlobalData 6 2 Unit Unit)
  (hd : R.data = canonicalPresenceData (Shared.mind Shared.amplitude).drift)
  (hs : R.state 0 = A617PaperConsumers.Formation.start.val)
  (hu : ∀ t ∈ Icc (0 : ℝ) horizon, R.input t = cue)
  (hn : ∀ t ∈ Icc (0 : ℝ) horizon, ∀ d : Billed, |R.driver t.toNNReal (billedRow d)| ≤ radius)

include hd hs hn in
theorem cue_caps {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 6) :
    R.x t i ≤ 901/1000 ∧ R.r t i () ≤ 901/1000 := by
  have h := Shared.activity_trace_caps R hd hs (t := horizon) (b := radius)
    (by norm_num [radius]) (X := 901/1000) (by norm_num [radius])
    (fun s hs' j ↦ hn s hs' (.inr (.inl j))) t ht i
  exact ⟨h.1.2,h.2.2⟩

include hd hs hu hn in
/-- Full II is bounded by the actual linear-growth equation; there is no
held relation, bootstrap premise or supplied native event pattern. -/
theorem cue_links {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) (i j : Fin 6) :
    |R.W t i j| < 5 := by
  have hF : (0 : ℝ) ≤ 6990201/10^8 := by norm_num
  have hb := R.nonfloor_linear_from (fun ij : Fin 6 × Fin 6 ↦ Sum.inl ij)
    (fun _ ↦ rfl) le_rfl ht.1
    (W := 4) (b := radius) (F := 6990201/10^8) (c := 105/10000)
    (by norm_num) (by norm_num [radius]) hF (by norm_num)
    (fun ⟨i, j⟩ ↦ by
      change |R.W 0 i j| ≤ 4
      rw [Shared.start_relation R hs]
      fin_cases i <;> fin_cases j <;>
        norm_num [A617PaperConsumers.Formation.initialRelation])
    (fun s hs' ij ↦ by
      simpa only [Real.toNNReal_zero,R.driver_zero,Pi.zero_apply,sub_zero,billedRow]
        using hn s ⟨hs'.1,hs'.2.trans ht.2⟩ (.inl ij)) (by
      intro s hs' ij
      have hsH : s ∈ Icc (0 : ℝ) horizon := ⟨hs'.1.le,hs'.2.trans ht.2⟩
      have h := Shared.relation_drift_bound (R.state s) (R.input s) (R.pulse s)
        (U := 600) (R.realPath s).property
        (fun k ↦ (cue_caps R hd hs hn hsH k).1.trans (by norm_num))
        (fun k ↦ (cue_caps R hd hs hn hsH k).2.trans (by norm_num))
        (fun k l ↦ norm_le_pi_norm
          (fun kl : Fin 6 × Fin 6 ↦ R.state s (.inl kl)) (k,l))
        (fun k ↦ ⟨R.input_nonneg s k,by
          rw [hu s hsH]
          simp only [cue]
          split_ifs <;> norm_num⟩) (R.pulse_mem s) ij.1 ij.2
      rw [hd]
      convert h using 1
      ring) (i,j)
  have he0 : 0 ≤ (105/10000:ℝ)*t := by nlinarith [ht.1]
  have he1 : (105/10000:ℝ)*t < 1 := by norm_num [horizon] at ht; nlinarith [ht.2]
  have he := Real.exp_bound_div_one_sub_of_interval he0 he1
  have he' : Real.exp ((105/10000:ℝ)*t) ≤ 101/100 := by
    apply he.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-(105/10000:ℝ)*t)).mpr
    norm_num [horizon] at ht
    nlinarith [ht.2]
  change |R.W t i j| ≤ _ at hb
  simp only [sub_zero] at hb
  have hmul := mul_le_mul_of_nonneg_left he' (show 0 ≤ 4+radius by norm_num [radius])
  have hmul' := mul_le_mul_of_nonneg_left (sub_le_sub_right he' 1) hF
  have hdiv := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 105/10000)).mpr hmul'
  norm_num [radius] at hb hmul hdiv ⊢
  linarith

include hd hs hu hn in
/-- All five rivals have exactly zero targets, while C's complete target
is at least .6. This deliberately coarse bound suffices for both releases. -/
theorem cue_targets {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) :
    3/5 ≤ R.target 2 t ∧ ∀ i : Fin 6,i ≠ 2 → R.target i t = 0 := by
  have hc := Shared.physical_constants R hd
  have hpert (i : Fin 6) : |R.J t i-cue i| ≤ 31 := by
    have h := Shared.input_perturbation (R.state t) (R.input t) (R.pulse t)
      (W := 5) (X := 1) (R.realPath t).property
      (fun k ↦ (cue_caps R hd hs hn ht k).1.trans (by norm_num))
      (fun k ↦ (cue_caps R hd hs hn ht k).2.trans (by norm_num))
      (fun k l ↦ (cue_links R hd hs hu hn ht k l).le)
      (R.input_nonneg t) (R.pulse_mem t) i
    change |assembledInputs R.data (R.input t) (R.pulse t) (R.state t) i-cue i| ≤ _
    rw [hd,hu t ht]
    rw [hu t ht] at h
    exact h.trans (by norm_num : (211/10000:ℝ)+6*(5*1) ≤ 31)
  have hp k := abs_le.mp (hpert k)
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have h4 := hp 4
  have h5 := hp 5
  norm_num [cue] at h0 h1 h2 h3 h4 h5
  constructor
  · change 3/5 ≤ normalizedTarget R.data.activity.σ R.data.activity.g (R.J t) 2
    rw [hc.2.1,hc.2.2.1]
    apply (A617PaperConsumers.full_target_ge _ (by norm_num)
      (fun k ↦ R.data.transform.nonneg _) (by norm_num) 2).mpr
    rw [A617PaperConsumers.pool_six]
    change (1/10+3/5)*(1+R.J t 0+R.J t 1+R.J t 2+R.J t 3+R.J t 4+R.J t 5) ≤ R.J t 2
    linarith [h0.2,h1.2,h2.1,h2.2,h3.2,h4.2,h5.2]
  · intro i hi
    have hq := Shared.gate_targets (A := 600) (by norm_num) false false (R.J t)
      (fun k ↦ R.data.transform.nonneg _) (fun k ↦ by
        have h := hpert k
        have he : Shared.gateInput6 600 false false k = cue k := by
          fin_cases k <;> norm_num [Shared.gateInput6,cue]
        rw [he]
        exact h.trans (by norm_num)) i
    change normalizedTarget R.data.activity.σ R.data.activity.g (R.J t) i = 0
    rw [hc.2.1,hc.2.2.1]
    exact hq.2 (by simpa only [Shared.correct6,Bool.false_eq_true,false_and,
      or_false,true_and] using hi)

include hd hs hu hn in
theorem cue_values {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon) (i : Fin 6) (b : Fin 2) :
    |R.v t i b ()| ≤ 1/1000 := by
  apply Shared.value_caps R hd hs ht.1 (by norm_num [horizon] at ht; linarith [ht.2])
  · intro s hs' b
    rw [hu s ⟨hs'.1.le,hs'.2.trans ht.2⟩]
    fin_cases b <;> norm_num [cue,A617PaperConsumers.Formation.port]
  · intro s hs' k
    exact (hn s ⟨hs'.1,hs'.2.trans ht.2⟩ (.inr (.inl k))).trans (by norm_num [radius])
  · intro s hs' a
    exact (hn s ⟨hs'.1,hs'.2.trans ht.2⟩ (.inr (.inr a))).trans (by norm_num [radius])

end
end MindFormal.CompanionNativeSupport.ReleaseDeadline
