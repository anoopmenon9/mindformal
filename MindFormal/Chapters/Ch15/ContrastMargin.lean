import MindFormal.Chapters.Ch15.LinearContrast
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The energy of the complete contrast loading, after summing coordinates.
This is the existing stochastic-integral bracket budget, including correlations. -/
def linearBracket (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (H : ℝ≥0) (z : Ω) : ℝ≥0∞ :=
  sqIntegral H (fun p j ↦ ∑ c, a c * E.ownLoading p.2 p.1 c j) z

def bracketPrice (allowance Q : ℝ) : ℝ :=
  if Q = 0 then 0 else 2 * Real.exp (-allowance ^ 2 / (2 * Q))

/-- The existing exponential excursion inequality with its zero-energy endpoint.
This common scalar lemma is cited by both the own contrast and difference tube. -/
theorem ito_bracket_tail {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration mu filtration B)
    {total H : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure filtration mu total)) (hH : H ≤ total)
    {allowance Q : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ allowance)
    (hpos : Q ≠ 0 → 0 < allowance) :
    mu.real {z | (∃ t ≤ H, allowance < |itoVecCont B total f t z|) ∧
      sqIntegral H (fun p j ↦ f j p) z ≤ ENNReal.ofReal Q} ≤ bracketPrice allowance Q := by
  let bad : Set Ω := {z | (∃ t ≤ H, allowance < |itoVecCont B total f t z|) ∧
    sqIntegral H (fun p j ↦ f j p) z ≤ ENNReal.ofReal Q}
  change mu.real bad ≤ _
  by_cases hzero : Q = 0
  · have hn : mu bad = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [itoVecCont_eq_zero_of_sqIntegral hB f] with z hz hbad
      have hq : sqIntegral H (fun p j ↦ f j p) z = 0 := by
        simpa [hzero] using hbad.2
      obtain ⟨t,ht,hbig⟩ := hbad.1
      rw [hz H hH hq t ht, abs_zero] at hbig
      exact (not_lt_of_ge ha) hbig
    simp [bracketPrice, hzero, measureReal_def, hn]
  · have hb := itoVecCont_exp_bound_abs hB f hH (hpos hzero)
      (lt_of_le_of_ne hQ (Ne.symm hzero))
    have hs : bad ⊆ {z | (∃ t ≤ H, allowance ≤
        |itoVecCont B total f t z|) ∧
        sqIntegral H (fun p j ↦ f j p) z ≤ ENNReal.ofReal Q} := by
      rintro z ⟨⟨t,ht,hbig⟩,hcap⟩
      exact ⟨⟨t,ht,hbig.le⟩,hcap⟩
    have h := (measure_mono hs).trans hb
    have hreal := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    simpa only [measureReal_def, bracketPrice, ite_eq_right hzero] using hreal

/-- The arbitrary accumulated-bracket cap; a pointwise loading cap is not required. -/
theorem linear_bracket_tail (E : StateExperiment Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {allowance Q : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ allowance)
    (hpos : Q ≠ 0 → 0 < allowance) :
    E.ground.μ.real {z | (∃ t ≤ H, allowance < |E.linearNoise a t z|) ∧
      linearBracket E a H z ≤ ENNReal.ofReal Q} ≤ bracketPrice allowance Q := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  apply E.probability_le_of_levels
  intro k
  let f := E.levelLinearRow a k
  let bad : Set Ω := {z | (∃ t ≤ H, allowance <
      |itoVecCont E.ground.brownian E.horizon f t z|) ∧
    sqIntegral H (fun p j ↦ f j p) z ≤ ENNReal.ofReal Q}
  have hp : E.ground.μ.real bad ≤ bracketPrice allowance Q :=
    ito_bracket_tail hB f hH hQ ha hpos
  have hsub : {z | (∃ t ≤ H, allowance < |E.linearNoise a t z|) ∧
      linearBracket E a H z ≤ ENNReal.ofReal Q} ≤ᵐ[E.ground.μ]
      bad ∪ {z | (E.bridge.level k).ownExit z < E.horizon} := by
    filter_upwards [E.levelLinear_ident a k] with z hi hz
    by_cases hk : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z
    · left
      have henergy : sqIntegral H (fun p j ↦ f j p) z = linearBracket E a H z := by
        apply lintegral_congr_ae
        have hl := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) (hi hk).2
        filter_upwards [hl] with s hs
        simp only [hs, f]
      refine ⟨?_, henergy ▸ hz.2⟩
      obtain ⟨t,ht,hbig⟩ := hz.1
      exact ⟨t,ht,by rw [← (hi hk).1 t]; exact hbig⟩
    · exact Or.inr (not_le.mp hk)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add hp le_rfl))

/-- Negative variation over the full horizon bounds every earlier accumulated loss. -/
theorem drift_above_negative_variation (G : PhysicalGlobalData N n T Λ)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) {t H : ℝ}
    (ht : 0 ≤ t) (htH : t ≤ H) :
    -(∫ s in (0 : ℝ)..H, max (-linearDrift G a s) 0) ≤
      ∫ s in (0 : ℝ)..t, linearDrift G a s := by
  have hb := linear_drift_integrable G a (le_refl 0) (ht.trans htH)
  have hn : IntervalIntegrable (fun s ↦ max (-linearDrift G a s) 0) volume 0 H := by
    convert (hb.neg.add hb.abs).div_const 2 using 1
    funext s
    by_cases hs : 0 ≤ linearDrift G a s
    · rw [max_eq_right (by linarith), abs_of_nonneg hs]
      simp
    · rw [max_eq_left (by linarith), abs_of_neg (lt_of_not_ge hs)]
      simp only [Pi.neg_apply]
      ring
  have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
    rw [uIcc_of_le ht, uIcc_of_le (ht.trans htH)]
    exact Icc_subset_Icc le_rfl htH
  have hn' := hn.mono_set hsub
  have hcomp : (∫ s in (0 : ℝ)..t, -linearDrift G a s) ≤
      ∫ s in (0 : ℝ)..t, max (-linearDrift G a s) 0 :=
    intervalIntegral.integral_mono_on ht (hb.mono_set hsub).neg hn'
      (fun _ _ ↦ le_max_left _ _)
  have hmono : (∫ s in (0 : ℝ)..t, max (-linearDrift G a s) 0) ≤
      ∫ s in (0 : ℝ)..H, max (-linearDrift G a s) 0 :=
    intervalIntegral.integral_mono_interval (le_refl 0) ht htH
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _) hn
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- TX3.2 for a finite battery on one common cap event. Both preservation and
reversal are proved; the zero-energy case permits zero innovation allowance. -/
theorem finite_contrast_margin (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ k c, mindFloor c = true → a k c = 0) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (allowance Q : K → ℝ) (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ k, linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k) →
        (∀ V, (∫ s in (0 : ℝ)..H, max (-linearDrift (E.supportHistory z) (a k) s) 0) ≤ V →
          V + allowance k < linearValue (E.supportHistory z) (a k) 0 →
          ∀ t ∈ Icc (0 : ℝ) H, 0 < linearValue (E.supportHistory z) (a k) t) ∧
        (∀ chi, 0 < chi →
          (∫ s in (0 : ℝ)..H, linearDrift (E.supportHistory z) (a k) s) ≤
            -linearValue (E.supportHistory z) (a k) 0 - allowance k - chi →
          linearValue (E.supportHistory z) (a k) H < 0) := by
  have := E.ground.probability
  let bad (k : K) : Set Ω := {z | (∃ t ≤ H, allowance k < |E.linearNoise (a k) t z|) ∧
    linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k)}
  obtain ⟨good,hgm,hgc,hgq,hgp⟩ := finite_certificate_event E.ground.μ cap hm hcap bad
    (fun k ↦ bracketPrice (allowance k) (Q k))
    (fun k ↦ linear_bracket_tail E (a k) hH (hQ k) (hallow k) (hpos k))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good,hgm,hgc,?_,?_⟩
  · rw [max_le_iff]
    exact ⟨measureReal_nonneg, (by
      have h := hgp
      have hmin := min_le_right (1 : ℝ) (epsilon + ∑ k, bracketPrice (allowance k) (Q k))
      linarith)⟩
  · intro z hz k hbudget
    let G := E.supportHistory z
    have hnoise (t : ℝ≥0) (ht : t ≤ H) : |E.linearNoise (a k) t z| ≤ allowance k := by
      by_contra hn
      exact (hgq z hz).2 k ⟨⟨t,ht,lt_of_not_ge hn⟩,hbudget⟩
    have haccount (t : ℝ) (ht : 0 ≤ t) :
        linearValue G (a k) t - linearValue G (a k) 0 =
          (∫ s in (0 : ℝ)..t, linearDrift G (a k) s) + E.linearNoise (a k) t.toNNReal z := by
      have hi := linear_accounting G (a k) (ha k) (le_refl 0) ht
      rw [Real.toNNReal_zero, G.driver_zero] at hi
      simpa only [Pi.zero_apply, sub_zero, G, StateExperiment.supportHistory,
        E.own_driver_eq (hgq z hz).1, StateExperiment.linearNoise] using hi
    constructor
    · intro V hV hmargin t ht
      have hb := drift_above_negative_variation G (a k) ht.1 ht.2
      have hn := (abs_le.mp (hnoise t.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr ht.2))).1
      have hi := haccount t ht.1
      linarith
    · intro chi hchi hfall
      have hi := haccount H H.coe_nonneg
      have hn := (abs_le.mp (hnoise H le_rfl)).2
      rw [Real.toNNReal_coe] at hi
      linarith

/-- The common cap event contains every displayed source condition, so its
failure is charged once. The conclusion is the finite simultaneous sign event. -/
theorem finite_sign_preservation (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ k c, mindFloor c = true → a k c = 0) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (allowance Q V : K → ℝ) (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k, linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k))
    (loss : ∀ z ∈ cap, ∀ k,
      (∫ s in (0 : ℝ)..H, max (-linearDrift (E.supportHistory z) (a k) s) 0) ≤ V k)
    (margin : ∀ z ∈ cap, ∀ k, V k + allowance k < linearValue (E.supportHistory z) (a k) 0) :
    max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤
      E.ground.μ.real {z | ∀ k, ∀ t ∈ Icc (0 : ℝ) H,
        0 < linearValue (E.supportHistory z) (a k) t} := by
  have := E.ground.probability
  obtain ⟨good,_,hgc,hgp,hgood⟩ :=
    finite_contrast_margin E a ha hH allowance Q hQ hallow hpos cap hm hcap
  exact hgp.trans (measureReal_mono (fun z hz k t ht ↦
    (hgood z hz k (budget z (hgc hz) k)).1 (V k)
      (loss z (hgc hz) k) (margin z (hgc hz) k) t ht))

theorem finite_sign_reversal (E : StateExperiment Ω N n T Λ J)
    {K : Type*} [Fintype K] (a : K → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ k c, mindFloor c = true → a k c = 0) {H : ℝ≥0} (hH : H ≤ E.horizon)
    (allowance Q chi : K → ℝ) (hQ : ∀ k, 0 ≤ Q k) (hallow : ∀ k, 0 ≤ allowance k)
    (hpos : ∀ k, Q k ≠ 0 → 0 < allowance k) (hchi : ∀ k, 0 < chi k)
    (cap : Set Ω) (hm : MeasurableSet cap) {epsilon : ℝ}
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ k, linearBracket E (a k) H z ≤ ENNReal.ofReal (Q k))
    (fall : ∀ z ∈ cap, ∀ k, (∫ s in (0 : ℝ)..H, linearDrift (E.supportHistory z) (a k) s) ≤
      -linearValue (E.supportHistory z) (a k) 0 - allowance k - chi k) :
    max 0 (1 - epsilon - ∑ k, bracketPrice (allowance k) (Q k)) ≤
      E.ground.μ.real {z | ∀ k, linearValue (E.supportHistory z) (a k) H < 0} := by
  have := E.ground.probability
  obtain ⟨good,_,hgc,hgp,hgood⟩ :=
    finite_contrast_margin E a ha hH allowance Q hQ hallow hpos cap hm hcap
  exact hgp.trans (measureReal_mono (fun z hz k ↦
    (hgood z hz k (budget z (hgc hz) k)).2 (chi k) (hchi k) (fall z (hgc hz) k)))

end
end MindFormal.Transactions
