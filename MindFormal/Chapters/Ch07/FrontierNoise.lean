import MindFormal.Chapters.Ch07.ClauseProofs
import MindFormal.Tools.MartingaleMaximal
import MindFormal.Tools.LoadedBrownian
import MindFormal.Tools.StateNoise
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
RC3's finite-noise statement in paragraph 4: on the actual run, the relation's stochastic
remainder e^{-βℓ(t)}∫_0^te^{βℓ}dξ in its integration-by-parts value, its pathwise bound by the
innovation's running maximum, the stopped-convolution bound from the martingale maximal inequality,
and two edges with matched realized doses that cannot meet return and blocking thresholds farther
apart than their four allowances. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- RC3 (RC3.3): the receiver exposure ℓ_dose(t)=∫_0^tMx_i on the actual run P. -/
def runDose {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, actualGain P u * mindActivity (P.state u) i

/-- RC3 (RC3.3): the deterministic signed remainder
e^{-βℓ(t)}∫_0^te^{βℓ}M{(1-β)c_jℰ_i+βx_i(c_j-𝒞_*)} of the relation (i,j) on the actual run P, every
write kept. -/
def runSigned {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ] (P : PhysicalGlobalData N n T Λ)
    (i j : Fin N) (Cs t : ℝ) : ℝ :=
  Real.exp (-(P.data.β * runDose P i t)) * ∫ s in (0:ℝ)..t, Real.exp (P.data.β * runDose P i s) *
    (actualGain P s * ((1 - P.data.β) * actualPresence P j s * actualError P i s +
      P.data.β * mindActivity (P.state s) i * (actualPresence P j s - Cs)))

/-- RC3 (RC3.3): the stochastic remainder e^{-βℓ(t)}∫_0^te^{βℓ}dξ of the relation (i,j) on the
actual run P, in its integration-by-parts value e^{-βℓ(t)}(e^{βℓ(t)}ξ(t)-∫_0^te^{βℓ}βMx_iξ), ξ the
relation's own innovation. -/
def runConvolution {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (P : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  Real.exp (-(P.data.β * runDose P i t)) * (Real.exp (P.data.β * runDose P i t) *
    P.driver t.toNNReal (.inl (i, j)) -
      ∫ s in (0:ℝ)..t, Real.exp (P.data.β * runDose P i s) *
        (P.data.β * (actualGain P s * mindActivity (P.state s) i)) *
          P.driver s.toNNReal (.inl (i, j)))

/-- RC3 (RC3.3) on the actual run of draw z: a relation starting at zero is 𝒞_*(1-e^{-βℓ_dose})+(its
signed remainder)+(its stochastic remainder). -/
theorem run_frontier_split (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) (Cs : ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (hstart : mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state 0) i j = 0) :
    let P := experiment.data.toPhysicalNoiseData.globalData z
    mindRelation (P.state t) i j = Cs * (1 - Real.exp (-(P.data.β * runDose P i t))) +
      runSigned P i j Cs t + runConvolution P i j t := by
  intro P
  have h := actual_frontier_identity experiment z i j Cs ht0
  simp only [] at h
  rw [h, hstart]
  unfold runSigned runConvolution runDose
  ring

/-- RC3 (paragraph 4, pathwise): on the actual run of draw z, at a time t ≥ 0 with βℓ_dose(t) ≤ Q,
if the relation's innovation stays within b on [0,t], its stochastic remainder is at most
(2-e^{-Q})b in absolute value: the integrating factor's kernel βMx_ie^{-β(ℓ(t)-ℓ(s))} is nonnegative
with total mass 1-e^{-βℓ(t)}. -/
theorem runConvolution_bound (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {t b Q : ℝ} (ht0 : 0 ≤ t)
    (hQ : (experiment.data.toPhysicalNoiseData.globalData z).data.β *
      runDose (experiment.data.toPhysicalNoiseData.globalData z) i t ≤ Q)
    (hb : ∀ s ∈ Icc 0 t,
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal (.inl (i, j))| ≤ b) :
    |runConvolution (experiment.data.toPhysicalNoiseData.globalData z) i j t| ≤
      (2 - Real.exp (-Q)) * b := by
  set P := experiment.data.toPhysicalNoiseData.globalData z with hP
  set β := P.data.β with hβ
  set ξ : ℝ → ℝ := fun s ↦ P.driver s.toNNReal (.inl (i, j)) with hξ
  have hβ0 : 0 ≤ β := experiment.admission.binding_positive.le
  have hact : Continuous (fun s ↦ mindActivity (P.state s) i) :=
    (continuous_apply _).comp P.state.continuous
  set μ := fun s ↦ actualGain P s * (β * mindActivity (P.state s) i) with hμ
  have hμi : IntervalIntegrable μ volume 0 t :=
    actual_gain_integrable experiment z _ (continuous_const.mul hact) ht0
  have hμ0 : ∀ s ∈ Icc 0 t, 0 ≤ μ s := by
    intro s hs
    have hM : 0 < actualGain P s :=
      experiment.admission.gain_positive _ (fun a b ↦ abs_nonneg _)
    have hx : 0 ≤ mindActivity (P.state s) i := ((physicalGlobal_coordinate_fields P).2 s hs.1).1 i
    exact mul_nonneg hM.le (mul_nonneg hβ0 hx)
  have hV (s : ℝ) : ∫ u in (0:ℝ)..s, μ u = β * runDose P i s := by
    unfold runDose
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [μ]
    ring
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ht0⟩)
  have hξc : Continuous ξ :=
    (continuous_apply _).comp (P.driver.continuous.comp continuous_real_toNNReal)
  have hQc : ContinuousOn (fun s ↦ ∫ u in (0:ℝ)..s, μ u) (uIcc 0 t) :=
    (hμi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hEc : ContinuousOn (fun s ↦ Real.exp (∫ u in (0:ℝ)..s, μ u)) (uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn hQc
  have hk : IntervalIntegrable (fun s ↦ Real.exp (β * runDose P i s) * μ s) volume 0 t := by
    have := hμi.continuousOn_mul hEc
    simpa only [hV] using this
  have hkξ : IntervalIntegrable (fun s ↦ Real.exp (β * runDose P i s) * μ s * ξ s) volume 0 t := by
    have := hk.mul_continuousOn hξc.continuousOn
    exact this
  have hmass : ∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) * μ s =
      Real.exp (β * runDose P i t) - 1 := by
    have h := exp_primitive_integral ht0 μ hμi
    simpa only [hV] using h
  have habsint : |∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) * μ s * ξ s| ≤
      b * (Real.exp (β * runDose P i t) - 1) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht0).trans ?_
    rw [← hmass, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht0 hkξ.abs (hk.const_mul b)
    intro s hs
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hμ0 s hs))]
    nlinarith [hb s hs, mul_nonneg (Real.exp_pos (β * runDose P i s)).le (hμ0 s hs)]
  have hint_eq : (∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) *
      (β * (actualGain P s * mindActivity (P.state s) i)) * ξ s) =
      ∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) * μ s * ξ s := by
    apply intervalIntegral.integral_congr
    intro s _
    simp only [μ]
    ring
  unfold runConvolution
  change |Real.exp (-(β * runDose P i t)) * (Real.exp (β * runDose P i t) * ξ t -
    ∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) *
      (β * (actualGain P s * mindActivity (P.state s) i)) * ξ s)| ≤ _
  rw [hint_eq]
  set A := Real.exp (β * runDose P i t)
  set I := ∫ s in (0:ℝ)..t, Real.exp (β * runDose P i s) * μ s * ξ s
  have hinv : Real.exp (-(β * runDose P i t)) * A = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos : 0 < Real.exp (-(β * runDose P i t)) := Real.exp_pos _
  have hexpand : Real.exp (-(β * runDose P i t)) * (A * ξ t - I) =
      ξ t - Real.exp (-(β * runDose P i t)) * I := by
    rw [mul_sub, ← mul_assoc, hinv, one_mul]
  rw [hexpand]
  have hξt := hb t ⟨ht0, le_rfl⟩
  have hI : |Real.exp (-(β * runDose P i t)) * I| ≤ b * (1 - Real.exp (-(β * runDose P i t))) := by
    rw [abs_mul, abs_of_pos hEpos]
    calc Real.exp (-(β * runDose P i t)) * |I|
        ≤ Real.exp (-(β * runDose P i t)) * (b * (A - 1)) :=
          mul_le_mul_of_nonneg_left habsint hEpos.le
      _ = b * (1 - Real.exp (-(β * runDose P i t))) := by
          rw [mul_comm b, ← mul_assoc, mul_sub, hinv, mul_one]; ring
  have hQe : Real.exp (-Q) ≤ Real.exp (-(β * runDose P i t)) := Real.exp_le_exp.mpr (by linarith)
  calc |ξ t - Real.exp (-(β * runDose P i t)) * I|
      ≤ |ξ t| + |Real.exp (-(β * runDose P i t)) * I| := abs_sub _ _
    _ ≤ b + b * (1 - Real.exp (-(β * runDose P i t))) := add_le_add hξt hI
    _ ≤ (2 - Real.exp (-Q)) * b := by nlinarith

/-- RC3: (2-e^{-Q})² ≤ e^{2Q} ≤ 4e^{2Q} for Q ≥ 0 (2-e^{-Q} ≤ e^Q is e^Q+e^{-Q} ≥ 2). -/
theorem two_sub_exp_sq_le {Q : ℝ} (hQ : 0 ≤ Q) :
    (2 - Real.exp (-Q)) ^ 2 ≤ 4 * Real.exp (2 * Q) := by
  have h1 : 2 - Real.exp (-Q) ≤ Real.exp Q := by
    have hprod : Real.exp Q * Real.exp (-Q) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [sq_nonneg (Real.exp Q - 1), Real.exp_pos Q, Real.exp_pos (-Q)]
  have h0 : 0 ≤ 2 - Real.exp (-Q) := by
    have : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have he2 : Real.exp (2 * Q) = Real.exp Q ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [he2]
  nlinarith [Real.exp_pos Q]

/-- RC3 (paragraph 4, the stopped-convolution bound): for any case of noise whose relation
innovation ξ_ij is a martingale of the run's filtration, square integrable at H with E[ξ_ij(H)²] ≤ V
(the integrated innovation variance), the chance that at some time t ≤ H with βℓ_dose(t) ≤ Q the
stochastic remainder e^{-βℓ(t)}∫_0^te^{βℓ}dξ exceeds z > 0 in absolute value is at most
(2-e^{-Q})²V/z², hence at most 4e^{2Q}V/z². -/
theorem stopped_convolution_bound (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (i j : Fin N)
    (H : ℝ≥0) {Q V z : ℝ} (hQ : 0 ≤ Q) (hz : 0 < z)
    (hM : Martingale (fun t ω ↦ experiment.data.toPhysicalNoiseData.driver.path t ω (.inl (i, j)))
      experiment.data.toPhysicalNoiseData.filtration experiment.data.toPhysicalNoiseData.μ)
    (hL2 : MemLp (fun ω ↦ experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j))) 2
      experiment.data.toPhysicalNoiseData.μ)
    (hV : ∫ ω, experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j)) ^ 2
      ∂experiment.data.toPhysicalNoiseData.μ ≤ V) :
    experiment.data.toPhysicalNoiseData.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        (experiment.data.toPhysicalNoiseData.globalData ω).data.β *
          runDose (experiment.data.toPhysicalNoiseData.globalData ω) i t ≤ Q ∧
        z < |runConvolution (experiment.data.toPhysicalNoiseData.globalData ω) i j t|} ≤
      (2 - Real.exp (-Q)) ^ 2 * V / z ^ 2 ∧
    (2 - Real.exp (-Q)) ^ 2 * V / z ^ 2 ≤ 4 * Real.exp (2 * Q) * V / z ^ 2 := by
  set S := experiment.data.toPhysicalNoiseData with hS
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  set ξ : ℝ≥0 → Ω → ℝ := fun t ω ↦ S.driver.path t ω (.inl (i, j)) with hξ
  have hk : 0 < 2 - Real.exp (-Q) := by
    have : Real.exp (-Q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  set c := z / (2 - Real.exp (-Q)) with hc
  have hcpos : 0 < c := div_pos hz hk
  have hcont : ∀ᵐ ω ∂S.μ, Continuous fun t ↦ ξ t ω := by
    filter_upwards [S.driver.continuous] with ω hω
    exact (continuous_apply _).comp hω
  have hstray := martingale_stray hM hcont H hL2 hcpos
  have hV0 : 0 ≤ V := (integral_nonneg fun ω ↦ sq_nonneg _).trans hV
  have hsub : {ω | ∃ t ∈ Icc (0:ℝ) H, (S.globalData ω).data.β * runDose (S.globalData ω) i t ≤ Q ∧
        z < |runConvolution (S.globalData ω) i j t|} ⊆
      {ω | ∃ t ≤ H, c < |ξ t ω|} ∪ {ω | ¬ S.Good ω} := by
    rintro ω ⟨t, ht, hQt, hzt⟩
    by_cases hg : S.Good ω
    · left
      by_contra hno
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hno
      have hb : ∀ s ∈ Icc 0 t, |(S.globalData ω).driver s.toNNReal (.inl (i, j))| ≤ c := by
        intro s hs
        have hdrv : (S.globalData ω).driver s.toNNReal = S.driver.path s.toNNReal ω := by
          simp [PhysicalNoiseData.globalData, hg]
        rw [hdrv]
        apply hno
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]
        exact hs.2.trans ht.2
      have := runConvolution_bound experiment ω i j ht.1 hQt hb
      have hzc : (2 - Real.exp (-Q)) * c = z := by rw [hc]; field_simp
      linarith
    · right
      exact hg
  have hnull : S.μ {ω | ¬ S.Good ω} = 0 := ae_iff.mp (physicalBrownian_good_ae S)
  have hbound : S.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
      (S.globalData ω).data.β * runDose (S.globalData ω) i t ≤ Q ∧
        z < |runConvolution (S.globalData ω) i j t|} ≤ (∫ ω, ξ H ω ^ 2 ∂S.μ) / c ^ 2 := by
    refine (measureReal_mono hsub).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def S.μ {ω | ¬ S.Good ω}, hnull, ENNReal.toReal_zero, add_zero]
    exact hstray
  refine ⟨hbound.trans ?_, ?_⟩
  · rw [hc, div_pow, div_div_eq_mul_div]
    have hz2 : 0 < z ^ 2 := by positivity
    rw [mul_comm ((2 - Real.exp (-Q)) ^ 2) V]
    apply div_le_div_of_nonneg_right _ hz2.le
    exact mul_le_mul_of_nonneg_right hV (sq_nonneg _)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg z)
    exact mul_le_mul_of_nonneg_right (two_sub_exp_sq_le hQ) hV0

/-- RC3 (paragraph 4, matched realized doses): on the actual run of draw z, two relations (i,j) at t
and (i',j') at t', each starting at zero, with equal realized doses βℓ_i(t)=βℓ_i'(t') and the same
𝒞_*: if their signed remainders are within d1, d2 and their stochastic remainders within z1, z2,
return and blocking thresholds W_ij(t) ≥ w_* and W_i'j'(t') ≤ d_* with w_*-d_* > d1+d2+z1+z2 are not
met together. -/
theorem matched_dose_incompatible (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j i' j' : Fin N) (Cs : ℝ) {t t' d1 d2 z1 z2 ws ds : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (start : mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state 0) i j = 0)
    (start' : mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state 0) i' j' = 0)
    (dose : (experiment.data.toPhysicalNoiseData.globalData z).data.β *
        runDose (experiment.data.toPhysicalNoiseData.globalData z) i t =
      (experiment.data.toPhysicalNoiseData.globalData z).data.β *
        runDose (experiment.data.toPhysicalNoiseData.globalData z) i' t')
    (hd1 : |runSigned (experiment.data.toPhysicalNoiseData.globalData z) i j Cs t| ≤ d1)
    (hd2 : |runSigned (experiment.data.toPhysicalNoiseData.globalData z) i' j' Cs t'| ≤ d2)
    (hz1 : |runConvolution (experiment.data.toPhysicalNoiseData.globalData z) i j t| ≤ z1)
    (hz2 : |runConvolution (experiment.data.toPhysicalNoiseData.globalData z) i' j' t'| ≤ z2)
    (gap : d1 + d2 + z1 + z2 < ws - ds) :
    ¬ (ws ≤ mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t) i j ∧
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state t') i' j' ≤ ds) := by
  rintro ⟨h1, h2⟩
  have e1 := run_frontier_split experiment z i j Cs ht start
  have e2 := run_frontier_split experiment z i' j' Cs ht' start'
  simp only [] at e1 e2
  rw [dose] at e1
  rw [e1] at h1
  rw [e2] at h2
  have a1 := abs_le.mp hd1
  have a2 := abs_le.mp hd2
  have a3 := abs_le.mp hz1
  have a4 := abs_le.mp hz2
  linarith [a1.2, a2.1, a3.2, a4.1]

/-- RC3 (paragraph 4, on the joint event): for any case of noise whose two relation innovations are
martingales square integrable at H with E[ξ(H)²] at most V1 and V2, the chance that the two edges
start at zero, have matched realized doses at t, t' ≤ H below Q1 and Q2, signed remainders within d1
and d2, and yet meet return and blocking thresholds with w_*-d_* > d1+d2+z1+z2 is at most
(2-e^{-Q1})²V1/z1²+(2-e^{-Q2})²V2/z2². -/
theorem matched_dose_probability (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (i j i' j' : Fin N) (Cs : ℝ) (H : ℝ≥0) {t t' Q1 Q2 V1 V2 z1 z2 d1 d2 ws ds : ℝ}
    (ht : t ∈ Icc (0:ℝ) H) (ht' : t' ∈ Icc (0:ℝ) H) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hM1 : Martingale (fun t ω ↦ experiment.data.toPhysicalNoiseData.driver.path t ω (.inl (i, j)))
      experiment.data.toPhysicalNoiseData.filtration experiment.data.toPhysicalNoiseData.μ)
    (hM2 : Martingale
      (fun t ω ↦ experiment.data.toPhysicalNoiseData.driver.path t ω (.inl (i', j')))
      experiment.data.toPhysicalNoiseData.filtration experiment.data.toPhysicalNoiseData.μ)
    (hL1 : MemLp (fun ω ↦ experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j))) 2
      experiment.data.toPhysicalNoiseData.μ)
    (hL2 : MemLp (fun ω ↦ experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i', j'))) 2
      experiment.data.toPhysicalNoiseData.μ)
    (hV1 : ∫ ω, experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i, j)) ^ 2
      ∂experiment.data.toPhysicalNoiseData.μ ≤ V1)
    (hV2 : ∫ ω, experiment.data.toPhysicalNoiseData.driver.path H ω (.inl (i', j')) ^ 2
      ∂experiment.data.toPhysicalNoiseData.μ ≤ V2)
    (gap : d1 + d2 + z1 + z2 < ws - ds) :
    experiment.data.toPhysicalNoiseData.μ.real {ω |
      let P := experiment.data.toPhysicalNoiseData.globalData ω
      mindRelation (P.state 0) i j = 0 ∧ mindRelation (P.state 0) i' j' = 0 ∧
      P.data.β * runDose P i t = P.data.β * runDose P i' t' ∧
      P.data.β * runDose P i t ≤ Q1 ∧ P.data.β * runDose P i' t' ≤ Q2 ∧
      |runSigned P i j Cs t| ≤ d1 ∧ |runSigned P i' j' Cs t'| ≤ d2 ∧
      ws ≤ mindRelation (P.state t) i j ∧ mindRelation (P.state t') i' j' ≤ ds} ≤
      (2 - Real.exp (-Q1)) ^ 2 * V1 / z1 ^ 2 + (2 - Real.exp (-Q2)) ^ 2 * V2 / z2 ^ 2 := by
  set S := experiment.data.toPhysicalNoiseData with hS
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  have hb1 := (stopped_convolution_bound experiment i j H hQ1 hz1 hM1 hL1 hV1).1
  have hb2 := (stopped_convolution_bound experiment i' j' H hQ2 hz2 hM2 hL2 hV2).1
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hb1 hb2))
  rintro ω ⟨s1, s2, hdose, hq1, hq2, hd1, hd2, hw1, hw2⟩
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hno
  exact matched_dose_incompatible experiment ω i j i' j' Cs ht.1 ht'.1 s1 s2 hdose hd1 hd2
    (hno.1 t ht hq1) (hno.2 t' ht' hq2) gap ⟨hw1, hw2⟩

/-! ### The martingale premise in the two built cases of noise -/

/-- RC3: a row Σ_k a_kB^k of a constant loading of Brownian sources carried by a filtration is a
martingale of it, square integrable at every time, with E[(Σ_ka_kB^k_H)²]=‖a‖²H. -/
theorem loaded_martingale {Ω' J' : Type*} [MeasurableSpace Ω'] [Fintype J'] {μ : Measure Ω'}
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω'›} {B : J' → ℝ≥0 → Ω' → ℝ} [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (a : J' → ℝ) :
    Martingale (fun t ω ↦ ∑ k, a k * B k t ω) ℱ μ ∧
    (∀ H, MemLp (fun ω ↦ ∑ k, a k * B k H ω) 2 μ) ∧
    ∀ H : ℝ≥0, ∫ ω, (∑ k, a k * B k H ω) ^ 2 ∂μ = loadNormSq a * H := by
  have hmem : ∀ H, MemLp (fun ω ↦ ∑ k, a k * B k H ω) 2 μ := fun H ↦
    memLp_finsetSum _ fun k _ ↦ (brownian_memLp_two (hB.brownian k) H).const_mul (a k)
  have hint : ∀ t, Integrable (fun ω ↦ ∑ k, a k * B k t ω) μ := fun t ↦
    (hmem t).integrable one_le_two
  have hadapt : StronglyAdapted ℱ (fun t ω ↦ ∑ k, a k * B k t ω) := fun t ↦
    Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hB.adapted k t).const_mul _
  have hmean : ∀ H, ∫ ω, (∑ k, a k * B k H ω) ∂μ = 0 := by
    intro H
    rw [integral_finsetSum _ fun k _ ↦
      ((brownian_memLp_two (hB.brownian k) H).integrable one_le_two).const_mul _]
    simp [integral_const_mul, (hB.brownian _).integral_eval]
  refine ⟨⟨hadapt, fun s t hst ↦ ?_⟩, hmem, fun H ↦ ?_⟩
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
      (fun F _ _ ↦ (hint s).integrableOn) (fun F hF _ ↦ ?_) (hadapt s).aestronglyMeasurable
    have hFm : MeasurableSet F := ℱ.le s _ hF
    have hinc (k : J') : ∫ ω in F, (B k t ω - B k s ω) ∂μ = 0 := by
      rw [← integral_indicator hFm]
      have h := hB.integral_mul_increment k hst (φ := F.indicator 1)
        (measurable_const.indicator hF)
      rw [← h]
      congr 1
      funext ω
      by_cases hω : ω ∈ F <;> simp [Set.indicator, hω]
    have hBi (k : J') (u : ℝ≥0) : Integrable (B k u) μ :=
      (brownian_memLp_two (hB.brownian k) u).integrable one_le_two
    have hdiff : ∫ ω in F, (∑ k, a k * B k t ω) ∂μ - ∫ ω in F, (∑ k, a k * B k s ω) ∂μ = 0 := by
      rw [← integral_sub (hint t).integrableOn (hint s).integrableOn]
      have heq : (fun ω ↦ ∑ k, a k * B k t ω - ∑ k, a k * B k s ω) =
          fun ω ↦ ∑ k, a k * (B k t ω - B k s ω) := by
        funext ω; rw [← Finset.sum_sub_distrib]; congr 1; funext k; ring
      rw [heq, integral_finsetSum _ fun k _ ↦ (show Integrable (fun ω ↦ a k * (B k t ω - B k s ω)) μ
        from ((hBi k t).sub (hBi k s)).const_mul (a k)).integrableOn]
      simp [integral_const_mul, hinc]
    linarith
  · have hcov : cov[(fun ω ↦ ∑ k, a k * B k H ω), (fun ω ↦ ∑ k, a k * B k H ω); μ] =
        loadNormSq a * H := loaded_covariance hB.brownian hB.joint_independent a (le_refl H)
    rw [covariance_eq_sub (hmem H) (hmem H)] at hcov
    change ∫ ω, (∑ k, a k * B k H ω) * (∑ k, a k * B k H ω) ∂μ -
      (∫ ω, (∑ k, a k * B k H ω) ∂μ) * (∫ ω, (∑ k, a k * B k H ω) ∂μ) = _ at hcov
    rw [hmean H, mul_zero, sub_zero] at hcov
    rw [← hcov]
    congr 1
    funext ω
    ring

/-- RC3: in the state-dependent case of noise every coordinate of the driver, the continuous version
of Σ_k∫σ_ikdB^k with the amplitude read at the state, is a martingale of the case's filtration,
square integrable at every time. -/
theorem stateDriver_martingale {Ω' I J' : Type*} [MeasurableSpace Ω'] [Fintype I] [Fintype J']
    {μ : Measure Ω'} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω'›}
    (S : ItoFiltration.StateNoise μ ℱ I J')
    (i : I) :
    Martingale (fun t ω ↦ S.driverPath t ω i) ℱ μ ∧
    ∀ H, MemLp (fun ω ↦ S.driverPath H ω i) 2 μ := by
  have := S.probability
  by_cases hi : ∀ z x k, S.coeff.amp z x i k = 0
  · have h0 : ∀ t ω, S.driverPath t ω i = 0 := fun t ω ↦ S.driverPath_of_amp_zero hi t ω
    refine ⟨?_, fun H ↦ ?_⟩
    · have e : (fun t ω ↦ S.driverPath t ω i) = fun _ _ ↦ (0:ℝ) := by
        funext t ω; exact h0 t ω
      rw [e]
      exact martingale_const ℱ μ (0:ℝ)
    · have e : (fun ω ↦ S.driverPath H ω i) = fun _ ↦ (0:ℝ) := by
        funext ω; exact h0 H ω
      rw [e]
      exact memLp_const (0:ℝ)
  · set f := S.coeff.ampLp S.stateLp i with hf
    have he : ∀ t ω, S.driverPath t ω i = ItoFiltration.itoVecCont S.sources S.horizon f t ω := by
      intro t ω
      simp only [ItoFiltration.StateNoise.driverPath, hi, ↓reduceIte, hf]
    obtain ⟨-, -, -, hver⟩ := ItoFiltration.itoVecCont_spec S.brownian S.horizon f
    refine ⟨?_, fun H ↦ ?_⟩
    · have e : (fun t ω ↦ S.driverPath t ω i) = ItoFiltration.itoVecCont S.sources S.horizon f := by
        funext t ω; exact he t ω
      rw [e]
      exact ItoFiltration.itoVecCont_martingale S.brownian S.horizon f
    · have h1 : MemLp (fun ω ↦ ∑ k, (ItoFiltration.itoAt S.brownian k S.horizon (min H S.horizon)
          (f k) : Ω' → ℝ) ω) 2 μ :=
        memLp_finsetSum _ fun k _ ↦ Lp.memLp _
      have h2 : MemLp (ItoFiltration.itoVecCont S.sources S.horizon f H) 2 μ :=
        h1.ae_eq (hver H).symm
      have e : (fun ω ↦ S.driverPath H ω i) = ItoFiltration.itoVecCont S.sources S.horizon f H := by
        funext ω; exact he H ω
      rw [e]
      exact h2

/-- RC3 (paragraph 4, constant noise): for an admitted experiment whose amplitude is the constant
matrix 𝒜, the relation innovation ξ_ij=Σ_k𝒜_{ij,k}B^k meets the martingale premise with
E[ξ_ij(H)²]=‖𝒜_ij‖²H, so the stopped-convolution bound holds with V=‖𝒜_ij‖²H. -/
theorem constant_stopped_convolution (E : AdmittedExperiment Ω N n T Λ J) (i j : Fin N)
    (H : ℝ≥0) {Q z : ℝ} (hQ : 0 ≤ Q) (hz : 0 < z) :
    E.toNoise.data.toPhysicalNoiseData.μ.real {ω | ∃ t ∈ Icc (0:ℝ) H,
        (E.toNoise.data.toPhysicalNoiseData.globalData ω).data.β *
          runDose (E.toNoise.data.toPhysicalNoiseData.globalData ω) i t ≤ Q ∧
        z < |runConvolution (E.toNoise.data.toPhysicalNoiseData.globalData ω) i j t|} ≤
      (2 - Real.exp (-Q)) ^ 2 * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2 ∧
    (2 - Real.exp (-Q)) ^ 2 * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2 ≤
      4 * Real.exp (2 * Q) * (loadNormSq (E.constant.matrix (.inl (i, j))) * H) / z ^ 2 := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent,
      E.ground.future_independent⟩
  obtain ⟨hM, hL, hV⟩ := loaded_martingale hB (E.constant.matrix (.inl (i, j)))
  exact stopped_convolution_bound E.toNoise i j H hQ hz hM (hL H) (hV H).le

end
end MindFormal
