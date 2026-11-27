import MindFormal.Chapters.Ch04.LearningWindows
import MindFormal.Chapters.Ch04.ValueWrites
import MindFormal.Run.ActualWriting
import MindFormal.Chapters.Ch05.ReportLaws
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 4's envelopes on the actual run, for any case of noise: on the learning run's corridor
event each coordinate's noise stays within its raw allowance (`learning_good_noise`), so the
actual activity (reflected I, its floor push kept), the actual relations (II as forcing minus
loss) and the actual values (III in the one-thought class, with the pathwise value innovation
N=∫e^{-ηp²/2}dξ) obey the Claims' own envelopes with b_x, b_W, b_v and b_N, and an actual
attention score below the bar excludes every later IV selection.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.24 (P4)–(P7), 04.26 (R2)–(R7), 04.32 (C3): the raw-noise allowance b of coordinate j on the
learning run: the noise driver's allowance at the corridor control's source levels (for constant
noise, the coordinate's absolute loadings times those levels). -/
def LearningRun.noiseAllowance (C : LearningRun Ω N n T Λ J 𝒩)
    (j : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  C.data.toPhysicalNoiseData.driver.allow C.control.levels j

/-- 04.24 (P6), 04.26 (R7): on every draw of the corridor event, each coordinate of the actual
run's noise driver stays within its raw allowance through the horizon. -/
theorem learningRun_driver_bound (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (j : CoordinateIndex (Fin N) n T Λ) {t : ℝ} (ht : t ≤ C.horizon) :
    |(C.data.toPhysicalNoiseData.globalData z).driver t.toNNReal j| ≤ C.noiseAllowance j := by
  have hn := learning_good_noise C.control z hz
  have hle : t.toNNReal ≤ C.horizon := by
    rcases le_total t 0 with h | h
    · rw [Real.toNNReal_of_nonpos h]; exact zero_le
    · exact Real.toNNReal_le_iff_le_coe.mpr ht
  unfold LearningRun.noiseAllowance
  simp only [PhysicalNoiseData.globalData]
  split_ifs with hg
  · exact hn _ hle j
  · simpa using (abs_nonneg _).trans (hn 0 zero_le j)

/-- 04.24 (P6), 04.26 (R7): a continuous path w on [t0,t1] that starts nonpositive and, from any a
after which it stays positive, changes by the integral of D plus the increment of a path M bounded
by b, with D≤B wherever w>0 and B≥0 integrable, ends at most ∫B+2b. A reflected coordinate meets
it: its regulator is flat while the coordinate stays positive. -/
theorem barrier_upper_positive {t0 t1 b : ℝ} (h01 : t0 ≤ t1) (w D B M : ℝ → ℝ)
    (hw : ContinuousOn w (Icc t0 t1)) (hD : IntervalIntegrable D volume t0 t1)
    (hB : IntervalIntegrable B volume t0 t1) (hB0 : ∀ s ∈ Icc t0 t1, 0 ≤ B s)
    (hM : ∀ s ∈ Icc t0 t1, |M s| ≤ b)
    (hinc : ∀ a ∈ Icc t0 t1, (∀ s ∈ Ioc a t1, 0 < w s) →
      w t1 - w a = (∫ s in a..t1, D s) + (M t1 - M a))
    (hpos : ∀ s ∈ Icc t0 t1, 0 < w s → D s ≤ B s) (hw0 : w t0 ≤ 0) :
    w t1 ≤ (∫ s in t0..t1, B s) + 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM t0 ⟨le_rfl, h01⟩)
  have hBint : 0 ≤ ∫ s in t0..t1, B s := intervalIntegral.integral_nonneg h01 hB0
  by_cases hend : w t1 ≤ 0
  · linarith
  rw [not_le] at hend
  set S := Icc t0 t1 ∩ w ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, h01⟩, hw0⟩
  have hSb : BddAbove S := ⟨t1, fun s hs ↦ hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτ0 : t0 ≤ τ := le_csSup hSb ⟨⟨le_rfl, h01⟩, hw0⟩
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hwτ : w τ ≤ 0 := hτS.2
  have hτlt : τ < t1 := lt_of_le_of_ne hτ1 (fun he ↦ by rw [he] at hwτ; linarith)
  have hafter (s : ℝ) (hs : s ∈ Ioc τ t1) : 0 < w s := by
    rcases eq_or_lt_of_le hs.2 with he | hlt
    · rw [he]; exact hend
    · by_contra hns
      rw [not_lt] at hns
      have : s ≤ τ := le_csSup hSb ⟨⟨hτ0.trans hs.1.le, hs.2⟩, hns⟩
      linarith [hs.1]
  have hDsub : IntervalIntegrable D volume τ t1 := hD.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hBsub : IntervalIntegrable B volume τ t1 := hB.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ1 hDsub hBsub (fun s hs ↦
    hpos s ⟨hτ0.trans hs.1.le, hs.2.le⟩ (hafter s ⟨hs.1, hs.2.le⟩))
  have hsplit : (∫ s in t0..t1, B s) = (∫ s in t0..τ, B s) + ∫ s in τ..t1, B s :=
    (intervalIntegral.integral_add_adjacent_intervals (hB.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le h01]
      exact Icc_subset_Icc le_rfl hτ1)) hBsub).symm
  have hfirst : 0 ≤ ∫ s in t0..τ, B s :=
    intervalIntegral.integral_nonneg hτ0 (fun s hs ↦ hB0 s ⟨hs.1, hs.2.trans hτ1⟩)
  have hi := hinc τ ⟨hτ0, hτ1⟩ hafter
  have hM1 := abs_le.mp (hM t1 ⟨h01, le_rfl⟩)
  have hMτ := abs_le.mp (hM τ ⟨hτ0, hτ1⟩)
  linarith [hM1.2, hMτ.1]

/-- 04.24 (P6), 04.26 (R7): content i's complete target on the actual run of draw z at time s:
the clipped normalized share of its transformed input, with the run's own input, native focus
pulse, learned links, values and traces. -/
def LearningRun.actTarget (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget C.data.toPhysicalNoiseData.data.activity.σ
    C.data.toPhysicalNoiseData.data.activity.g
    (assembledInputs C.data.toPhysicalNoiseData.data
      ((C.data.toPhysicalNoiseData.globalData z).input s)
      ((C.data.toPhysicalNoiseData.globalData z).pulse s)
      ((C.data.toPhysicalNoiseData.globalData z).state s)) i

/-- 04.24 (P6), 04.26 (R7): on the actual run, a content's activity changes from a to t
(0≤a≤t) by the integral of its complete Equation I drift ν(T-x), its own innovation increment and
its floor push's increment. -/
theorem learningRun_activity_increment (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    C.coordinate z (.inr (.inl i)) t - C.coordinate z (.inr (.inl i)) a =
      (∫ s in a..t, C.data.toPhysicalNoiseData.data.activity.ν *
        (C.actTarget z i s - C.coordinate z (.inr (.inl i)) s)) +
      ((C.data.toPhysicalNoiseData.globalData z).driver t.toNNReal (.inr (.inl i)) -
        (C.data.toPhysicalNoiseData.globalData z).driver a.toNNReal (.inr (.inl i))) +
      ((C.data.toPhysicalNoiseData.globalData z).realPush t i -
        (C.data.toPhysicalNoiseData.globalData z).realPush a i) := by
  unfold LearningRun.coordinate
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable (C.data.toPhysicalNoiseData.globalData z)
      (.inr (.inl i)) le_rfl ha)
    (physicalGlobal_drift_coordinate_integrable (C.data.toPhysicalNoiseData.globalData z)
      (.inr (.inl i)) ha hat)
  have e1 := physicalGlobal_coordinate_equation (C.data.toPhysicalNoiseData.globalData z) t
    (ha.trans hat) (.inr (.inl i))
  have e0 := physicalGlobal_coordinate_equation (C.data.toPhysicalNoiseData.globalData z) a ha
    (.inr (.inl i))
  dsimp only at e1 e0
  have hd : (∫ s in a..t, C.data.toPhysicalNoiseData.data.activity.ν *
      (C.actTarget z i s - (C.data.toPhysicalNoiseData.globalData z).state s (.inr (.inl i)))) =
      ∫ s in a..t, assembledDrift (C.data.toPhysicalNoiseData.globalData z).data
        ((C.data.toPhysicalNoiseData.globalData z).input s)
        ((C.data.toPhysicalNoiseData.globalData z).pulse s)
        ((C.data.toPhysicalNoiseData.globalData z).state s) (.inr (.inl i)) := rfl
  rw [hd, e1, e0]
  linarith


/-- 04.24 (P6), 04.26 (R7): on every draw of the corridor event, over [t₀,t₁]⊆[0,H], a content
whose actual activity at t₀ is at most x₀ and whose complete actual target stays at most c≥0 on
(t₀,t₁] has actual activity at t₁ at most the held curve c+(x₀-c)e^{-ν(t₁-t₀)} plus twice its raw
activity allowance b_x; the floor push is kept, and it is flat while the activity is above the
curve. -/
theorem learningRun_activity_envelope (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (i : Fin N) {t0 t1 c x0 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (hc : 0 ≤ c) (hstart : C.coordinate z (.inr (.inl i)) t0 ≤ x0)
    (htarget : ∀ s ∈ Ioc t0 t1, C.actTarget z i s ≤ c) :
    C.coordinate z (.inr (.inl i)) t1 ≤
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν c x0 (t1 - t0) +
        2 * C.noiseAllowance (.inr (.inl i)) := by
  set ν := C.data.toPhysicalNoiseData.data.activity.ν with hνdef
  have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  set x : ℝ → ℝ := fun s ↦ C.coordinate z (.inr (.inl i)) s with hx
  set y : ℝ → ℝ := fun s ↦ referenceActivity ν c x0 (s - t0) with hy
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inl i)) with hξ
  set D : ℝ → ℝ := fun s ↦ ν * (C.actTarget z i s - x s) - ν * (c - y s) with hD
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hyd (s : ℝ) : HasDerivAt y (ν * (c - y s)) s := by
    have he : HasDerivAt (fun s ↦ Real.exp (-ν * (s - t0))) (Real.exp (-ν * (s - t0)) * (-ν)) s :=
      by simpa using (((hasDerivAt_id s).sub_const t0).const_mul (-ν)).exp
    have := (he.const_mul (x0 - c)).const_add c
    simp only [hy, referenceActivity]
    convert this using 1
    ring
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hyd s).continuousAt
  have hxnn (s : ℝ) : 0 ≤ x s := (G.realPath s).property.1 i
  have hx0 : 0 ≤ x0 := (hxnn t0).trans hstart
  have hy0 (s : ℝ) (hs : t0 ≤ s) : 0 ≤ y s := by
    simp only [hy, referenceActivity]
    have he0 := Real.exp_pos (-ν * (s - t0))
    have he1 : Real.exp (-ν * (s - t0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have hint (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ ν * (C.actTarget z i s - x s)) volume a b :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) (h0.trans ha) hab
  have hrefl := physicalGlobal_reflection_field G i
  have hw := barrier_upper_positive h01 (fun s ↦ x s - y s) D (fun _ ↦ 0) ξ
    (hxc.sub hyc).continuousOn
    ((hint t0 t1 le_rfl h01).sub
      ((continuous_const.mul (continuous_const.sub hyc)).intervalIntegrable _ _))
    intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ learningRun_driver_bound C hz _ (hs.2.trans h1))
    (fun a ha hpos ↦ by
      have hxpos (v : ℝ) (hv : v ∈ Ioc a t1) : 0 < mindActivity (G.state v) i := by
        have := hpos v hv
        have := hy0 v (ha.1.trans hv.1.le)
        change 0 < x v
        linarith
      have hpush : G.realPush a i = G.realPush t1 i := by
        rcases eq_or_lt_of_le ha.2 with he | hlt
        · rw [he]
        · have hflat (u : ℝ) (hu : u ∈ Ioc a t1) : G.realPush u i = G.realPush t1 i :=
            hrefl.2.2.2 u t1 (h0.trans (ha.1.trans hu.1.le)) hu.2
              (fun v hv ↦ hxpos v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
          have hcont : ContinuousWithinAt (fun u ↦ G.realPush u i) (Ioi a) a :=
            ((continuous_apply i).comp G.realPush.continuous).continuousWithinAt
          have hlim : Filter.Tendsto (fun u ↦ G.realPush u i) (nhdsWithin a (Ioi a))
              (nhds (G.realPush t1 i)) := by
            apply tendsto_const_nhds.congr'
            filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
            exact (hflat u ⟨hu.1, hu.2.le⟩).symm
          exact tendsto_nhds_unique hcont hlim
      have hinc := learningRun_activity_increment C z i (h0.trans ha.1) ha.2
      have hyinc : y t1 - y a = ∫ s in a..t1, ν * (c - y s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hyd s)
          ((continuous_const.mul (continuous_const.sub hyc)).intervalIntegrable _ _)).symm
      have hsplit : (∫ s in a..t1, D s) = (∫ s in a..t1, ν * (C.actTarget z i s - x s)) -
          ∫ s in a..t1, ν * (c - y s) :=
        intervalIntegral.integral_sub (hint a t1 ha.1 ha.2)
          ((continuous_const.mul (continuous_const.sub hyc)).intervalIntegrable _ _)
      rw [hpush] at hinc
      simp only [hξ, hsplit]
      change x t1 - x a = _ at hinc
      linarith)
    (fun s hs hpos ↦ by
      rcases eq_or_lt_of_le hs.1 with he | hlt
      · exfalso
        have : y t0 = x0 := by simp [hy, referenceActivity]
        change 0 < x s - y s at hpos
        rw [← he] at hpos
        linarith
      · have hT := htarget s ⟨hlt, hs.2⟩
        change 0 < x s - y s at hpos
        simp only [hD]
        nlinarith)
    (by
      have : y t0 = x0 := by simp [hy, referenceActivity]
      change x t0 - y t0 ≤ 0
      linarith)
  simp only [intervalIntegral.integral_zero] at hw
  change x t1 - y t1 ≤ 0 + 2 * C.noiseAllowance (.inr (.inl i)) at hw
  change x t1 ≤ y t1 + _
  linarith

/-- 04.24 (P7): on every draw of the corridor event, over [0,t]⊆[0,H], a relation whose actual
loss rate stays at least A₋>0 and actual forcing at most F₊≥0 ((N) along the actual run) is at
most max{W(0),0}e^{-A₋t}+(F₊/A₋)(1-e^{-A₋t}) plus twice its raw relation allowance b_W. -/
theorem learningRun_relation_ceiling (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (i j : Fin N) {t Am Fp : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) (hAm : 0 < Am) (hFp : 0 ≤ Fp)
    (Nloss : ∀ s ∈ Icc 0 t, Am ≤ actualLoss (C.data.toPhysicalNoiseData.globalData z) i j s)
    (Nforcing : ∀ s ∈ Icc 0 t,
      actualForcing (C.data.toPhysicalNoiseData.globalData z) i j s ≤ Fp) :
    C.coordinate z (.inl (i, j)) t ≤
      max (C.coordinate z (.inl (i, j)) 0) 0 * Real.exp (-Am * t) +
        Fp / Am * (1 - Real.exp (-Am * t)) + 2 * C.noiseAllowance (.inl (i, j)) := by
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  set W : ℝ → ℝ := fun s ↦ C.coordinate z (.inl (i, j)) s with hW
  set Wp := max (W 0) 0 with hWp
  set y : ℝ → ℝ := fun s ↦ Wp * Real.exp (-Am * s) + Fp / Am * (1 - Real.exp (-Am * s)) with hy
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inl (i, j)) with hξ
  set dr : ℝ → ℝ := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))
    with hdr
  have hWc : Continuous W := (continuous_apply _).comp G.state.continuous
  have hyd (s : ℝ) : HasDerivAt y (Fp - Am * y s) s := by
    have he : HasDerivAt (fun s ↦ Real.exp (-Am * s)) (Real.exp (-Am * s) * (-Am)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-Am)).exp
    have h2 := ((he.const_mul Wp).add
      ((he.const_mul (Fp / Am)).const_sub (Fp / Am))).congr_of_eventuallyEq
      (f₁ := y) (Filter.Eventually.of_forall fun u ↦ by simp only [hy, Pi.add_apply]; ring)
    refine h2.congr_deriv ?_
    simp only [hy]
    field_simp
    ring
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hyd s).continuousAt
  have hy0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ y s := by
    simp only [hy]
    have he0 := Real.exp_pos (-Am * s)
    have he1 : Real.exp (-Am * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hW0 : 0 ≤ Wp := le_max_right _ _
    have : 0 ≤ Fp / Am := div_nonneg hFp hAm.le
    nlinarith
  have hdri : IntervalIntegrable dr volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht
  have hfl (s : ℝ) : dr s = actualForcing G i j s - actualLoss G i j s * W s := by
    simp only [hdr, hW, LearningRun.coordinate, actualForcing, actualLoss, actualGain,
      actualPresence]
    exact assembled_writer_forcing_loss _ _ _ _ i j
  have hw := barrier_upper ht (fun s ↦ W s - y s) (fun s ↦ dr s - (Fp - Am * y s)) (fun _ ↦ 0) ξ
    (hWc.sub hyc).continuousOn
    (hdri.sub ((continuous_const.sub (continuous_const.mul hyc)).intervalIntegrable _ _))
    intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ learningRun_driver_bound C hz _ (hs.2.trans htH))
    (fun a ha ↦ by
      have hinc := physicalGlobal_increment G (.inl (i, j)) rfl ha.1 ha.2
      have hyinc : y t - y a = ∫ s in a..t, (Fp - Am * y s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hyd s)
          ((continuous_const.sub (continuous_const.mul hyc)).intervalIntegrable _ _)).symm
      have hsub : IntervalIntegrable dr volume a t :=
        physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha.1 ha.2
      have hyi : IntervalIntegrable (fun s ↦ Fp - Am * y s) volume a t :=
        (continuous_const.sub (continuous_const.mul hyc)).intervalIntegrable _ _
      have hsplit : (∫ s in a..t, (dr s - (Fp - Am * y s))) =
          (∫ s in a..t, dr s) - ∫ s in a..t, (Fp - Am * y s) :=
        intervalIntegral.integral_sub hsub hyi
      rw [hsplit]
      change W t - W a = _ at hinc
      simp only [hξ]
      linarith)
    (fun s hs hpos ↦ by
      change 0 < W s - y s at hpos
      have hys := hy0 s hs.1
      have hl := Nloss s hs
      have hf := Nforcing s hs
      have hWs : 0 ≤ W s := by linarith
      rw [hfl s]
      nlinarith)
    (by
      have : y 0 = Wp := by simp [hy]
      change W 0 - y 0 ≤ 0
      rw [this]
      exact sub_nonpos.mpr (le_max_left _ _))
  simp only [intervalIntegral.integral_zero] at hw
  change W t - y t ≤ 0 + 2 * C.noiseAllowance (.inl (i, j)) at hw
  change W t ≤ y t + _
  linarith


/-- 04.26 (R2): the value innovation N(t)=∫₀^t e^{-ηp²/2}dξ of a value coordinate whose presence p
has derivative ṗ, at its integration-by-parts value e^{-ηp(t)²/2}ξ(t)+∫₀^t ηpṗe^{-ηp²/2}ξ: a
pathwise integral, presence being of finite variation (D4). -/
def valueInnovation (η : ℝ) (p pd ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(η * p t ^ 2 / 2)) * ξ t +
    ∫ s in (0:ℝ)..t, η * p s * pd s * Real.exp (-(η * p s ^ 2 / 2)) * ξ s

/-- 04.26 (R2): with presence p differentiable after time zero (derivative ṗ), the integrating
exponent of III's one-thought rate -ηp(ṗ-p/τ) is -η(p(s)²-p(0)²)/2+(η/τ)∫₀^s p² on [0,s]. -/
theorem presence_exponent {η τ s : ℝ} (p pd : ℝ → ℝ) (hp : Continuous p) (hpd : Continuous pd)
    (hderiv : ∀ s, 0 < s → HasDerivAt p (pd s) s) (hs : 0 ≤ s) :
    ∫ u in (0:ℝ)..s, -(η * p u * (pd u - p u / τ)) =
      -(η * (p s ^ 2 - p 0 ^ 2) / 2) + η / τ * ∫ u in (0:ℝ)..s, p u ^ 2 := by
  have hsq : ∫ u in (0:ℝ)..s, p u * pd u = p s ^ 2 / 2 - p 0 ^ 2 / 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      ((hp.pow 2).div_const 2).continuousOn
    · intro x hx
      have := ((hderiv x hx.1).pow 2).div_const 2
      convert this.hasDerivWithinAt using 1
      simp
      ring
    · exact (hp.mul hpd).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun u ↦ -(η * (p u * pd u))) volume 0 s :=
    (continuous_const.mul (hp.mul hpd)).neg.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u ↦ η / τ * p u ^ 2) volume 0 s :=
    (continuous_const.mul (hp.pow 2)).intervalIntegrable _ _
  have hsum : (∫ u in (0:ℝ)..s, (-(η * (p u * pd u)) + η / τ * p u ^ 2)) =
      (∫ u in (0:ℝ)..s, -(η * (p u * pd u))) + ∫ u in (0:ℝ)..s, η / τ * p u ^ 2 :=
    intervalIntegral.integral_add hi1 hi2
  have hcongr : (∫ u in (0:ℝ)..s, -(η * p u * (pd u - p u / τ))) =
      ∫ u in (0:ℝ)..s, (-(η * (p u * pd u)) + η / τ * p u ^ 2) :=
    intervalIntegral.integral_congr fun u _ ↦ by field_simp; ring
  rw [hcongr, hsum, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hsq]
  ring

/-- 04.26 (R2): the variation-of-constants noise term of III's one-thought rate μ=-ηp(ṗ-p/τ),
e^{M(t)}ξ(t)-∫₀^t e^{M}μξ with M=∫₀μ, equals e^{ηp(0)²/2}(E(t)N(t)-∫₀^t E'N): E=e^{(η/τ)∫₀p²}
the stable kernel's inverse and N the value innovation; integration by parts, pathwise. -/
theorem value_innovation_identity {η τ t : ℝ} (p pd ξ : ℝ → ℝ) (hp : Continuous p)
    (hpd : Continuous pd) (hderiv : ∀ s, 0 < s → HasDerivAt p (pd s) s) (hξ : Continuous ξ)
    (ht : 0 ≤ t) :
    Real.exp (∫ u in (0:ℝ)..t, -(η * p u * (pd u - p u / τ))) * ξ t -
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, -(η * p u * (pd u - p u / τ))) *
          -(η * p s * (pd s - p s / τ)) * ξ s =
      Real.exp (η * p 0 ^ 2 / 2) *
        (Real.exp (η / τ * ∫ u in (0:ℝ)..t, p u ^ 2) * valueInnovation η p pd ξ t -
          ∫ s in (0:ℝ)..t, η / τ * p s ^ 2 * Real.exp (η / τ * ∫ u in (0:ℝ)..s, p u ^ 2) *
            valueInnovation η p pd ξ s) := by
  set μ : ℝ → ℝ := fun s ↦ -(η * p s * (pd s - p s / τ)) with hμ
  have hμc : Continuous μ := ((continuous_const.mul hp).mul (hpd.sub (hp.div_const τ))).neg
  set M : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, μ u with hM
  set P : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, p u ^ 2 with hP
  set g : ℝ → ℝ := fun s ↦ Real.exp (-(η * p s ^ 2 / 2)) with hg
  set E : ℝ → ℝ := fun s ↦ Real.exp (η / τ * P s) with hE
  set c0 := Real.exp (η * p 0 ^ 2 / 2) with hc0
  set h : ℝ → ℝ := fun s ↦ η * p s * pd s * g s * ξ s with hh
  set H : ℝ → ℝ := fun s ↦ ∫ u in (0:ℝ)..s, h u with hH
  set Nn : ℝ → ℝ := fun s ↦ valueInnovation η p pd ξ s with hNn
  have hNnH (s : ℝ) : Nn s = g s * ξ s + H s := rfl
  set Ep : ℝ → ℝ := fun s ↦ η / τ * p s ^ 2 * E s with hEp
  have hgc : Continuous g :=
    Real.continuous_exp.comp ((continuous_const.mul (hp.pow 2)).div_const _).neg
  have hhc : Continuous h := (((continuous_const.mul hp).mul hpd).mul hgc).mul hξ
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun u ↦
    (hμc.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have hPd (u : ℝ) : HasDerivAt P (p u ^ 2) u :=
    ((hp.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt
  have hEd (u : ℝ) : HasDerivAt E (Ep u) u := by
    have := ((hPd u).const_mul (η / τ)).exp
    convert this using 1
    simp only [hEp, hE]
    ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun u ↦ (hEd u).continuousAt
  have hEpc : Continuous Ep := (continuous_const.mul (hp.pow 2)).mul hEc
  have hHd (u : ℝ) : HasDerivAt H (h u) u := (hhc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hHc : Continuous H := continuous_iff_continuousAt.mpr fun u ↦ (hHd u).continuousAt
  have hNc : Continuous Nn := by
    have : Nn = fun s ↦ g s * ξ s + H s := funext hNnH
    rw [this]; exact (hgc.mul hξ).add hHc
  have hfactor (s : ℝ) (hs : 0 ≤ s) : Real.exp (M s) = c0 * g s * E s := by
    have hx := presence_exponent (η := η) (τ := τ) p pd hp hpd hderiv hs
    change Real.exp (∫ u in (0:ℝ)..s, μ u) = _
    rw [hx]
    simp only [hc0, hg, hE, hP, ← Real.exp_add]
    congr 1
    ring
  set Φ : ℝ → ℝ := fun u ↦ (∫ s in (0:ℝ)..u, Real.exp (M s) * μ s * ξ s) +
    c0 * (E u * H u - ∫ s in (0:ℝ)..u, Ep s * Nn s) with hΦ
  have hI1c : Continuous (fun s ↦ Real.exp (M s) * μ s * ξ s) :=
    ((Real.continuous_exp.comp hMc).mul hμc).mul hξ
  have hI2c : Continuous (fun s ↦ Ep s * Nn s) := hEpc.mul hNc
  have hΦd (u : ℝ) : HasDerivAt Φ (Real.exp (M u) * μ u * ξ u +
      c0 * (Ep u * H u + E u * h u - Ep u * Nn u)) u := by
    have h1 := (hI1c.integral_hasStrictDerivAt 0 u).hasDerivAt
    have h2 := (hI2c.integral_hasStrictDerivAt 0 u).hasDerivAt
    have h3 := ((hEd u).mul (hHd u)).sub h2
    exact h1.add (h3.const_mul c0)
  have hΦ0 : ∀ u ∈ uIcc (0:ℝ) t, Real.exp (M u) * μ u * ξ u +
      c0 * (Ep u * H u + E u * h u - Ep u * Nn u) = 0 := by
    intro u hu
    rw [uIcc_of_le ht] at hu
    rw [hfactor u hu.1, hNnH]
    simp only [hEp, hh, hμ]
    ring
  have hΦc : Continuous (fun u ↦ Real.exp (M u) * μ u * ξ u +
      c0 * (Ep u * H u + E u * h u - Ep u * Nn u)) :=
    hI1c.add (continuous_const.mul (((hEpc.mul hHc).add (hEc.mul hhc)).sub (hEpc.mul hNc)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hΦd u)
    (hΦc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_congr hΦ0, intervalIntegral.integral_zero] at hint
  have hΦzero : Φ 0 = 0 := by simp [hΦ, hH]
  have h0 : Φ t = 0 := by linarith
  simp only [hΦ] at h0
  change Real.exp (M t) * ξ t - ∫ s in (0:ℝ)..t, Real.exp (M s) * μ s * ξ s =
    c0 * (E t * Nn t - ∫ s in (0:ℝ)..t, Ep s * Nn s)
  rw [hfactor t ht, hNnH]
  linarith

/-- 04.26 (R2)–(R3): a scalar value v=v(0)+∫ηp(ṗ-p/τ)v+ξ on [0,t] (III in the one-thought class,
ξ its own innovation, ξ(0)=0), whose presence p≥0 has derivative ṗ after time zero and stays at
most p₊, and whose value innovation N=∫e^{-ηp²/2}dξ stays within b, obeys
|v(t)|≤e^{η(p₊²-p(0)²)/2}|v(0)|e^{-(η/τ)∫₀^t p²}+2e^{ηp₊²/2}b. The remainder N-∫K c N of
Z=e^{-ηp²/2}v under the stable kernel K=e^{-(η/τ)∫p²} is at most 2b. -/
theorem value_discount_bound {η τ t pp b : ℝ} (hη : 0 < η) (hτ : 0 < τ) (ht : 0 ≤ t)
    (p pd v ξ : ℝ → ℝ) (hp : Continuous p) (hpd : Continuous pd)
    (hderiv : ∀ s, 0 < s → HasDerivAt p (pd s) s) (hv : Continuous v) (hξ : Continuous ξ)
    (heq : ∀ s ∈ Icc 0 t, v s = v 0 + (∫ u in (0:ℝ)..s, η * p u * (pd u - p u / τ) * v u) + ξ s)
    (hp0 : ∀ s ∈ Icc 0 t, 0 ≤ p s) (hpp : ∀ s ∈ Icc 0 t, p s ≤ pp)
    (hN : ∀ s ∈ Icc 0 t, |valueInnovation η p pd ξ s| ≤ b) :
    |v t| ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) * |v 0| *
        Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, p s ^ 2) + 2 * Real.exp (η * pp ^ 2 / 2) * b := by
  set μ : ℝ → ℝ := fun s ↦ -(η * p s * (pd s - p s / τ)) with hμ
  have hμc : Continuous μ := ((continuous_const.mul hp).mul (hpd.sub (hp.div_const τ))).neg
  have hlv := linear_variation (W0 := v 0) ht v ξ μ (fun _ ↦ 0) (hμc.intervalIntegrable _ _)
    intervalIntegrable_const hv hξ (fun s hs ↦ by
      rw [heq s hs]
      congr 2
      apply intervalIntegral.integral_congr
      intro u _
      simp only [hμ]
      ring)
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hlv
  rw [value_innovation_identity p pd ξ hp hpd hderiv hξ ht] at hlv
  set P := ∫ u in (0:ℝ)..t, p u ^ 2 with hP
  set E : ℝ → ℝ := fun s ↦ Real.exp (η / τ * ∫ u in (0:ℝ)..s, p u ^ 2) with hE
  set Ep : ℝ → ℝ := fun s ↦ η / τ * p s ^ 2 * E s with hEp
  set Nn : ℝ → ℝ := fun s ↦ valueInnovation η p pd ξ s with hNn
  set c0 := Real.exp (η * p 0 ^ 2 / 2) with hc0
  have hMt := presence_exponent (η := η) (τ := τ) p pd hp hpd hderiv ht
  set Mt := ∫ u in (0:ℝ)..t, -(η * p u * (pd u - p u / τ)) with hMtdef
  -- the noise bracket is at most 2bE(t)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hN 0 ⟨le_rfl, ht⟩)
  have hEd (u : ℝ) : HasDerivAt E (Ep u) u := by
    have := (((hp.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul (η / τ)).exp
    convert this using 1
    simp only [hEp, hE, Pi.pow_apply]
    ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun u ↦ (hEd u).continuousAt
  have hEpc : Continuous Ep := (continuous_const.mul (hp.pow 2)).mul hEc
  have hEp0 (u : ℝ) : 0 ≤ Ep u :=
    mul_nonneg (mul_nonneg (div_pos hη hτ).le (sq_nonneg _)) (Real.exp_pos _).le
  have hintEp : ∫ s in (0:ℝ)..t, Ep s = E t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hEd u)
      (hEpc.intervalIntegrable _ _)]
    simp [hE]
  have hNmeas : Continuous Nn := by
    have hgc : Continuous (fun s ↦ Real.exp (-(η * p s ^ 2 / 2))) :=
      Real.continuous_exp.comp ((continuous_const.mul (hp.pow 2)).div_const _).neg
    have hHc : Continuous (fun s ↦ ∫ u in (0:ℝ)..s,
        η * p u * pd u * Real.exp (-(η * p u ^ 2 / 2)) * ξ u) :=
      continuous_iff_continuousAt.mpr fun u ↦ (((((continuous_const.mul hp).mul hpd).mul
        hgc).mul hξ).integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
    exact (hgc.mul hξ).add hHc
  have hnoise : |E t * Nn t - ∫ s in (0:ℝ)..t, Ep s * Nn s| ≤ 2 * b * E t := by
    have h2 : |∫ s in (0:ℝ)..t, Ep s * Nn s| ≤ ∫ s in (0:ℝ)..t, Ep s * b := by
      refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
        (intervalIntegral.integral_mono_on ht ((hEpc.mul hNmeas).abs.intervalIntegrable _ _)
          ((hEpc.mul continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hEp0 s)]
      exact mul_le_mul_of_nonneg_left (hN s hs) (hEp0 s)
    rw [intervalIntegral.integral_mul_const, hintEp] at h2
    have h1 : |E t * Nn t| ≤ E t * b := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hN t ⟨ht, le_rfl⟩) (Real.exp_pos _).le
    have h3 := abs_sub (E t * Nn t) (∫ s in (0:ℝ)..t, Ep s * Nn s)
    have : (E t - 1) * b ≤ E t * b := by nlinarith
    linarith
  have hexp1 : Real.exp (-Mt) = Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) *
      Real.exp (-(η / τ) * P) := by
    rw [← Real.exp_add, hMt]; congr 1; ring
  have hexp2 : Real.exp (-Mt) * c0 * E t = Real.exp (η * p t ^ 2 / 2) := by
    rw [hexp1]
    simp only [hc0, hE, ← Real.exp_add]
    congr 1
    ring
  have hpt := hpp t ⟨ht, le_rfl⟩
  have hpt0 := hp0 t ⟨ht, le_rfl⟩
  have hsq : p t ^ 2 ≤ pp ^ 2 := by nlinarith
  have hA : Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hB : Real.exp (η * p t ^ 2 / 2) ≤ Real.exp (η * pp ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  change v t = Real.exp (-Mt) * (v 0 + c0 * (E t * Nn t - ∫ s in (0:ℝ)..t, Ep s * Nn s)) at hlv
  rw [hlv, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp1]
    have he := Real.exp_pos (-(η / τ) * P)
    calc Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) * Real.exp (-(η / τ) * P) * |v 0|
        = Real.exp (η * (p t ^ 2 - p 0 ^ 2) / 2) * (|v 0| * Real.exp (-(η / τ) * P)) := by ring
      _ ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) * (|v 0| * Real.exp (-(η / τ) * P)) :=
          mul_le_mul_of_nonneg_right hA (mul_nonneg (abs_nonneg _) he.le)
      _ = _ := by ring
  · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-Mt) * (c0 * |E t * Nn t - ∫ s in (0:ℝ)..t, Ep s * Nn s|)
        ≤ Real.exp (-Mt) * (c0 * (2 * b * E t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnoise (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = 2 * b * (Real.exp (-Mt) * c0 * E t) := by ring
      _ = 2 * b * Real.exp (η * p t ^ 2 / 2) := by rw [hexp2]
      _ ≤ 2 * Real.exp (η * pp ^ 2 / 2) * b := by nlinarith

/-- 04.26 (R2), 04.32 (C1): along the actual run the presence rate ṗ_j of every content is
continuous in time: traces stay nonnegative, where the positive-part extension of the regular
coefficient data agrees with the data. -/
theorem actual_presence_rate_continuous (G : PhysicalGlobalData N n T Λ) (j : Fin N) :
    Continuous (fun t ↦ assembledPresenceRate G.data (G.state t) j) := by
  have hreg := extendMindData_regular G.data G.regular
  have hxr (t : ℝ) (k : Fin N) : 0 ≤ mindTrace (G.state t) k :=
    fun l ↦ (G.realPath t).property.2 k l
  have heq : (fun t ↦ assembledPresenceRate G.data (G.state t) j) =
      fun t ↦ assembledPresenceRate (extendMindData G.data) (G.state t) j := by
    funext t
    simp only [assembledPresenceRate, extendMindData, Function.comp_apply,
      positiveVector_properties.2.2.2 _ (hxr t j)]
  rw [heq]
  unfold assembledPresenceRate
  apply continuous_finsetSum
  intro l _
  apply Continuous.mul
  · apply Continuous.mul
    · exact (continuous_apply l).comp (hreg.derivative.continuous.comp
        (continuous_pi fun l ↦ (continuous_apply _).comp G.state.continuous))
    · exact continuous_const
  · exact ((continuous_apply _).comp G.state.continuous).sub
      ((continuous_apply _).comp G.state.continuous)

/-- 04.26 (R2), 04.32 (C1): along the actual run a content's presence c(r_j) is continuous. -/
theorem actual_presence_continuous (G : PhysicalGlobalData N n T Λ) (j : Fin N) :
    Continuous (actualPresence G j) :=
  presence_path_continuous G.data G.regular (fun t ↦ G.state t) G.state.continuous
    (fun t k l ↦ (G.realPath t).property.2 k l) j

/-- 04.32 (C1): III's complete surprise δ for element b at horizon a on the actual run of draw
z, with the run's own input. -/
def LearningRun.actSurprise (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (a : T) (b : Fin n)
    (t : ℝ) : ℝ :=
  assembledResidual C.data.toPhysicalNoiseData.data
    ((C.data.toPhysicalNoiseData.globalData z).input t)
    ((C.data.toPhysicalNoiseData.globalData z).state t) a b

/-- 04.26 (R2), 04.32 (C1): the part of the actual surprise forecast by the contents in M,
Σ_{j∈M}(ṗ_j-p_j/τ)v_j, on the actual run of draw z. -/
def LearningRun.actForecast (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (M : Finset (Fin N))
    (a : T) (b : Fin n) (t : ℝ) : ℝ :=
  ∑ j ∈ M, (assembledPresenceRate C.data.toPhysicalNoiseData.data
      ((C.data.toPhysicalNoiseData.globalData z).state t) j -
    actualPresence (C.data.toPhysicalNoiseData.globalData z) j t /
      C.data.toPhysicalNoiseData.data.τ a) *
    mindValue ((C.data.toPhysicalNoiseData.globalData z).state t) j b a

/-- 04.26 (R2)–(R3): the value innovation N=∫e^{-ηp²/2}dξ^v of content i's value element b at
horizon a on the actual run of draw z: p the actual presence of i, ṗ its rate, ξ^v that value
coordinate's own noise driver; its integration-by-parts value. -/
def LearningRun.valueNoise (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (b : Fin n)
    (a : T) (t : ℝ) : ℝ :=
  valueInnovation (C.data.toPhysicalNoiseData.data.η b)
    (actualPresence (C.data.toPhysicalNoiseData.globalData z) i)
    (fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data
      ((C.data.toPhysicalNoiseData.globalData z).state s) i)
    (fun s ↦ (C.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
      (.inr (.inr (.inl (i, b, a)))))
    t

/-- 04.26 (R2): with the identity surprise response, a value coordinate's complete III drift on
the actual run is its content's presence times the rate η_b times the complete surprise. -/
theorem learningRun_actual_value_drift (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ) (z : Ω) (i : Fin N)
    (b : Fin n) (a : T) (s : ℝ) :
    assembledDrift C.data.toPhysicalNoiseData.data
        ((C.data.toPhysicalNoiseData.globalData z).input s)
        ((C.data.toPhysicalNoiseData.globalData z).pulse s)
        ((C.data.toPhysicalNoiseData.globalData z).state s) (.inr (.inr (.inl (i, b, a)))) =
      actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
        C.data.toPhysicalNoiseData.data.η b * C.actSurprise z a b s := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hk]
  rfl

/-- 04.26 (R2)–(R3), on the actual run of draw z, in the one-thought class through [0,t]: with
the identity surprise response, no primary delivery to element b, no other content's value in
i's surprise and i's actual presence at most p₊, the actual value v=v_i(b,a) obeys
|v(t)|≤e^{η(p₊²-p(0)²)/2}|v(0)|e^{-(η/τ)∫₀^t p²}+2e^{ηp₊²/2}b_N whenever its value innovation N
stays within b_N on [0,t]; p, v(0) and ∫p² are the actual ones. -/
theorem learningRun_actual_value_bound (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (hpres : ∀ r : Λ → ℝ, 0 ≤ r → 0 ≤ C.data.toPhysicalNoiseData.data.presence r)
    {b : Fin n} {a : T} (hη : 0 < C.data.toPhysicalNoiseData.data.η b)
    (hτ : 0 < C.data.toPhysicalNoiseData.data.τ a) (z : Ω) (i : Fin N) {t pp bN : ℝ}
    (ht : 0 ≤ t)
    (noDelivery : ∀ s ∈ Icc 0 t, C.data.toPhysicalNoiseData.data.reward
      ((C.data.toPhysicalNoiseData.globalData z).input s) b = 0)
    (oneThought : ∀ s ∈ Icc 0 t, C.actForecast z (Finset.univ.erase i) a b s = 0)
    (presenceCap : ∀ s ∈ Icc 0 t, actualPresence (C.data.toPhysicalNoiseData.globalData z) i s ≤ pp)
    (hN : ∀ s ∈ Icc 0 t, |C.valueNoise z i b a s| ≤ bN) :
    |C.coordinate z (.inr (.inr (.inl (i, b, a)))) t| ≤
      Real.exp (C.data.toPhysicalNoiseData.data.η b *
          (pp ^ 2 - actualPresence (C.data.toPhysicalNoiseData.globalData z) i 0 ^ 2) / 2) *
        |C.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| *
        Real.exp (-(C.data.toPhysicalNoiseData.data.η b / C.data.toPhysicalNoiseData.data.τ a) *
          ∫ s in (0:ℝ)..t, actualPresence (C.data.toPhysicalNoiseData.globalData z) i s ^ 2) +
      2 * Real.exp (C.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) * bN := by
  apply value_discount_bound hη hτ ht (actualPresence (C.data.toPhysicalNoiseData.globalData z) i)
    (fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data
      ((C.data.toPhysicalNoiseData.globalData z).state s) i)
    (fun s ↦ C.coordinate z (.inr (.inr (.inl (i, b, a)))) s)
    (fun s ↦ (C.data.toPhysicalNoiseData.globalData z).driver s.toNNReal
      (.inr (.inr (.inl (i, b, a)))))
    (actual_presence_continuous _ i)
    (actual_presence_rate_continuous (C.data.toPhysicalNoiseData.globalData z) i)
    (fun s hs ↦ (physicalGlobal_presence_derivative (C.data.toPhysicalNoiseData.globalData z) hc s
      hs.le i).hasDerivAt (Ici_mem_nhds hs))
    ((continuous_apply _).comp (C.data.toPhysicalNoiseData.globalData z).state.continuous)
    ((continuous_apply _).comp ((C.data.toPhysicalNoiseData.globalData z).driver.continuous.comp
      continuous_real_toNNReal))
    (fun s hs ↦ by
      have e := physicalGlobal_coordinate_equation (C.data.toPhysicalNoiseData.globalData z) s hs.1
        (.inr (.inr (.inl (i, b, a))))
      dsimp only at e
      unfold LearningRun.coordinate
      rw [e, add_zero]
      congr 2
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      have hu' : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hs.2⟩
      dsimp only
      have hdr := learningRun_actual_value_drift C hk z i b a u
      have h1 := oneThought u hu'
      have hnd := noDelivery u hu'
      have hsurp : C.actSurprise z a b u = (assembledPresenceRate C.data.toPhysicalNoiseData.data
          ((C.data.toPhysicalNoiseData.globalData z).state u) i -
          actualPresence (C.data.toPhysicalNoiseData.globalData z) i u /
            C.data.toPhysicalNoiseData.data.τ a) *
          (C.data.toPhysicalNoiseData.globalData z).state u (.inr (.inr (.inl (i, b, a)))) := by
        unfold LearningRun.actSurprise assembledResidual
        unfold LearningRun.actForecast at h1
        rw [hnd, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        unfold actualPresence at h1
        have hgd : (C.data.toPhysicalNoiseData.globalData z).data =
            C.data.toPhysicalNoiseData.data := rfl
        rw [hgd] at h1
        rw [h1, add_zero]
        rfl
      change assembledDrift C.data.toPhysicalNoiseData.data _ _ _ _ = _
      rw [hdr, hsurp]
      ring)
    (fun s _ ↦ hpres _ (fun l ↦
      ((C.data.toPhysicalNoiseData.globalData z).realPath s).property.2 i l))
    presenceCap hN

/-- 04.26 (R2)–(R3): on every draw of the corridor event, content i's value innovation stays
within b_v(1+η∫₀^t p|ṗ|): b_v the raw allowance of the value coordinate, p≥0 the actual presence. -/
theorem learningRun_valueNoise_bound (C : LearningRun Ω N n T Λ J 𝒩)
    (hpres : ∀ r : Λ → ℝ, 0 ≤ r → 0 ≤ C.data.toPhysicalNoiseData.data.presence r)
    {b : Fin n} {a : T} (hη : 0 < C.data.toPhysicalNoiseData.data.η b) {z : Ω} (hz : z ∈ C.good)
    (i : Fin N) {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    |C.valueNoise z i b a t| ≤ C.noiseAllowance (.inr (.inr (.inl (i, b, a)))) *
      (1 + C.data.toPhysicalNoiseData.data.η b * ∫ s in (0:ℝ)..t,
        actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
          |assembledPresenceRate C.data.toPhysicalNoiseData.data
            ((C.data.toPhysicalNoiseData.globalData z).state s) i|) := by
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  set η := C.data.toPhysicalNoiseData.data.η b
  set bv := C.noiseAllowance (.inr (.inr (.inl (i, b, a))))
  set p := actualPresence G i
  set pd : ℝ → ℝ := fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data (G.state s) i
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (i, b, a))))
  have hpc := actual_presence_continuous G i
  have hpdc := actual_presence_rate_continuous G i
  have hξc : Continuous ξ :=
    (continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)
  have hp0 (s : ℝ) : 0 ≤ p s := hpres _ (fun l ↦ (G.realPath s).property.2 i l)
  have hξb (s : ℝ) (hs : s ≤ t) : |ξ s| ≤ bv := learningRun_driver_bound C hz _ (hs.trans htH)
  have hg1 (s : ℝ) : Real.exp (-(η * p s ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := hη; have := sq_nonneg (p s); nlinarith)
  have hgp (s : ℝ) := Real.exp_pos (-(η * p s ^ 2 / 2))
  have hgc : Continuous (fun s ↦ Real.exp (-(η * p s ^ 2 / 2))) :=
    Real.continuous_exp.comp ((continuous_const.mul (hpc.pow 2)).div_const _).neg
  have h1 : |Real.exp (-(η * p t ^ 2 / 2)) * ξ t| ≤ bv := by
    rw [abs_mul, abs_of_pos (hgp t)]
    calc Real.exp (-(η * p t ^ 2 / 2)) * |ξ t| ≤ 1 * |ξ t| :=
          mul_le_mul_of_nonneg_right (hg1 t) (abs_nonneg _)
      _ ≤ bv := by rw [one_mul]; exact hξb t le_rfl
  have hbv : 0 ≤ bv := (abs_nonneg _).trans (hξb t le_rfl)
  have h2 : |∫ s in (0:ℝ)..t, η * p s * pd s * Real.exp (-(η * p s ^ 2 / 2)) * ξ s| ≤
      ∫ s in (0:ℝ)..t, bv * (η * (p s * |pd s|)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (intervalIntegral.integral_mono_on ht
        (((((continuous_const.mul hpc).mul hpdc).mul hgc).mul hξc).abs.intervalIntegrable _ _)
        ((continuous_const.mul (continuous_const.mul (hpc.mul hpdc.abs))).intervalIntegrable _ _)
        fun s hs ↦ ?_)
    have e : |η * p s * pd s * Real.exp (-(η * p s ^ 2 / 2)) * ξ s| =
        η * p s * |pd s| * Real.exp (-(η * p s ^ 2 / 2)) * |ξ s| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg (hp0 s),
        abs_of_pos (hgp s)]
    rw [e]
    have hA : 0 ≤ η * p s * |pd s| := mul_nonneg (mul_nonneg hη.le (hp0 s)) (abs_nonneg _)
    have := hξb s hs.2
    calc η * p s * |pd s| * Real.exp (-(η * p s ^ 2 / 2)) * |ξ s|
        ≤ η * p s * |pd s| * 1 * bv :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hg1 s) hA) this (abs_nonneg _) (by linarith)
      _ = bv * (η * (p s * |pd s|)) := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
  unfold LearningRun.valueNoise valueInnovation
  calc |Real.exp (-(η * p t ^ 2 / 2)) * ξ t +
        ∫ s in (0:ℝ)..t, η * p s * pd s * Real.exp (-(η * p s ^ 2 / 2)) * ξ s|
      ≤ bv + bv * (η * ∫ s in (0:ℝ)..t, p s * |pd s|) := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

/-- 04.26 (R5): on the actual run a trace r_il obeys r(t)≥r(0)e^{-λ_l t} for t≥0: its D4 drift
λ_l(x_i-r) is at least -λ_l r because activity is nonnegative. -/
theorem actual_trace_lower (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ) {t : ℝ}
    (ht : 0 ≤ t) :
    mindTrace (G.state 0) i l * Real.exp (-(G.data.rate l) * t) ≤ mindTrace (G.state t) i l := by
  set lr := G.data.rate l with hlr
  have hl0 : 0 ≤ lr := G.rate_nonneg l
  let f : ℝ → ℝ := fun s ↦ Real.exp (lr * s) * mindTrace (G.state s) i l
  have hcont : Continuous (fun s ↦ mindTrace (G.state s) i l) :=
    (continuous_apply _).comp G.state.continuous
  have hfc : ContinuousOn f (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).continuousOn
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc 0 t)) :
      HasDerivWithinAt f (Real.exp (lr * x) * (lr * mindActivity (G.state x) i))
        (interior (Icc 0 t)) x := by
    rw [interior_Icc] at hx
    have hr := (physicalGlobal_trace_derivative G x hx.1.le i l).hasDerivAt (Ici_mem_nhds hx.1)
    have he : HasDerivAt (fun s ↦ Real.exp (lr * s)) (Real.exp (lr * x) * lr) x := by
      simpa using ((hasDerivAt_id x).const_mul lr).exp
    apply HasDerivAt.hasDerivWithinAt
    convert he.mul hr using 1
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hfc hderiv (by
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hl0 (((physicalGlobal_coordinate_fields G).2 x hx.1.le).1 i)))
  have h := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [f, mul_zero, Real.exp_zero, one_mul] at h
  have hinv : Real.exp (-lr * t) * Real.exp (lr * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hpos := Real.exp_pos (-lr * t)
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, hinv, one_mul] at h2
  linarith

/-- 04.26 (R4)–(R6): on a set A of draws, an actual attention score of content i strictly below
the attention bar from `finish` through H excludes every actual IV selection of i at or after
`finish`, every native slot included. -/
theorem learningRun_focus_excluded_actual (C : LearningRun Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N)
    {finish : ℝ}
    (actualEnd : ∀ z ∈ A, ∀ t ∈ Icc finish (C.horizon : ℝ),
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i t <
        C.data.reads.attentionBar) :
    ∀ z ∈ A, ∀ k t, finish ≤ t → ((C.focus z).search k).event ≠ some (t, i) := by
  intro z hz k t ht he
  have ha := ((C.focus z).search k).attained t i he
  have hq : C.data.reads.attentionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i t := by
    have h := ha.2.2
    change 0 ≤ C.data.reads.guards true _ i at h
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true, le_min_iff,
      sub_nonneg] at h
    exact h.2
  have hr := actualEnd z hz t ⟨ht, ha.2.1⟩
  linarith

/-- 04.26 (R6): all-slot exclusion of i from `finish` makes its actual focus pulse vanish from
finish+ρ through H on the same draws. -/
theorem learningRun_focus_pulse_end_actual (C : LearningRun Ω N n T Λ J 𝒩) (A : Set Ω) (i : Fin N)
    {finish : ℝ}
    (actualEnd : ∀ z ∈ A, ∀ t ∈ Icc finish (C.horizon : ℝ),
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i t <
        C.data.reads.attentionBar) :
    ∀ z ∈ A, ∀ t ∈ Icc 0 (C.horizon : ℝ), finish + C.data.pause true ≤ t →
      (C.data.toPhysicalNoiseData.globalData z).pulse t i = 0 := by
  intro z hz t ht hend
  rw [physicalGlobal_native_focus_field _ C.horizon t ht i]
  change nativeFocusPulse (C.focus z) t i = 0
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨k, s, he, _, hp⟩
  change t < s + C.data.pause true at hp
  have hs : finish ≤ s := by linarith
  exact learningRun_focus_excluded_actual C A i actualEnd z hz k s hs he

/-- 04.26 (R3)–(R6), on the actual run of draw z, in the one-thought class through [0,H]: the
identity surprise response, no primary delivery to b, presence the single trace r_il with rate
λ>0, no other content's value in i's surprise, the attention read Y=x+ζv, activity at most x₊,
presence at most p₊, start presence at least C₀≥0 and start value at most V₀, all actual; the
value innovation within b_N; (R6) 0<Q<C₀²/(2λ); (R4)
|ζ|e^{η(p₊²-C₀²)/2}V₀e^{-(η/τ)Q}+x₊+|ζ|·2e^{ηp₊²/2}b_N≤ι-γ. Then from t_end=-(1/2λ)log(1-2λQ/C₀²)
through H the actual attention score is at most ι-γ. -/
theorem learningRun_actual_attention_end (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (hpres : ∀ r : Λ → ℝ, 0 ≤ r → 0 ≤ C.data.toPhysicalNoiseData.data.presence r)
    {b : Fin n} {a : T} (hη : 0 < C.data.toPhysicalNoiseData.data.η b)
    (hτ : 0 < C.data.toPhysicalNoiseData.data.τ a) (z : Ω) (i : Fin N) (l : Λ)
    (hlr : 0 < C.data.toPhysicalNoiseData.data.rate l) {ζ xp pp C0 V0 Q γ bN : ℝ} (hC0 : 0 ≤ C0)
    (noDelivery : ∀ s ∈ Icc 0 (C.horizon : ℝ), C.data.toPhysicalNoiseData.data.reward
      ((C.data.toPhysicalNoiseData.globalData z).input s) b = 0)
    (presenceTrace : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      actualPresence (C.data.toPhysicalNoiseData.globalData z) i s =
        mindTrace ((C.data.toPhysicalNoiseData.globalData z).state s) i l)
    (attentionRead : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i s =
        C.coordinate z (.inr (.inl i)) s + ζ * C.coordinate z (.inr (.inr (.inl (i, b, a)))) s)
    (activityCap : ∀ s ∈ Icc 0 (C.horizon : ℝ), C.coordinate z (.inr (.inl i)) s ≤ xp)
    (presenceCap : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      actualPresence (C.data.toPhysicalNoiseData.globalData z) i s ≤ pp)
    (presenceStart : C0 ≤ actualPresence (C.data.toPhysicalNoiseData.globalData z) i 0)
    (valueStart : |C.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| ≤ V0)
    (oneThought : ∀ s ∈ Icc 0 (C.horizon : ℝ), C.actForecast z (Finset.univ.erase i) a b s = 0)
    (hN : ∀ s ∈ Icc 0 (C.horizon : ℝ), |C.valueNoise z i b a s| ≤ bN)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.data.toPhysicalNoiseData.data.rate l))
    (R4 : |ζ| * Real.exp (C.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) * V0 *
        Real.exp (-(C.data.toPhysicalNoiseData.data.η b /
          C.data.toPhysicalNoiseData.data.τ a) * Q) +
        xp + |ζ| * (2 * Real.exp (C.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) * bN) ≤
          C.data.reads.attentionBar - γ) :
    ∀ t ∈ Icc (-(1 / (2 * C.data.toPhysicalNoiseData.data.rate l)) *
        Real.log (1 - 2 * C.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2)) (C.horizon : ℝ),
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.attention z i t ≤
        C.data.reads.attentionBar - γ := by
  intro t ht
  set lr := C.data.toPhysicalNoiseData.data.rate l
  set η := C.data.toPhysicalNoiseData.data.η b
  set τ := C.data.toPhysicalNoiseData.data.τ a
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  have hC0p : 0 < C0 := by
    by_contra h
    have : C0 = 0 := le_antisymm (not_lt.mp h) hC0
    rw [this] at hQC
    simp at hQC
    linarith
  have harg : 0 < 1 - 2 * lr * Q / C0 ^ 2 := by
    have : 2 * lr * Q / C0 ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * lr)).mp hQC
      linarith
    linarith
  have ht0 : 0 ≤ t := by
    have hl : Real.log (1 - 2 * lr * Q / C0 ^ 2) ≤ 0 := Real.log_nonpos harg.le (by
      have : 0 ≤ 2 * lr * Q / C0 ^ 2 := by positivity
      linarith)
    have : 0 ≤ -(1 / (2 * lr)) * Real.log (1 - 2 * lr * Q / C0 ^ 2) := by
      have : 0 < 1 / (2 * lr) := by positivity
      nlinarith
    linarith [ht.1]
  have htH := ht.2
  -- (R5): actual exposure ∫₀^t p² ≥ Q
  have hlower : ∀ s ∈ Icc 0 t, C0 ^ 2 * Real.exp (-2 * lr * s) ≤ actualPresence G i s ^ 2 := by
    intro s hs
    have hsH : s ∈ Icc 0 (C.horizon : ℝ) := ⟨hs.1, hs.2.trans htH⟩
    have htr := actual_trace_lower G i l hs.1
    rw [← presenceTrace s hsH, ← presenceTrace 0 ⟨le_rfl, C.horizon.coe_nonneg⟩] at htr
    have h1 : C0 * Real.exp (-lr * s) ≤ actualPresence G i s :=
      (mul_le_mul_of_nonneg_right presenceStart (Real.exp_pos _).le).trans htr
    have h2 : 0 ≤ C0 * Real.exp (-lr * s) := mul_nonneg hC0 (Real.exp_pos _).le
    have h3 : (C0 * Real.exp (-lr * s)) ^ 2 = C0 ^ 2 * Real.exp (-2 * lr * s) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [← h3]
    exact pow_le_pow_left₀ h2 h1 2
  have hexposure : Q ≤ ∫ s in (0:ℝ)..t, actualPresence G i s ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun s ↦ C0 ^ 2 * Real.exp (-2 * lr * s)) (g := fun s ↦ actualPresence G i s ^ 2) ht0
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        continuous_id))).intervalIntegrable _ _)
      (((actual_presence_continuous G i).pow 2).intervalIntegrable _ _) hlower
    rw [exposure_integral hlr] at hm
    have he : Real.exp (-2 * lr * t) ≤ 1 - 2 * lr * Q / C0 ^ 2 := by
      have : -2 * lr * t ≤ Real.log (1 - 2 * lr * Q / C0 ^ 2) := by
        have h1 := ht.1
        have : 0 < 1 / (2 * lr) := by positivity
        field_simp at h1 ⊢
        nlinarith
      calc Real.exp (-2 * lr * t) ≤ Real.exp (Real.log (1 - 2 * lr * Q / C0 ^ 2)) :=
            Real.exp_le_exp.mpr this
        _ = _ := Real.exp_log harg
    have : Q ≤ C0 ^ 2 * (1 - Real.exp (-2 * lr * t)) / (2 * lr) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * lr * Q / C0 ^ 2 * C0 ^ 2 = 2 * lr * Q := by field_simp
      nlinarith
    linarith
  -- (R3) on the actual run, and the read
  have hv := learningRun_actual_value_bound C hk hc hpres hη hτ z i ht0
    (fun s hs ↦ noDelivery s ⟨hs.1, hs.2.trans htH⟩)
    (fun s hs ↦ oneThought s ⟨hs.1, hs.2.trans htH⟩)
    (fun s hs ↦ presenceCap s ⟨hs.1, hs.2.trans htH⟩) (fun s hs ↦ hN s ⟨hs.1, hs.2.trans htH⟩)
  have hA : Real.exp (η * (pp ^ 2 - actualPresence G i 0 ^ 2) / 2) ≤
      Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    have : C0 ^ 2 ≤ actualPresence G i 0 ^ 2 := pow_le_pow_left₀ hC0 presenceStart 2
    nlinarith
  have hE : Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, actualPresence G i s ^ 2) ≤
      Real.exp (-(η / τ) * Q) := by
    apply Real.exp_le_exp.mpr
    have : 0 < η / τ := div_pos hη hτ
    nlinarith
  have hvb : |C.coordinate z (.inr (.inr (.inl (i, b, a)))) t| ≤
      Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) * V0 * Real.exp (-(η / τ) * Q) +
        2 * Real.exp (η * pp ^ 2 / 2) * bN := by
    have hV0 : 0 ≤ V0 := (abs_nonneg _).trans valueStart
    have h1 : Real.exp (η * (pp ^ 2 - actualPresence G i 0 ^ 2) / 2) *
        |C.coordinate z (.inr (.inr (.inl (i, b, a)))) 0| *
        Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, actualPresence G i s ^ 2) ≤
        Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) * V0 * Real.exp (-(η / τ) * Q) :=
      mul_le_mul (mul_le_mul hA valueStart (abs_nonneg _) (Real.exp_pos _).le) hE
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hV0)
    linarith
  have hread := attentionRead t ⟨ht0, htH⟩
  have hx := activityCap t ⟨ht0, htH⟩
  have hzv : ζ * C.coordinate z (.inr (.inr (.inl (i, b, a)))) t ≤
      |ζ| * |C.coordinate z (.inr (.inr (.inl (i, b, a)))) t| := by
    rw [← abs_mul]; exact le_abs_self _
  have := mul_le_mul_of_nonneg_left hvb (abs_nonneg ζ)
  rw [hread]
  nlinarith

/-- 04.32 (C1): with the identity response, on the actual run of draw z, a value coordinate whose
start is zero is at η(∫₀^{T_F}p F_M+∫₀^{T_F}p(δ-F_M))+ξ(T_F) at T_F, F_M the money forecast and ξ
its own innovation; afterwards it changes by η∫p δ plus its innovation increment. -/
theorem learningRun_actual_trained_value (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ)
    (z : Ω) (i : Fin N) (M : Finset (Fin N)) (b : Fin n) (a : T)
    (hη : 0 < C.data.toPhysicalNoiseData.data.η b) {TF t : ℝ} (hTF : 0 ≤ TF) (ht : TF ≤ t)
    (h0 : C.coordinate z (.inr (.inr (.inl (i, b, a)))) 0 = 0) :
    IntervalIntegrable (fun s ↦ actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
      C.actSurprise z a b s) volume 0 t ∧
    IntervalIntegrable (fun s ↦ actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
      C.actForecast z M a b s) volume 0 t ∧
    C.coordinate z (.inr (.inr (.inl (i, b, a)))) TF = C.data.toPhysicalNoiseData.data.η b *
        ((∫ s in (0:ℝ)..TF, actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
            C.actForecast z M a b s) +
          ∫ s in (0:ℝ)..TF, actualPresence (C.data.toPhysicalNoiseData.globalData z) i s *
            (C.actSurprise z a b s - C.actForecast z M a b s)) +
        (C.data.toPhysicalNoiseData.globalData z).driver TF.toNNReal
          (.inr (.inr (.inl (i, b, a)))) ∧
    C.coordinate z (.inr (.inr (.inl (i, b, a)))) t -
        C.coordinate z (.inr (.inr (.inl (i, b, a)))) TF =
      C.data.toPhysicalNoiseData.data.η b * (∫ s in TF..t,
          actualPresence (C.data.toPhysicalNoiseData.globalData z) i s * C.actSurprise z a b s) +
        ((C.data.toPhysicalNoiseData.globalData z).driver t.toNNReal
            (.inr (.inr (.inl (i, b, a)))) -
          (C.data.toPhysicalNoiseData.globalData z).driver TF.toNNReal
            (.inr (.inr (.inl (i, b, a))))) := by
  have hdrift (s : ℝ) := learningRun_actual_value_drift C hk z i b a s
  set G := C.data.toPhysicalNoiseData.globalData z with hG
  set η := C.data.toPhysicalNoiseData.data.η b with hηdef
  have hPS (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable
      (fun s ↦ actualPresence G i s * C.actSurprise z a b s) volume u v := by
    have hd := physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (i, b, a)))) hu huv
    refine (hd.const_mul η⁻¹).congr (fun s _ ↦ ?_)
    change η⁻¹ * assembledDrift C.data.toPhysicalNoiseData.data _ _ _ _ = _
    rw [hdrift s]
    field_simp
  have hFc : Continuous (C.actForecast z M a b) := by
    unfold LearningRun.actForecast
    apply continuous_finsetSum
    intro j _
    exact ((actual_presence_rate_continuous G j).sub
      ((actual_presence_continuous G j).div_const _)).mul
      ((continuous_apply _).comp G.state.continuous)
  have hPF : IntervalIntegrable (fun s ↦ actualPresence G i s * C.actForecast z M a b s)
      volume 0 t := ((actual_presence_continuous G i).mul hFc).intervalIntegrable _ _
  have hinc (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      C.coordinate z (.inr (.inr (.inl (i, b, a)))) v -
        C.coordinate z (.inr (.inr (.inl (i, b, a)))) u =
      η * (∫ s in u..v, actualPresence G i s * C.actSurprise z a b s) +
        (G.driver v.toNNReal (.inr (.inr (.inl (i, b, a)))) -
          G.driver u.toNNReal (.inr (.inr (.inl (i, b, a))))) := by
    have h := physicalGlobal_increment G (.inr (.inr (.inl (i, b, a)))) rfl hu huv
    have heq : (∫ s in u..v, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (i, b, a))))) = η * ∫ s in u..v, actualPresence G i s *
          C.actSurprise z a b s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      change assembledDrift C.data.toPhysicalNoiseData.data _ _ _ _ = _
      rw [hdrift s]
      ring
    unfold LearningRun.coordinate
    rw [h, heq]
  refine ⟨hPS 0 t le_rfl (hTF.trans ht), hPF, ?_, hinc TF t hTF ht⟩
  have h1 := hinc 0 TF le_rfl hTF
  rw [h0, sub_zero] at h1
  have hd0 : G.driver (0:ℝ).toNNReal (.inr (.inr (.inl (i, b, a)))) = 0 := by
    rw [Real.toNNReal_zero, G.driver_zero]; rfl
  rw [h1, hd0, sub_zero]
  have hPF' : IntervalIntegrable (fun s ↦ actualPresence G i s * C.actForecast z M a b s)
      volume 0 TF := ((actual_presence_continuous G i).mul hFc).intervalIntegrable _ _
  have hPSF : IntervalIntegrable (fun s ↦ actualPresence G i s *
      (C.actSurprise z a b s - C.actForecast z M a b s)) volume 0 TF :=
    ((hPS 0 TF le_rfl hTF).sub hPF').congr (fun s _ ↦ by ring)
  rw [← intervalIntegral.integral_add hPF' hPSF]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  ring

/-- 04.26: from a corridor event of mass at least 1-ε, the draws on which a further pathwise bound
holds have mass at least 1-ε minus the mass of the event's draws on which it fails. -/
theorem good_split_mass {μ : Measure Ω} [IsProbabilityMeasure μ] (good A : Set Ω) {ε : ℝ}
    (hgood : 1 - ε ≤ μ.real good) :
    1 - ε - μ.real {z | z ∈ good ∧ z ∉ A} ≤ μ.real (good ∩ A) := by
  have hsub : good ⊆ (good ∩ A) ∪ {z | z ∈ good ∧ z ∉ A} := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have h1 := measureReal_mono (μ := μ) hsub
  have h2 := measureReal_union_le (μ := μ) (good ∩ A) {z | z ∈ good ∧ z ∉ A}
  linarith

end
end MindFormal
