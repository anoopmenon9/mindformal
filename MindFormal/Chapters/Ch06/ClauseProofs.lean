import MindFormal.Chapters.Ch06.Quorum
import MindFormal.Chapters.Ch06.SearchMeans
import MindFormal.Chapters.Ch06.BreakReach
import MindFormal.Chapters.Ch05.ClauseProofs
import MindFormal.Chapters.Ch04.LearningWindows
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The definitions, lemmas and general forms (`…_general`, for any case of noise) that
chapter 6's clause theorems in `Chapters/Ch06` use. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-! ### 11.11: the probability envelope and its time version -/

/-- 11.11 (SE1): the actual complete target of content i on the constructed global run at
time t, with the actual world input, native focus pulse and full state. -/
def actualTarget (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) (z : Ω) (t : ℝ) : ℝ :=
  normalizedTarget S.data.activity.σ S.data.activity.g ((S.globalData z).J t) i

/-- 11.11 (SE1): on [0,H] the finite coupled response's complete target is the global run's
actual complete target. -/
theorem global_scalarTarget (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) {t : ℝ}
    (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin N) :
    (G.toFinite H).scalarTarget (G.toFinite H).coupledHistory i t =
      normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i := by
  unfold PhysicalCouplingData.scalarTarget PhysicalGlobalData.J
  have hq : historyPulse ((G.toFinite H).pause true) ((G.toFinite H).coupledHistory true).val t =
      G.pulse t := funext fun j ↦ (physicalGlobal_pulse_eq G H t ht j).symm
  rw [hq, ← physicalGlobal_input_eq G H t ht, physicalGlobal_state_eq G H t ht]
  rfl

/-- 11.11 (SE14): the actual uncensored first time content i's activity reaches a, infinite
when it never does. -/
def awarenessTime (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) (a : ℝ) (z : Ω) : ℝ≥0∞ :=
  scalarGlobalHit a ⟨fun t ↦ ((S.globalData z).state t) (.inr (.inl i)), by fun_prop⟩

/-- 11.11 (SE14): the awareness time is at most t exactly when the activity reaches a in
[0,t]. -/
theorem awarenessTime_le_iff (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) (a : ℝ)
    (z : Ω) (t : ℝ≥0) :
    awarenessTime S i a z ≤ t ↔
      ∃ s ∈ Icc 0 (t : ℝ), a ≤ mindActivity ((S.globalData z).state s) i := by
  rw [awarenessTime, scalarGlobalHit_le_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,⟨s.coe_nonneg,hs⟩,h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨⟨s,hs.1⟩,hs.2,h⟩

/-- 11.11 (SE14): the awareness time is measurable; its sublevel events are hit events on
compact horizons. -/
theorem awarenessTime_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) (a : ℝ) :
    Measurable (awarenessTime S i a) := by
  apply measurable_of_Iic
  intro x
  by_cases hx : x = ⊤
  · subst hx
    simp
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ≥0, x = y := ⟨x.toNNReal, (ENNReal.coe_toNNReal hx).symm⟩
    have he : awarenessTime S i a ⁻¹' Iic (y : ℝ≥0∞) =
        {z | scalarHit a (actualScalarPath S y i z)} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      rw [awarenessTime_le_iff, scalarHit_iff_extension y.coe_nonneg]
      apply exists_congr
      intro s
      apply and_congr_right
      intro hs
      rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs]
      rfl
    rw [he]
    exact scalarHit_measurable (actualScalarPath_measurable S _ i) a

/-- 11.11 (SE14): the tail formula for a measurable random time in [0,∞]:
E τ = ∫_0^∞ Pr{τ > t} dt, infinite values included. -/
theorem lintegral_ennreal_tail {μ : Measure Ω} [SFinite μ] (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) :
    ∫⁻ z, τ z ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {z | ENNReal.ofReal t < τ z} := by
  have hset (z : Ω) : MeasurableSet {t : ℝ | ENNReal.ofReal t < τ z} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hpt (z : Ω) : τ z = ∫⁻ t in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < τ z}.indicator 1 t := by
    rw [lintegral_indicator_one (hset z), Measure.restrict_apply (hset z)]
    by_cases h : τ z = ⊤
    · have he : {t : ℝ | ENNReal.ofReal t < τ z} ∩ Ioi 0 = Ioi 0 := by
        ext t
        simp [h]
      rw [he, Real.volume_Ioi, h]
    · have he : {t : ℝ | ENNReal.ofReal t < τ z} ∩ Ioi 0 = Ioo 0 (τ z).toReal := by
        ext t
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le h).mp h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le h).mpr h2, h1⟩
      rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal h]
  have hjoint : Measurable (Function.uncurry fun (z : Ω) (t : ℝ) ↦
      {t : ℝ | ENNReal.ofReal t < τ z}.indicator (1 : ℝ → ℝ≥0∞) t) := by
    have hs : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 < τ p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hτ.comp measurable_fst)
    have he : (Function.uncurry fun (z : Ω) (t : ℝ) ↦
        {t : ℝ | ENNReal.ofReal t < τ z}.indicator (1 : ℝ → ℝ≥0∞) t) =
        {p : Ω × ℝ | ENNReal.ofReal p.2 < τ p.1}.indicator 1 := by
      funext p
      simp [Set.indicator, Function.uncurry]
    rw [he]
    exact measurable_one.indicator hs
  calc ∫⁻ z, τ z ∂μ = ∫⁻ z, (∫⁻ t in Ioi (0:ℝ),
        {t : ℝ | ENNReal.ofReal t < τ z}.indicator 1 t) ∂μ := by
        congr 1
        funext z
        exact hpt z
    _ = ∫⁻ t in Ioi (0:ℝ), (∫⁻ z, {t : ℝ | ENNReal.ofReal t < τ z}.indicator 1 t ∂μ) :=
        lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ t in Ioi (0:ℝ), μ {z | ENNReal.ofReal t < τ z} := by
        congr 1
        funext t
        have he : (fun z ↦ {t : ℝ | ENNReal.ofReal t < τ z}.indicator (1 : ℝ → ℝ≥0∞) t) =
            {z | ENNReal.ofReal t < τ z}.indicator 1 := by
          funext z
          simp [Set.indicator]
        rw [he, lintegral_indicator_one (measurableSet_lt measurable_const hτ)]

/-- For any case of noise. At the constant case this theorem is `result_11_11_clause_2`. -/
theorem result_11_11_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    (a : ℝ) (Plow Phigh : ℝ → ℝ)
    (bounds : ∀ t : ℝ, 0 ≤ t →
      Plow t ≤ experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
        a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i} ∧
      experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
        a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i} ≤
        Phigh t)
    (π : ℝ) :
    let τ := awarenessTime experiment.data.toPhysicalNoiseData i a
    let F := fun t : ℝ ↦ experiment.data.μ.real {z | ∃ s ∈ Icc 0 t,
      a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i}
    (∫⁻ t in Ioi 0, ENNReal.ofReal (1 - Phigh t)) ≤ ∫⁻ z, τ z ∂experiment.data.μ ∧
    ∫⁻ z, τ z ∂experiment.data.μ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (1 - Plow t) ∧
    (⨅ (t : ℝ≥0) (_ : π ≤ Phigh t), (t : ℝ≥0∞)) ≤ ⨅ (t : ℝ≥0) (_ : π ≤ F t), (t : ℝ≥0∞) ∧
    (⨅ (t : ℝ≥0) (_ : π ≤ F t), (t : ℝ≥0∞)) ≤ ⨅ (t : ℝ≥0) (_ : π ≤ Plow t), (t : ℝ≥0∞) := by
  intro τ F
  have hP : IsProbabilityMeasure experiment.data.μ := experiment.ground.probability
  have hτ : Measurable τ := awarenessTime_measurable _ i a
  have hev (t : ℝ) (ht : 0 ≤ t) : {z | τ z ≤ ENNReal.ofReal t} = {z | ∃ s ∈ Icc 0 t,
      a ≤ mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state s) i} := by
    ext z
    change awarenessTime _ i a z ≤ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) ↔ _
    rw [awarenessTime_le_iff, Real.coe_toNNReal t ht]
    rfl
  have htail (t : ℝ) (ht : 0 < t) : experiment.data.μ {z | ENNReal.ofReal t < τ z} =
      ENNReal.ofReal (1 - F t) := by
    have hc : {z | ENNReal.ofReal t < τ z} = {z | τ z ≤ ENNReal.ofReal t}ᶜ := by
      ext z
      simp
    have hm : MeasurableSet {z | τ z ≤ ENNReal.ofReal t} := measurableSet_le hτ measurable_const
    rw [hc, ← ofReal_measureReal (measure_ne_top _ _), probReal_compl_eq_one_sub hm, hev t ht.le]
  rw [lintegral_ennreal_tail τ hτ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    rw [htail t ht]
    exact ENNReal.ofReal_le_ofReal (by linarith [(bounds t (le_of_lt ht)).2])
  · apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    rw [htail t ht]
    exact ENNReal.ofReal_le_ofReal (by linarith [(bounds t (le_of_lt ht)).1])
  · exact le_iInf₂ fun t ht ↦ iInf₂_le t (ht.trans (bounds t t.coe_nonneg).2)
  · exact le_iInf₂ fun t ht ↦ iInf₂_le t (ht.trans (bounds t t.coe_nonneg).1)

/-! ### 11.10: the reference rate test, loss and return -/

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- 11.10 (SW6): the complete transformed input of content i along a verified continuing
reference, with its own input and binary mode. -/
def LearningReference.useful (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) i

/-- 11.10 (SW6): the rest of the pool for content i: the floor and every other content's
complete transformed input. -/
def LearningReference.rest (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  d.activity.σ + ∑ j ∈ Finset.univ.erase i,
    assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) j

theorem LearningReference.useful_nonneg (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    0 ≤ R.useful i s := d.transform.nonneg _

theorem LearningReference.rest_pos (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    0 < R.rest i s :=
  add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)

/-- 11.10 (SW6): the complete target is the clipped share of useful input in the pool. -/
theorem LearningReference.target_share (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    R.target i s = max (R.useful i s / (R.useful i s + R.rest i s) - d.activity.g) 0 := by
  unfold LearningReference.target normalizedTarget LearningReference.useful
    LearningReference.rest pool
  congr 3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- 11.10 (SW6): at a clipping edge f(t)=0 the positive part of a differentiable f has right
derivative max f' 0. -/
theorem max_zero_right_deriv {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t = 0) :
    HasDerivWithinAt (fun s ↦ max (f s) 0) (max f' 0) (Ici t) t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have hl := (hasDerivAt_iff_isLittleO.mp hf).mono (nhdsWithin_le_nhds (s := Ici t))
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hl
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : 0 ≤ s - t := sub_nonneg.mpr hs
  have hm : (s - t) • max f' 0 = max ((s - t) • f') 0 := by
    simp only [smul_eq_mul]
    rw [mul_max_of_nonneg _ _ hst, mul_zero]
  simp only [h0, max_self, sub_zero, hm, one_mul, Real.norm_eq_abs]
  exact abs_max_sub_max_le_abs _ _ _

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_2`. -/
theorem result_11_10_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N) (need : ℝ)
    {t dJ dL : ℝ} (hJ : HasDerivAt (R.useful i) dJ t) (hL : HasDerivAt (R.rest i) dL t)
    (hpos : 0 < R.useful i t) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let Jt := R.useful i t
    let Lt := R.rest i t
    let rate := Jt * Lt / (Jt + Lt) ^ 2 * (dJ / Jt - dL / Lt)
    (g < Jt / (Jt + Lt) → HasDerivAt (fun s ↦ R.target i s - need) rate t ∧
        (0 < rate ↔ dL / Lt < dJ / Jt) ∧ (rate < 0 ↔ dJ / Jt < dL / Lt)) ∧
    (Jt / (Jt + Lt) < g → HasDerivAt (fun s ↦ R.target i s - need) 0 t) ∧
    (Jt / (Jt + Lt) = g →
      HasDerivWithinAt (fun s ↦ R.target i s - need) (max rate 0) (Ici t) t) ∧
    (∀ q, 0 < q → q < 1 → HasDerivAt
      (fun s ↦ Real.log ((1 - q) * R.useful i s / (q * R.rest i s))) (dJ / Jt - dL / Lt) t) ∧
    (0 < need → g + need < 1 →
      (0 < Real.log ((1 - (g + need)) * Jt / ((g + need) * Lt)) ↔ need < R.target i t)) := by
  intro g Jt Lt rate
  have hLp : 0 < R.rest i t := R.rest_pos i t
  have hshare := useful_share_derivative (R.useful i) (R.rest i) hJ hL hpos hLp
  have hcont : ContinuousAt (fun s ↦ R.useful i s / (R.useful i s + R.rest i s)) t :=
    hshare.continuousAt
  have htar : (fun s ↦ R.target i s - need) =
      fun s ↦ max (R.useful i s / (R.useful i s + R.rest i s) - g) 0 - need := by
    funext s
    rw [R.target_share i s]
  have hc : 0 < Jt * Lt / (Jt + Lt) ^ 2 :=
    div_pos (mul_pos hpos hLp) (sq_pos_of_pos (add_pos hpos hLp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hg
    refine ⟨?_, useful_share_slope_sign hpos hLp, ?_⟩
    · rw [htar]
      have hev : ∀ᶠ s in 𝓝 t, g < R.useful i s / (R.useful i s + R.rest i s) :=
        hcont.eventually (lt_mem_nhds hg)
      have hd := (hshare.sub_const g).sub_const need
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      rw [max_eq_left (by linarith)]
    · change Jt * Lt / (Jt + Lt) ^ 2 * (dJ / Jt - dL / Lt) < 0 ↔ _
      rw [mul_neg_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · linarith
        · linarith
      · intro h
        exact Or.inl ⟨hc, by linarith⟩
  · intro hg
    rw [htar]
    have hev : ∀ᶠ s in 𝓝 t, R.useful i s / (R.useful i s + R.rest i s) < g :=
      hcont.eventually (gt_mem_nhds hg)
    refine (hasDerivAt_const t (0 - need)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [max_eq_right (by linarith)]
  · intro hg
    rw [htar]
    have hf : HasDerivAt (fun s ↦ R.useful i s / (R.useful i s + R.rest i s) - g) rate t :=
      hshare.sub_const g
    have h0 : R.useful i t / (R.useful i t + R.rest i t) - g = 0 := by
      change Jt / (Jt + Lt) - g = 0
      rw [hg]
      ring
    exact (max_zero_right_deriv hf h0).sub_const need
  · intro q hq hq1
    exact log_reserve_derivative (R.useful i) (R.rest i) hJ hL hpos hLp hq hq1
  · intro hn hq1
    rw [R.target_share i t]
    exact reserve_target_sign hpos hLp hn
      (by linarith [experiment.data.toPhysicalNoiseData.data.activity.g_pos]) hq1

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_4`. -/
theorem result_11_10_clause_4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need Hb Jlo Jhi Ilo Ihi Elo Ehi χlo χhi : ℝ}
    (hn : 0 < need) (hq : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    (hElo : 0 ≤ Elo) (hEhi : 0 ≤ Ehi)
    (hχlo : 0 < χlo) (hχhi : 0 < χhi)
    (envelope : ∀ t ∈ Icc 0 Hb, Jlo ≤ R.useful i t ∧ R.useful i t ≤ Jhi ∧
      Ilo + Elo * Real.exp (-χhi * t) ≤ R.rest i t ∧
      R.rest i t ≤ Ihi + Ehi * Real.exp (-χlo * t)) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let Sm := (1 - ϑ) * Jlo / ϑ - Ihi
    let Sp := (1 - ϑ) * Jhi / ϑ - Ilo
    (0 < Sm → ∀ t ∈ Icc 0 Hb, max 0 (Real.log (Ehi / Sm)) / χlo < t → need < R.target i t) ∧
    (0 < Sp → ∀ t ∈ Icc 0 Hb, t < max 0 (Real.log (Elo / Sp)) / χhi → R.target i t ≤ need) ∧
    (Sp ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) := by
  intro ϑ Sm Sp
  have hg := experiment.data.toPhysicalNoiseData.data.activity.g_pos
  have hϑ : 0 < ϑ := by positivity
  have hϑ1 : 0 < 1 - ϑ := by linarith
  have key (t : ℝ) : need < R.target i t ↔
      0 < (1 - ϑ) * R.useful i t - ϑ * R.rest i t := by
    rw [R.target_share i t]
    exact signed_reserve_target (R.useful_nonneg i t) (R.rest_pos i t) hn
  refine ⟨?_, ?_, ?_⟩
  · intro hS t ht hlt
    obtain ⟨h1, -, -, h4⟩ := envelope t ht
    have hdecay : Ehi * Real.exp (-χlo * t) < Sm := by
      rcases hEhi.lt_or_eq with hE | hE
      · apply (fading_load_clock hE hS hχlo).mpr
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_right _ _) hχlo.le) hlt
      · rw [← hE, zero_mul]
        exact hS
    rw [key]
    have : ϑ * R.rest i t < (1 - ϑ) * Jlo := by
      have h := mul_lt_mul_of_pos_left (show R.rest i t < Ihi + Sm by linarith) hϑ
      have he : ϑ * (Ihi + Sm) = (1 - ϑ) * Jlo := by
        change ϑ * (Ihi + ((1 - ϑ) * Jlo / ϑ - Ihi)) = _
        field_simp
        ring
      linarith
    nlinarith
  · intro hS t ht hlt
    obtain ⟨-, h2, h3, -⟩ := envelope t ht
    have hlog : χhi * t < Real.log (Elo / Sp) := by
      have h := (lt_div_iff₀ hχhi).mp hlt
      rcases lt_max_iff.mp (show χhi * t < max 0 (Real.log (Elo / Sp)) by linarith) with h0 | h0
      · exact absurd ht.1 (by nlinarith)
      · exact h0
    have hElop : 0 < Elo := by
      by_contra hn'
      have : Elo = 0 := le_antisymm (not_lt.mp hn') hElo
      rw [this, zero_div, Real.log_zero] at hlog
      nlinarith [ht.1]
    have hgrow : Sp < Elo * Real.exp (-χhi * t) := by
      have h := Real.exp_lt_exp.mpr hlog
      rw [Real.exp_log (div_pos hElop hS)] at h
      have he : Real.exp (-χhi * t) * Real.exp (χhi * t) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (χhi * t)
      rw [lt_div_iff₀ hS] at h
      nlinarith [Real.exp_pos (-χhi * t)]
    rw [← not_lt, key]
    have : (1 - ϑ) * Jhi < ϑ * R.rest i t := by
      have h := mul_lt_mul_of_pos_left (show Ilo + Sp < R.rest i t by linarith) hϑ
      have he : ϑ * (Ilo + Sp) = (1 - ϑ) * Jhi := by
        change ϑ * (Ilo + ((1 - ϑ) * Jhi / ϑ - Ilo)) = _
        field_simp
        ring
      linarith
    nlinarith
  · intro hS t ht
    obtain ⟨-, h2, h3, -⟩ := envelope t ht
    rw [← not_lt, key]
    have hE : 0 ≤ Elo * Real.exp (-χhi * t) := mul_nonneg hElo (Real.exp_pos _).le
    have : (1 - ϑ) * Jhi ≤ ϑ * Ilo := by
      have he : (1 - ϑ) * Jhi = ϑ * (Sp + Ilo) := by
        change (1 - ϑ) * Jhi = ϑ * ((1 - ϑ) * Jhi / ϑ - Ilo + Ilo)
        field_simp
        ring
      nlinarith
    nlinarith

/-! ### Reference arrival, break routes and restoration times (11.10 SW1, 11.12, 11.13) -/

/-- 11.10 (SW1), 11.12 (SB8): a complete target held at least Tlow > level > 0 for
ν⁻¹log(Tlow/(Tlow-level)) brings the reference activity to level, even from zero. -/
theorem reference_arrival (R : LearningReference d H) (i : Fin N) {t0 Tlow level : ℝ}
    (h0 : 0 ≤ t0) (hl : 0 < level) (hT : level < Tlow)
    (hH : t0 + Real.log (Tlow / (Tlow - level)) / d.activity.ν ≤ H)
    (htarget : ∀ s ∈ Ioc t0 (t0 + Real.log (Tlow / (Tlow - level)) / d.activity.ν),
      Tlow ≤ R.target i s) :
    level ≤ R.path.IccExtend H.coe_nonneg
      (t0 + Real.log (Tlow / (Tlow - level)) / d.activity.ν) (.inr (.inl i)) := by
  set D := Real.log (Tlow / (Tlow - level)) / d.activity.ν with hDdef
  have hν := d.activity.ν_pos
  have hTp : 0 < Tlow := hl.trans hT
  have hgap : 0 < Tlow - level := sub_pos.mpr hT
  have hratio : 1 ≤ Tlow / (Tlow - level) := (one_le_div hgap).mpr (by linarith)
  have hD : 0 ≤ D := div_nonneg (Real.log_nonneg hratio) hν.le
  have hb := (learningReference_activity_bounds R i h0 (le_add_of_nonneg_right hD) hH).1 htarget
  have hx0 : 0 ≤ R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)) := (R.physical _).1 i
  have hm := referenceActivity_start_mono (ν := d.activity.ν) (c := Tlow)
    (t := t0 + D - t0) hx0
  have he : Real.exp (-d.activity.ν * (t0 + D - t0)) = (Tlow - level) / Tlow := by
    have h1 : -d.activity.ν * (t0 + D - t0) = -Real.log (Tlow / (Tlow - level)) := by
      rw [hDdef]
      field_simp
      ring
    rw [h1, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hv : referenceActivity d.activity.ν Tlow 0 (t0 + D - t0) = level := by
    unfold referenceActivity
    rw [he]
    field_simp
    ring
  linarith

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_8`. -/
theorem result_11_10_clause_8_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {t0 t c need : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    ((∀ s ∈ Ioc t0 t, R.target i s = c) →
      x t = referenceActivity ν c (x t0) (t - t0) ∧
      (x t0 < need → need < c → (need ≤ x t ↔ passageTime ν c (x t0) need ≤ t - t0))) ∧
    ((∀ s ∈ Ioc t0 t, R.target i s ≤ c) →
      x t ≤ referenceActivity ν c (x t0) (t - t0) ∧ (x t0 < need → c ≤ need → x t < need)) ∧
    (∀ ε, 0 < ε → 0 ≤ need → t = t0 + Real.log ((need + 2 * ε) / ε) / ν →
      (∀ s ∈ Ioc t0 t, need + 2 * ε ≤ R.target i s) → need + ε ≤ x t) ∧
    x t = Real.exp (-ν * (t - t0)) * x t0 +
      ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * R.target i s := by
  intro ν x
  have hν : 0 < ν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  refine ⟨?_, ?_, ?_, learningReference_activity_shift R i h0 ht hH⟩
  · intro hc
    have hx := learningReference_activity_const R i h0 ht hH hc
    refine ⟨hx, fun hs hn ↦ ?_⟩
    change need ≤ R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) ↔ _
    rw [hx]
    exact qualification_iff hν hs hn
  · intro hc
    have hx := (learningReference_activity_bounds R i h0 ht hH).2 hc
    exact ⟨hx, fun hs hn ↦ lt_of_le_of_lt hx (unreachable_reference hν hs hn (by linarith))⟩
  · intro ε hε hn htime hsup
    have hr : (need + 2 * ε) / (need + 2 * ε - (need + ε)) = (need + 2 * ε) / ε := by ring_nf
    have ha := reference_arrival R i h0 (level := need + ε) (Tlow := need + 2 * ε)
      (by linarith) (by linarith) (by rw [hr, ← htime]; exact hH) (by rw [hr, ← htime]; exact hsup)
    rw [hr, ← htime] at ha
    exact ha

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_5`. -/
theorem result_11_12_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {t0 Tlow α εx : ℝ} (h0 : 0 ≤ t0) (hα : 0 < α) (hε : 0 < εx) (hT : α + εx < Tlow)
    (hH : t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalNoiseData.data.activity.ν ≤ H)
    (support : ∀ s ∈ Ioc t0 (t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalNoiseData.data.activity.ν), Tlow ≤ R.target i s) :
    let Haware := t0 + Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalNoiseData.data.activity.ν
    α + εx ≤ R.path.IccExtend H.coe_nonneg Haware (.inr (.inl i)) ∧
      ∃ s ∈ Icc t0 Haware, α ≤ R.path.IccExtend H.coe_nonneg s (.inr (.inl i)) := by
  intro Haware
  have ha := reference_arrival R i h0 (by linarith) hT hH support
  have hν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  have hD : 0 ≤ Real.log (Tlow / (Tlow - (α + εx))) /
      experiment.data.toPhysicalNoiseData.data.activity.ν :=
    div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))) hν.le
  exact ⟨ha, Haware, ⟨le_add_of_nonneg_right hD, le_rfl⟩, by linarith⟩

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_3`. -/
theorem result_11_12_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need t t0 : ℝ} (hn : 0 < need) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i t0 - (1 - ϑ) * R.useful i t0
    let U := (1 - ϑ) * (R.useful i t - R.useful i t0)
    let L := ϑ * (R.rest i t0 - R.rest i t)
    (need < R.target i t ↔ 0 < (1 - ϑ) * R.useful i t - ϑ * R.rest i t) ∧
    (need < R.target i t ↔ D < U + L) ∧
    (breakRoute U L D = .load ↔ D < U + L ∧ D < L ∧ U ≤ D) ∧
    (breakRoute U L D = .support ↔ D < U + L ∧ D < U ∧ L ≤ D) ∧
    (breakRoute U L D = .both ↔ D < U + L ∧ ((U ≤ D ∧ L ≤ D) ∨ (D < U ∧ D < L))) ∧
    (breakRoute U L D = .none ↔ U + L ≤ D) := by
  intro ϑ D U L
  have key : need < R.target i t ↔ 0 < (1 - ϑ) * R.useful i t - ϑ * R.rest i t := by
    rw [R.target_share i t]
    exact signed_reserve_target (R.useful_nonneg i t) (R.rest_pos i t) hn
  have hid : (1 - ϑ) * R.useful i t - ϑ * R.rest i t = U + L - D := by
    simp only [U, L, D]
    ring
  refine ⟨key, ?_, break_four_way U L D⟩
  rw [key, hid, sub_pos]

/-- For any case of noise. At the constant case this theorem is
`result_11_12_clause_4_load`. -/
theorem result_11_12_clause_4_load_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need J0 Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hexc : 0 < Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = J0 ∧ R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let A := (1 - ϑ) * J0 / ϑ - Hinf
    (0 < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (Hexc / A) / χ < t)) ∧
    (A ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) := by
  intro ϑ A
  have hg := experiment.data.toPhysicalNoiseData.data.activity.g_pos
  have hϑ : 0 < ϑ := by positivity
  have key (t : ℝ) (ht : t ∈ Icc 0 Hb) : need < R.target i t ↔ Hexc * Real.exp (-χ * t) < A := by
    rw [R.target_share i t, signed_reserve_target (R.useful_nonneg i t) (R.rest_pos i t) hn,
      (profile t ht).1, (profile t ht).2]
    change 0 < (1 - ϑ) * J0 - ϑ * (Hinf + Hexc * Real.exp (-χ * t)) ↔ _
    have hdiv : A = ((1 - ϑ) * J0 - ϑ * Hinf) / ϑ := by
      simp only [A]
      field_simp
    rw [hdiv, lt_div_iff₀ hϑ]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun hA t ht ↦ (key t ht).trans (fading_load_clock hexc hA hχ), fun hA t ht ↦ ?_⟩
  rw [← not_lt, key t ht]
  exact not_lt.mpr (hA.trans (mul_nonneg hexc.le (Real.exp_pos _).le))

/-- 11.12 (SB6): integrating certified rate bounds from a zero start. -/
theorem rate_envelope {Hb lo hi : ℝ} (f rate : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Icc 0 Hb, HasDerivAt f (rate s) s)
    (hb : ∀ s ∈ Icc 0 Hb, lo ≤ rate s ∧ rate s ≤ hi) :
    ∀ t ∈ Icc 0 Hb, lo * t ≤ f t ∧ f t ≤ hi * t := by
  intro t ht
  have h := reserve_loss_envelope (low := lo) (high := hi) ht.1 (fun s ↦ -f s) (fun s ↦ -rate s)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).neg)
    (fun s hs ↦ ⟨by linarith [(hb s ⟨hs.1, hs.2.trans ht.2⟩).2],
      by linarith [(hb s ⟨hs.1, hs.2.trans ht.2⟩).1]⟩)
  simp only [hf0, neg_zero, zero_sub] at h
  constructor <;> linarith [h.1, h.2]

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_4`. -/
theorem result_11_12_clause_4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need Hb γUlo γUhi γLlo γLhi : ℝ} (hn : 0 < need) (dJ dH : ℝ → ℝ)
    (hJ : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.useful i) (dJ s) s)
    (hH : ∀ s ∈ Icc 0 Hb, HasDerivAt (R.rest i) (dH s) s)
    (rates : ∀ s ∈ Icc 0 Hb,
      γUlo ≤ (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) * dJ s ∧
      (1 - (experiment.data.toPhysicalNoiseData.data.activity.g + need)) * dJ s ≤ γUhi ∧
      γLlo ≤ -(experiment.data.toPhysicalNoiseData.data.activity.g + need) * dH s ∧
      -(experiment.data.toPhysicalNoiseData.data.activity.g + need) * dH s ≤ γLhi) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let U := fun t ↦ (1 - ϑ) * (R.useful i t - R.useful i 0)
    let L := fun t ↦ ϑ * (R.rest i 0 - R.rest i t)
    (∀ t ∈ Icc 0 Hb, γUlo * t ≤ U t ∧ U t ≤ γUhi * t ∧ γLlo * t ≤ L t ∧ L t ≤ γLhi * t) ∧
    (∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ D < U t + L t)) ∧
    (0 ≤ D → 0 < γUhi + γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / (γUhi + γLhi) → R.target i t ≤ need) ∧
    (0 < γUlo + γLlo → ∀ t ∈ Icc 0 Hb, D / (γUlo + γLlo) < t → need < R.target i t) ∧
    (0 ≤ D → 0 < γUhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γUhi → U t ≤ D) ∧
    (0 < γUlo → ∀ t ∈ Icc 0 Hb, D / γUlo < t → D < U t) ∧
    (0 ≤ D → 0 < γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γLhi → L t ≤ D) ∧
    (0 < γLlo → ∀ t ∈ Icc 0 Hb, D / γLlo < t → D < L t) := by
  intro ϑ D U L
  have eU := rate_envelope U (fun s ↦ (1 - ϑ) * dJ s) (by simp [U])
    (fun s hs ↦ ((hJ s hs).sub_const (R.useful i 0)).const_mul (1 - ϑ))
    (fun s hs ↦ ⟨(rates s hs).1, (rates s hs).2.1⟩)
  have eL := rate_envelope L (fun s ↦ -ϑ * dH s) (by simp [L])
    (fun s hs ↦ by
      have h := ((hH s hs).const_sub (R.rest i 0)).const_mul ϑ
      convert h using 1
      ring)
    (fun s hs ↦ ⟨(rates s hs).2.2.1, (rates s hs).2.2.2⟩)
  have key (t : ℝ) : need < R.target i t ↔ D < U t + L t := by
    have h := (result_11_12_clause_3_general experiment R i (t := t) (t0 := 0) hn).2.1
    exact h
  refine ⟨fun t ht ↦ ⟨(eU t ht).1, (eU t ht).2, (eL t ht).1, (eL t ht).2⟩, fun t _ ↦ key t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hD hs t ht hle
    rw [← not_lt, key]
    have h := (le_div_iff₀ hs).mp hle
    have := (eU t ht).2
    have := (eL t ht).2
    intro hc
    nlinarith
  · intro hs t ht hlt
    rw [key]
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eU t ht).1
    have := (eL t ht).1
    nlinarith
  · intro hD hs t ht hle
    have h := (le_div_iff₀ hs).mp hle
    have := (eU t ht).2
    nlinarith
  · intro hs t ht hlt
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eU t ht).1
    nlinarith
  · intro hD hs t ht hle
    have h := (le_div_iff₀ hs).mp hle
    have := (eL t ht).2
    nlinarith
  · intro hs t ht hlt
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eL t ht).1
    nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_11_12_clause_4_closed`. -/
theorem result_11_12_clause_4_closed_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {need Jinf Jexc Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1)
    (hJe : 0 ≤ Jexc) (hHe : 0 ≤ Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, R.useful i s = Jinf - Jexc * Real.exp (-χ * s) ∧
      R.rest i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := experiment.data.toPhysicalNoiseData.data.activity.g + need
    let D := ϑ * R.rest i 0 - (1 - ϑ) * R.useful i 0
    let A := (1 - ϑ) * Jexc + ϑ * Hexc
    0 ≤ D → (D < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (A / (A - D)) / χ < t)) ∧
      (A ≤ D → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) := by
  intro ϑ D A hD
  have hg := experiment.data.toPhysicalNoiseData.data.activity.g_pos
  have hϑ1 : 0 ≤ 1 - ϑ := by simp only [ϑ]; linarith
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hϑ1 hJe) (mul_nonneg (by positivity) hHe)
  have key (t : ℝ) (ht : t ∈ Icc 0 Hb) :
      need < R.target i t ↔ D < A * (1 - Real.exp (-χ * t)) := by
    have hk := (result_11_12_clause_3_general experiment R i (t := t) (t0 := 0) hn).2.1
    rw [hk]
    have h0' := profile 0 ⟨le_rfl, ht.1.trans ht.2⟩
    have ht' := profile t ht
    simp only [D, A, ϑ, h0'.1, h0'.2, ht'.1, ht'.2, mul_zero, Real.exp_zero]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun hDA t ht ↦ (key t ht).trans (exponential_gain_clock hD hDA hχ),
    fun hAD t ht ↦ by
      rw [← not_lt, key t ht]
      exact not_lt.mpr (exponential_gain_no_return hA hAD)⟩

/-! ### 11.13: the restoration test and the accumulated reserve -/

/-- 11.13 (SI8), 11.12 (SB4): with transformed inputs Jv, need>0 and ϑ=g+need, content i's
complete target exceeds need exactly when its signed reserve is positive. -/
theorem target_reserve_iff {σ g need : ℝ} (hσ : 0 < σ) (Jv : Fin N → ℝ) (hJ : ∀ j, 0 ≤ Jv j)
    (i : Fin N) (hn : 0 < need) :
    need < normalizedTarget σ g Jv i ↔
      (g + need) * (σ + ∑ j ∈ Finset.univ.erase i, Jv j) < (1 - (g + need)) * Jv i := by
  have hL : 0 < σ + ∑ j ∈ Finset.univ.erase i, Jv j :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hp : pool σ Jv = Jv i + (σ + ∑ j ∈ Finset.univ.erase i, Jv j) := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  unfold normalizedTarget
  rw [hp, signed_reserve_target (hJ i) hL hn, sub_pos]

/-- For any case of noise. At the constant case this theorem is `result_11_13_clause_7`. -/
theorem result_11_13_clause_7_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {need : ℝ} (hn : 0 < need) :
    let d := experiment.data.toPhysicalNoiseData.data
    let Jv := assembledInputs d u q s
    need < normalizedTarget d.activity.σ d.activity.g Jv i ↔
      (d.activity.g + need) * (d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv j) <
        (1 - (d.activity.g + need)) * Jv i := by
  intro d Jv
  exact target_reserve_iff d.activity.σ_pos Jv (fun _ ↦ d.transform.nonneg _) i hn

/-- For any case of noise. At the constant case this theorem is `result_11_13_clause_6`. -/
theorem result_11_13_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Γ : Type*} (u q : Γ → ℝ → Fin N → ℝ) (state : Γ → ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {need : ℝ} (hn : 0 < need)
    (hq : experiment.data.toPhysicalNoiseData.data.activity.g + need < 1) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ϑ := d.activity.g + need
    let Jv := fun γ s ↦ assembledInputs d (u γ s) (q γ s) (state γ s)
    let rest := fun γ s ↦ d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv γ s j
    let target := fun γ s ↦ normalizedTarget d.activity.σ d.activity.g (Jv γ s) i
    (∀ γ s, need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s) ∧
    (∀ γ s, 0 < Jv γ s i →
      (need < target γ s ↔ 0 < Real.log ((1 - ϑ) * Jv γ s i / (ϑ * rest γ s)))) ∧
    ((∀ γ s, target γ s ≤ need) ↔ ∀ γ s, (1 - ϑ) * Jv γ s i - ϑ * rest γ s ≤ 0) := by
  intro d ϑ Jv rest target
  have hg := d.activity.g_pos
  have hrest (γ : Γ) (s : ℝ) : 0 < rest γ s :=
    add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hp (γ : Γ) (s : ℝ) : pool d.activity.σ (Jv γ s) = Jv γ s i + rest γ s := by
    simp only [rest]
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have key (γ : Γ) (s : ℝ) : need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s := by
    simp only [target]
    unfold normalizedTarget
    rw [hp]
    exact signed_reserve_target (d.transform.nonneg _) (hrest γ s) hn
  refine ⟨key, fun γ s hJ ↦ ?_, ?_⟩
  · simp only [target]
    unfold normalizedTarget
    rw [hp]
    exact (reserve_target_sign hJ (hrest γ s) hn (by positivity) hq).symm
  · constructor
    · intro h γ s
      exact not_lt.mp fun hr ↦ (not_lt.mpr (h γ s)) ((key γ s).mpr hr)
    · intro h γ s
      exact not_lt.mp fun ht ↦ (not_lt.mpr (h γ s)) ((key γ s).mp ht)

/-! ### 11.14: the critical count, pullback and recruitment, the support tests -/

/-- 11.14 (SF2): in the symmetric held comparison with N members of raw input I+W·X at total
new activity X and external load Hx, the common target exceeds need exactly when X exceeds
(ϑHx/(1-Nϑ)-I)/W, ϑ=g+need. -/
theorem symmetric_total_test {Nr X Hx I W g need : ℝ} (hN : 0 ≤ Nr) (hX : 0 ≤ X) (hH : 0 < Hx)
    (hI : 0 ≤ I) (hW : 0 < W) (hn : 0 < need) (hq : Nr * (g + need) < 1) :
    need < max ((I + W * X) / (Hx + Nr * (I + W * X)) - g) 0 ↔
      ((g + need) * Hx / (1 - Nr * (g + need)) - I) / W < X := by
  have hu : 0 ≤ I + W * X := by positivity
  have hd : 0 < Hx + Nr * (I + W * X) := by positivity
  have hq' : 0 < 1 - Nr * (g + need) := sub_pos.mpr hq
  rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt, lt_div_iff₀ hd,
    div_lt_iff₀ hW, sub_lt_iff_lt_add, div_lt_iff₀ hq']
  constructor <;> intro h <;> nlinarith

/-- 11.14 (SF2): with a positive floor, members whose complete targets all exceed need have
shares summing above |S|·(g+need); the shares sum below one, so |S|(g+need)<1. -/
theorem simultaneous_share_bound {σ g need : ℝ} (hσ : 0 < σ) (Jv : Fin N → ℝ)
    (hJ : ∀ j, 0 ≤ Jv j) (S : Finset (Fin N)) (hS : S.Nonempty) (hn : 0 < need)
    (hall : ∀ i ∈ S, need < normalizedTarget σ g Jv i) : (S.card : ℝ) * (g + need) < 1 := by
  have hP : 0 < pool σ Jv := pool_pos σ Jv hσ hJ
  have hi (i : Fin N) (h : i ∈ S) : (g + need) * pool σ Jv < Jv i := by
    have h' := hall i h
    unfold normalizedTarget at h'
    rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt, lt_div_iff₀ hP] at h'
    linarith
  have hsum : (S.card : ℝ) * ((g + need) * pool σ Jv) < ∑ i ∈ S, Jv i := by
    have := Finset.sum_lt_sum_of_nonempty hS hi
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : ∑ i ∈ S, Jv i ≤ ∑ j, Jv j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ ↦ hJ j)
  have hlt : ∑ j, Jv j < pool σ Jv := by unfold pool; linarith
  have : (S.card : ℝ) * (g + need) * pool σ Jv < 1 * pool σ Jv := by nlinarith
  exact lt_of_mul_lt_mul_right this hP.le

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_2`. -/
theorem result_11_14_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    {Hx I W need : ℝ} (hH : 0 < Hx) (hI : 0 ≤ I) (hW : 0 < W) (hn : 0 < need)
    (hq : (M : ℝ) * (experiment.data.toPhysicalNoiseData.data.activity.g + need) < 1) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let ϑ := g + need
    let Tnew := fun X : ℝ ↦ max ((I + W * X) / (Hx + M * (I + W * X)) - g) 0
    let Rc := (ϑ * Hx / (1 - M * ϑ) - I) / (W * need)
    (∀ m : ℕ, m ≤ M → (need < Tnew (m * need) ↔ criticalCount M Rc ≤ m)) ∧
    (∀ xlow xseed, 0 ≤ xlow → xlow < xseed → ∀ m : ℕ,
      (need < Tnew (M * xlow + m * (xseed - xlow)) ↔
        (ϑ * Hx / (1 - M * ϑ) - I - M * W * xlow) / (W * (xseed - xlow)) < m)) := by
  intro g ϑ Tnew Rc
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨fun m hm ↦ ?_, fun xlow xseed hlow hseed m ↦ ?_⟩
  · rw [critical_count_iff hm]
    have h := symmetric_total_test (X := m * need) hM (by positivity) hH hI hW hn hq
    change need < Tnew (m * need) ↔ _ at h
    rw [h]
    simp only [Rc, ϑ]
    rw [div_lt_iff₀ hW, div_lt_iff₀ (mul_pos hW hn)]
    constructor <;> intro h' <;> nlinarith
  · have hX : 0 ≤ M * xlow + m * (xseed - xlow) := by
      have : 0 ≤ xseed - xlow := by linarith
      positivity
    have h := symmetric_total_test (X := M * xlow + m * (xseed - xlow)) hM hX hH hI hW hn hq
    change need < Tnew (M * xlow + m * (xseed - xlow)) ↔ _ at h
    rw [h]
    have hs : 0 < W * (xseed - xlow) := mul_pos hW (by linarith)
    rw [div_lt_iff₀ hW, div_lt_iff₀ hs]
    constructor <;> intro h' <;> nlinarith

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_4`. -/
theorem result_11_14_clause_4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s (.inr (.inl i))
    (∀ Tb, (∀ s ∈ Ioc t0 t, R.target i s ≤ Tb) →
      x t ≤ Tb + (x t0 - Tb) * Real.exp (-ν * (t - t0)) ∧
      ∀ xlow, Tb < xlow → xlow ≤ x t0 →
        Real.log ((x t0 - Tb) / (xlow - Tb)) / ν ≤ t - t0 → x t ≤ xlow) ∧
    (∀ Tr, (∀ s ∈ Ioc t0 t, Tr ≤ R.target i s) →
      Tr + (x t0 - Tr) * Real.exp (-ν * (t - t0)) ≤ x t ∧
      ∀ need, x t0 < need → need < Tr → passageTime ν Tr (x t0) need ≤ t - t0 → need ≤ x t) := by
  intro ν x
  have hν : 0 < ν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  refine ⟨fun Tb hTb ↦ ?_, fun Tr hTr ↦ ?_⟩
  · have hx := (learningReference_activity_bounds R i h0 ht hH).2 hTb
    refine ⟨hx, fun xlow hlo hx0 hlog ↦ ?_⟩
    have hr : 0 < (x t0 - Tb) / (xlow - Tb) := div_pos (by linarith) (by linarith)
    have he : Real.exp (-ν * (t - t0)) ≤ (xlow - Tb) / (x t0 - Tb) := by
      have h1 : Real.log ((x t0 - Tb) / (xlow - Tb)) ≤ ν * (t - t0) := by
        have := (div_le_iff₀ hν).mp hlog
        linarith
      have h3 : Real.exp (-Real.log ((x t0 - Tb) / (xlow - Tb))) = (xlow - Tb) / (x t0 - Tb) := by
        rw [Real.exp_neg, Real.exp_log hr, inv_div]
      rw [← h3, show -ν * (t - t0) = -(ν * (t - t0)) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg h1)
    have hpos : 0 < x t0 - Tb := by linarith
    have : (x t0 - Tb) * Real.exp (-ν * (t - t0)) ≤ xlow - Tb := by
      have := mul_le_mul_of_nonneg_left he hpos.le
      rw [mul_div_cancel₀ _ hpos.ne'] at this
      exact this
    change x t ≤ referenceActivity ν Tb (x t0) (t - t0) at hx
    unfold referenceActivity at hx
    linarith
  · have hx := (learningReference_activity_bounds R i h0 ht hH).1 hTr
    refine ⟨hx, fun need hs hn hp ↦ ?_⟩
    exact ((qualification_iff hν hs hn).mpr hp).trans hx

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_5`. -/
theorem result_11_14_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {need : ℝ} (hn : 0 < need) :
    let d := experiment.data.toPhysicalNoiseData.data
    let Jv := assembledInputs d u q s
    (need < normalizedTarget d.activity.σ d.activity.g Jv i ↔
      (d.activity.g + need) * pool d.activity.σ Jv < Jv i) ∧
    (∀ {M : ℕ} (x : Fin M → ℝ) (Tc : ℝ → ℝ), (∀ j, x j = Tc (∑ k, x k)) →
      (∀ j k, x j = x k) ∧ ¬ ∃ j k, need ≤ x j ∧ x k < need) := by
  intro d Jv
  have hP : 0 < pool d.activity.σ Jv := pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)
  refine ⟨?_, fun x Tc hx ↦ ?_⟩
  · unfold normalizedTarget
    rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt, lt_div_iff₀ hP]
    constructor <;> intro h <;> linarith
  · have he : ∀ j k, x j = x k := fun j k ↦ by rw [hx j, hx k]
    refine ⟨he, ?_⟩
    rintro ⟨j, k, hj, hk⟩
    rw [he j k] at hj
    linarith

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_11`. -/
theorem result_11_14_clause_11_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    {need : ℝ} (hn : 0 < need)
    (hq : (M : ℝ) * (experiment.data.toPhysicalNoiseData.data.activity.g + need) < 1) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let ϑ := g + need
    let Rc := fun Hx I W : ℝ ↦ (ϑ * Hx / (1 - M * ϑ) - I) / (W * need)
    (∀ Jv P dJ dP : ℝ, 0 < P → 0 < P + dP →
      (Jv + dJ) / (P + dP) - Jv / P = (P * dJ - Jv * dP) / (P * (P + dP))) ∧
    (∀ Hx I W dH dI : ℝ, 0 < W →
      Rc (Hx + dH) (I + dI) W - Rc Hx I W = (ϑ * dH / (1 - M * ϑ) - dI) / (W * need)) ∧
    (∀ (Hx I W : ℝ → ℝ) (t dH dI dW : ℝ), HasDerivAt Hx dH t → HasDerivAt I dI t →
      HasDerivAt W dW t → 0 < W t →
      HasDerivAt (fun s ↦ Rc (Hx s) (I s) (W s))
        ((ϑ * dH / (1 - M * ϑ) - dI) / (W t * need) - Rc (Hx t) (I t) (W t) * dW / W t) t) ∧
    (∀ H0 I0 Wh Lh xh W : ℝ, 0 < H0 + Lh * xh → 0 ≤ I0 + Wh * xh → 0 < W →
      (need < max ((I0 + Wh * xh + W * 0) / ((H0 + Lh * xh) + M * (I0 + Wh * xh + W * 0)) - g) 0 ↔
        ϑ * H0 / (1 - M * ϑ) - I0 < (Wh - ϑ * Lh / (1 - M * ϑ)) * xh)) ∧
    (∀ W0 Winf Wreq Ω t : ℝ, W0 ≤ Wreq → Wreq < Winf → 0 < Ω →
      (Wreq < Winf + (W0 - Winf) * Real.exp (-Ω * t) ↔
        Real.log ((Winf - W0) / (Winf - Wreq)) / Ω < t)) := by
  intro g ϑ Rc
  have hq' : 0 < 1 - M * ϑ := sub_pos.mpr hq
  refine ⟨fun Jv P dJ dP hP hP' ↦ ?_, fun Hx I W dH dI hW ↦ ?_,
    fun Hx I W t dH dI dW hH hI hW hWp ↦ ?_, fun H0 I0 Wh Lh xh W hH hI hW ↦ ?_,
    fun W0 Winf Wreq Ω t h0 h1 hΩ ↦ ?_⟩
  · field_simp
    ring
  · simp only [Rc]
    have : W * need ≠ 0 := (mul_pos hW hn).ne'
    field_simp
    ring
  · have hden : W t * need ≠ 0 := (mul_pos hWp hn).ne'
    have hnum := ((hH.const_mul (ϑ / (1 - M * ϑ))).sub hI)
    have hd := hnum.div (hW.mul_const need) hden
    convert hd using 1
    · funext s
      simp only [Rc, Pi.sub_apply, Pi.div_apply]
      ring
    · simp only [Rc, Pi.sub_apply]
      field_simp
  · have h := symmetric_total_test (X := 0) (Nr := M) (Hx := H0 + Lh * xh) (I := I0 + Wh * xh)
      (W := W) (g := g) (need := need) (Nat.cast_nonneg M) le_rfl hH hI hW hn hq
    rw [h, div_lt_iff₀ hW, zero_mul, sub_neg, div_lt_iff₀ hq']
    have hc : (1 - (M : ℝ) * ϑ) ≠ 0 := hq'.ne'
    have e : (Wh - ϑ * Lh / (1 - M * ϑ)) * xh - (ϑ * H0 / (1 - M * ϑ) - I0) =
        ((I0 + Wh * xh) * (1 - M * ϑ) - ϑ * (H0 + Lh * xh)) / (1 - M * ϑ) := by
      rw [eq_div_iff hc]
      have h1 : ϑ * Lh / (1 - M * ϑ) * (1 - M * ϑ) = ϑ * Lh := div_mul_cancel₀ _ hc
      have h2 : ϑ * H0 / (1 - M * ϑ) * (1 - M * ϑ) = ϑ * H0 := div_mul_cancel₀ _ hc
      linear_combination (-xh) * h1 - h2
    constructor
    · intro h'
      have h2 : 0 < ((I0 + Wh * xh) * (1 - M * ϑ) - ϑ * (H0 + Lh * xh)) / (1 - M * ϑ) :=
        div_pos (by simp only [ϑ] at h' ⊢; linarith) hq'
      linarith [e]
    · intro h'
      have h2 : 0 < ((I0 + Wh * xh) * (1 - M * ϑ) - ϑ * (H0 + Lh * xh)) / (1 - M * ϑ) := by
        linarith [e]
      have h3 := (div_pos_iff_of_pos_right hq').mp h2
      simp only [ϑ] at h3 ⊢
      linarith
  · rcases h0.lt_or_eq with h0 | h0
    · have hc := exponential_gain_clock (A := Winf - W0) (D := Wreq - W0) (rate := Ω) (t := t)
        (by linarith) (by linarith) hΩ
      rw [show Winf - W0 - (Wreq - W0) = Winf - Wreq by ring] at hc
      rw [← hc]
      constructor <;> intro h <;> nlinarith
    · subst h0
      have hpos : 0 < Winf - W0 := by linarith
      rw [div_self hpos.ne', Real.log_one, zero_div]
      constructor
      · intro h
        by_contra ht
        have : Real.exp (-Ω * t) ≥ 1 := Real.one_le_exp (by nlinarith)
        nlinarith
      · intro ht
        have : Real.exp (-Ω * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
        nlinarith

/-- 11.14 (SF18): the sign of an individual relation's drift is the sign of
(1-β)c_jE_i+βx_i(c_j-W_ij); 05.26's decomposition of full II. -/
theorem result_11_14_clause_11_sign_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalNoiseData.data
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    (0 < assembledDrift d u q s (.inl (i, j)) ↔
      0 < (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j)) ∧
    (assembledDrift d u q s (.inl (i, j)) < 0 ↔
      (1 - d.β) * d.presence (mindTrace s j) * E +
        d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j) < 0) := by
  have h := result_05_26_clause_2_hw1_general experiment u q s hs i j
  exact ⟨h.2.2.1, h.2.2.2.2⟩

/-- 11.14 (SF19): an old member's complete target is below its required activity exactly when
(1-ϑ)J_i<ϑH_i^post with its complete post-change pool. -/
theorem old_view_test {σ g need : ℝ} (hσ : 0 < σ) (Jv : Fin N → ℝ) (hJ : ∀ j, 0 ≤ Jv j)
    (i : Fin N) (hn : 0 < need) :
    normalizedTarget σ g Jv i < need ↔
      (1 - (g + need)) * Jv i < (g + need) * (σ + ∑ j ∈ Finset.univ.erase i, Jv j) := by
  have hL : 0 < σ + ∑ j ∈ Finset.univ.erase i, Jv j :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hp : pool σ Jv = Jv i + (σ + ∑ j ∈ Finset.univ.erase i, Jv j) := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  unfold normalizedTarget
  rw [hp, max_lt_iff, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith [hJ i])]
  constructor
  · rintro ⟨h, -⟩
    nlinarith
  · intro h
    exact ⟨by nlinarith, hn⟩

/-- For any case of noise. At the constant case this theorem is `result_11_15_clause_2`. -/
theorem result_11_15_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {Jt Ht Jc Hc α x0 : ℝ} (hJt : 0 < Jt) (hHt : 0 < Ht) (hJc : 0 < Jc) (hHc : 0 < Hc)
    (comparison : Jt * Hc < Jc * Ht) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let Tt := max (Jt / (Jt + Ht) - g) 0
    let Tc := max (Jc / (Jc + Hc) - g) 0
    Jt / (Jt + Ht) < Jc / (Jc + Hc) ∧ Tt ≤ Tc ∧ (0 < Tc → 0 < Tt → Tt < Tc) ∧
      (0 < α → x0 < α → α < Tt → passageTime ν Tc x0 α < passageTime ν Tt x0 α) := by
  intro g ν Tt Tc
  have hν : 0 < ν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  have hs : Jt / (Jt + Ht) < Jc / (Jc + Hc) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨hs, max_le_max (by linarith) le_rfl, fun hc ht ↦ ?_, ?_⟩
  · have h1 : Tt = Jt / (Jt + Ht) - g := by
      rcases le_total (Jt / (Jt + Ht) - g) 0 with h | h
      · simp only [Tt, max_eq_right h] at ht; exact absurd ht (lt_irrefl 0)
      · exact max_eq_left h
    rw [h1]
    exact lt_max_of_lt_left (by linarith)
  · intro hα h0 ht
    have hTt : Tt < Tc := by
      have h1 : Tt = Jt / (Jt + Ht) - g := by
        rcases le_total (Jt / (Jt + Ht) - g) 0 with h | h
        · have : Tt = 0 := max_eq_right h
          linarith
        · exact max_eq_left h
      rw [h1]
      exact lt_max_of_lt_left (by linarith)
    unfold passageTime
    apply div_lt_div_of_pos_right _ hν
    apply Real.log_lt_log (div_pos (by linarith) (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-! ### 11.10 (SW16), 11.12 (SB9): the reference transferred to the actual mind -/

/-- 11.10 (SW16): the binary focus mode with only content c attended. -/
def attendedMode (c : Fin N) : Fin N → ℝ := fun j ↦ if j = c then 1 else 0

/-! ### 11.13 (SI4): the within-reach probability -/

/-- 11.13 (SI4), noise shrinking: scaling every loading by χ>0 and every source level b_j>0 by
1/χ keeps each coordinate's allowance and sends the sources' union failure to zero. -/
theorem scaled_source_failure {Jt I : Type*} [Fintype Jt] {H : ℝ≥0} (hH : 0 < H)
    (G : I → Jt → ℝ) (b : Jt → ℝ) (hb : ∀ j, 0 < b j) :
    (∀ χ : ℝ, 0 < χ → ∀ i, ∑ j, |χ * G i j| * (b j / χ) = ∑ j, |G i j| * b j) ∧
    Tendsto (fun χ : ℝ ↦ sourceExcursionFailure H (fun j ↦ b j / χ)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun χ hχ i ↦ Finset.sum_congr rfl fun j _ ↦ ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hχ]
    field_simp
  · have hH0 : H ≠ 0 := hH.ne'
    simp only [sourceExcursionFailure, hH0, ite_false]
    have hHr : (0 : ℝ) < 2 * (H : ℝ) := by positivity
    have term (j : Jt) : Tendsto (fun χ : ℝ ↦ Real.exp (-(b j / χ) ^ 2 / (2 * H)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun χ : ℝ ↦ b j ^ 2 * (χ⁻¹) ^ 2) (𝓝[>] 0) atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
          (pow_pos (hb j) 2)
      have h2 : Tendsto (fun χ : ℝ ↦ -(b j / χ) ^ 2 / (2 * H)) (𝓝[>] 0) atBot := by
        have h3 := (tendsto_neg_atTop_atBot.comp h1).atBot_div_const hHr
        refine h3.congr fun χ ↦ ?_
        simp only [Function.comp_apply, div_pow, inv_pow]
        ring
      exact Real.tendsto_exp_atBot.comp h2
    have hsum := tendsto_finsetSum (Finset.univ : Finset Jt) fun j _ ↦ (term j).const_mul 2
    simpa using hsum

/-! ### 11.14: the simultaneous quorum and its monotonicity -/

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_13`. -/
theorem result_11_14_clause_13_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    (z : Ω) {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) :
    Continuous (fun t ↦
      mindActivity ((experiment.data.toPhysicalNoiseData.globalData z).state t) i) ∧
    Continuous (fun t ↦ R.path.IccExtend H.coe_nonneg t (.inr (.inl i))) :=
  ⟨(continuous_apply _).comp (experiment.data.toPhysicalNoiseData.globalData z).state.continuous,
    (continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous⟩

/-- For any case of noise. At the constant case this theorem is `result_11_14_clause_14`. -/
theorem result_11_14_clause_14_general (C : NoiseLearning Ω N n T Λ J 𝒩)
    (members : Finset (Fin N)) (need : ℝ) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      (members.filter (fun i ↦ need + C.run.control.error ≤
          C.run.refCoordinate z (.inr (.inl i)) t)).card ≤
        (members.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ∧
      (members.filter (fun i ↦ need ≤ C.run.coordinate z (.inr (.inl i)) t)).card ≤
        (members.filter (fun i ↦ need - C.run.control.error ≤
          C.run.refCoordinate z (.inr (.inl i)) t)).card} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz t ht
  have hd (i : Fin N) := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) t ht)
  constructor <;> apply Finset.card_le_card <;> intro i hi' <;>
    simp only [Finset.mem_filter] at hi' ⊢ <;> exact ⟨hi'.1, by linarith [hd i, hi'.2]⟩

/-! ### 11.15: practice and the alternative -/

/-- For any case of noise. At the constant case this theorem is
`result_11_15_clause_1_reference`. -/
theorem result_11_15_clause_1_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (w j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let μ := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) w)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s w) (R.mode s w) (mindValue (x s) w))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) w l * mindActivity (x s) l)
      (mindActivity (x s) w)
    mindRelation (x t) w j = Real.exp (-∫ u in (0:ℝ)..t, μ u) * (mindRelation (x 0) w j +
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (mindRelation (x 0) w j < mindRelation (x t) w j ↔
      mindRelation (x 0) w j * (Real.exp (∫ u in (0:ℝ)..t, μ u) - 1) <
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) ∧
    (∀ s, F s - μ s * mindRelation (x 0) w j = m s * ((1 - d.β) *
      d.presence (mindTrace (x s) j) * (d.drive (R.input s w) (R.mode s w) (mindValue (x s) w) -
        ∑ l ∈ Finset.univ.erase j, mindRelation (x s) w l * mindActivity (x s) l -
          mindRelation (x 0) w j * mindActivity (x s) j) +
      d.β * mindActivity (x s) w * (d.presence (mindTrace (x s) j) - mindRelation (x 0) w j))) := by
  intro d x m μ F
  have h := result_05_26_clause_2_hw2_general experiment R w j ht0 htH
  refine ⟨h.1, h.2, fun s ↦ ?_⟩
  simp only [F, μ, writerForcing, writerLoss]
  ring

/-- For any case of noise. At the constant case this theorem is `result_11_15_clause_1`. -/
theorem result_11_15_clause_1_general (C : NoiseLearning Ω N n T Λ J 𝒩) (w j : Fin N)
    {s t : ℝ} (hs : s ∈ Icc 0 (C.run.horizon : ℝ)) (ht : t ∈ Icc 0 (C.run.horizon : ℝ))
    (netGain : ∀ z ∈ C.run.good, 2 * C.run.control.error <
      C.run.refCoordinate z (.inl (w, j)) t - C.run.refCoordinate z (.inl (w, j)) s) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z |
      C.run.coordinate z (.inl (w, j)) s < C.run.coordinate z (.inl (w, j)) t} := by
  refine (learningRun_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  have h1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (w, j)) s hs)
  have h2 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (w, j)) t ht)
  have hg := netGain z hz
  change C.run.coordinate z (.inl (w, j)) s < C.run.coordinate z (.inl (w, j)) t
  linarith [h1.2, h2.1]

/-! ### 11.16: learned success evidence and the rating rise -/

/-- 11.16 (history integration): along a verified continuing reference the loss rate
μ=M[(1-β)c_jx_j+βx_i] and forcing F=Mc_j[(1-β)(e_i-S_ij)+βx_i] of relation (i,j) are
interval integrable on [0,t]. -/
theorem reference_writer_integrable (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let x := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|)
    let μ := fun s ↦ writerLoss d.β (m s) (d.presence (mindTrace (x s) j))
      (mindActivity (x s) j) (mindActivity (x s) i)
    let F := fun s ↦ writerForcing d.β (m s) (d.presence (mindTrace (x s) j))
      (d.drive (R.input s i) (R.mode s i) (mindValue (x s) i))
      (∑ l ∈ Finset.univ.erase j, mindRelation (x s) i l * mindActivity (x s) l)
      (mindActivity (x s) i)
    IntervalIntegrable μ volume 0 t ∧ IntervalIntegrable F volume 0 t := by
  intro d x m μ F
  have hreg : PhysicalCoefficientRegularity d := experiment.data.toPhysicalNoiseData.regular
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := (R.physical _).2 k
  have hcj := presence_path_continuous d hreg x hxc hxr j
  have hact (k : Fin N) : Continuous (fun s ↦ mindActivity (x s) k) :=
    (continuous_apply _).comp hxc
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) := (continuous_apply _).comp hxc
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ R.input s :=
    fun s hs ↦ R.input_nonnegative s ⟨hs.1, hs.2.trans htH⟩
  have hg : Continuous (fun s ↦ (1 - d.β) * d.presence (mindTrace (x s) j) *
      mindActivity (x s) j + d.β * mindActivity (x s) i) :=
    ((continuous_const.mul hcj).mul (hact j)).add (continuous_const.mul (hact i))
  have hμ : IntervalIntegrable μ volume 0 t :=
    gain_path_integrable d hreg ht0 R.input R.input_measurable hun x hxc (fun s _ ↦ hxr s) _ hg
  have hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (x s) i j) volume 0 t := by
    have := gain_path_integrable d hreg ht0 R.input R.input_measurable hun x hxc (fun s _ ↦ hxr s)
      _ (hg.mul hWc)
    refine this.congr (fun s _ ↦ ?_)
    simp only [μ, writerLoss, m, Pi.mul_apply]
    ring
  have hD : IntervalIntegrable (fun s ↦ assembledDrift d (R.input s) (R.mode s) (x s)
      (.inl (i, j))) volume 0 t := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i, j))
    have h1 : IntervalIntegrable (fun s ↦ proj (learningForcing d H.coe_nonneg R.input R.mode
        R.path s)) volume 0 H := ⟨proj.integrable_comp R.integrable.1,
          proj.integrable_comp R.integrable.2⟩
    exact h1.mono_set (by
      rw [uIcc_of_le ht0, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl htH)
  have hDF (s : ℝ) : assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) =
      F s - μ s * mindRelation (x s) i j :=
    assembled_writer_forcing_loss d (R.input s) (R.mode s) (x s) i j
  refine ⟨hμ, (hD.add hμW).congr (fun s _ ↦ ?_)⟩
  change assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
    μ s * mindRelation (x s) i j = F s
  rw [hDF]
  ring

/-- 11.16 (history integration), matched reference exposure: two cues' learned links from the
same entering link and dose K differ by at least (1-e^{-K})[(π_a-π_i)(L₊-L₋)-2ε_L] when each
cue's success and failure averages are within ε_L of common levels L₊, L₋; the link rises with
the reliability π at rate (1-e^{-K})(L₊-L₋). -/
theorem result_11_16_clause_1_gap_general {K W0 πa πi Lp Lm Lpa Lma Lpi Lmi εL : ℝ}
    (hK : 0 ≤ K) (hπa : 0 ≤ πa ∧ πa ≤ 1) (hπi : 0 ≤ πi ∧ πi ≤ 1)
    (hdev : |Lpa - Lp| ≤ εL ∧ |Lma - Lm| ≤ εL ∧ |Lpi - Lp| ≤ εL ∧ |Lmi - Lm| ≤ εL) :
    (1 - Real.exp (-K)) * ((πa - πi) * (Lp - Lm) - 2 * εL) ≤
      (Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lma + πa * (Lpa - Lma))) -
        (Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lmi + πi * (Lpi - Lmi))) ∧
    ∀ π, HasDerivAt (fun π ↦ Real.exp (-K) * W0 + (1 - Real.exp (-K)) * (Lm + π * (Lp - Lm)))
      ((1 - Real.exp (-K)) * (Lp - Lm)) π := by
  have hE : 0 ≤ 1 - Real.exp (-K) := by
    have : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := hdev
  rw [abs_le] at h1 h2 h3 h4
  refine ⟨?_, fun π ↦ ?_⟩
  · have hdiff : (Lma + πa * (Lpa - Lma)) - (Lmi + πi * (Lpi - Lmi)) ≥
        (πa - πi) * (Lp - Lm) - 2 * εL := by
      have ea : Lma + πa * (Lpa - Lma) = (1 - πa) * Lm + πa * Lp +
          ((1 - πa) * (Lma - Lm) + πa * (Lpa - Lp)) := by ring
      have ei : Lmi + πi * (Lpi - Lmi) = (1 - πi) * Lm + πi * Lp +
          ((1 - πi) * (Lmi - Lm) + πi * (Lpi - Lp)) := by ring
      rw [ea, ei]
      nlinarith [mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr hπa.2),
        mul_le_mul_of_nonneg_left h1.1 hπa.1, mul_le_mul_of_nonneg_left h4.2 (sub_nonneg.mpr hπi.2),
        mul_le_mul_of_nonneg_left h3.2 hπi.1]
    nlinarith [mul_le_mul_of_nonneg_left hdiff hE]
  · have h : HasDerivAt (fun π : ℝ ↦ Real.exp (-K) * W0 + (1 - Real.exp (-K)) *
        (Lm + π * (Lp - Lm))) ((1 - Real.exp (-K)) * (1 * (Lp - Lm))) π :=
      ((((hasDerivAt_id' π).mul_const (Lp - Lm)).const_add Lm).const_mul _).const_add _
    simpa using h

/-- For any case of noise. At the constant case this theorem is `result_11_16_clause_2`. -/
theorem result_11_16_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {I0 xc Hp Wa Wi : ℝ} (hx : 0 < xc) (hH : 0 < Hp) (hWi : 0 < I0 + xc * Wi) (hW : Wi < Wa) :
    let d := experiment.data.toPhysicalNoiseData.data
    let Tg := fun W : ℝ ↦ max (d.transform.ψ (I0 + xc * W) /
      (d.transform.ψ (I0 + xc * W) + Hp) - d.activity.g) 0
    (Tg Wi ≤ Tg Wa ∧ (0 < Tg Wi → Tg Wi < Tg Wa)) ∧
    ∀ Ta Ti x0 t Δ : ℝ,
      (referenceActivity d.activity.ν Ta x0 (t + Δ) - referenceActivity d.activity.ν Ta x0 t) -
        (referenceActivity d.activity.ν Ti x0 (t + Δ) - referenceActivity d.activity.ν Ti x0 t) =
      (Ta - Ti) * Real.exp (-d.activity.ν * t) * (1 - Real.exp (-d.activity.ν * Δ)) := by
  intro d Tg
  have hWa : 0 < I0 + xc * Wa := by nlinarith
  have hψ : d.transform.ψ (I0 + xc * Wi) < d.transform.ψ (I0 + xc * Wa) :=
    d.transform.increasing hWi hWa (by nlinarith)
  have hψ0 : 0 ≤ d.transform.ψ (I0 + xc * Wi) := d.transform.nonneg _
  have hshare : d.transform.ψ (I0 + xc * Wi) / (d.transform.ψ (I0 + xc * Wi) + Hp) <
      d.transform.ψ (I0 + xc * Wa) / (d.transform.ψ (I0 + xc * Wa) + Hp) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨⟨max_le_max (by linarith) le_rfl, fun hpos ↦ ?_⟩, fun Ta Ti x0 t Δ ↦ ?_⟩
  · have h1 : Tg Wi = d.transform.ψ (I0 + xc * Wi) / (d.transform.ψ (I0 + xc * Wi) + Hp) -
        d.activity.g := by
      rcases le_total (d.transform.ψ (I0 + xc * Wi) / (d.transform.ψ (I0 + xc * Wi) + Hp) -
        d.activity.g) 0 with h | h
      · have : Tg Wi = 0 := max_eq_right h
        linarith
      · exact max_eq_left h
    rw [h1]
    exact lt_max_of_lt_left (by linarith)
  · unfold referenceActivity
    rw [show -d.activity.ν * (t + Δ) = -d.activity.ν * t + -d.activity.ν * Δ by ring, Real.exp_add]
    ring

/-- For any case of noise. At the constant case this theorem is
`result_11_16_clause_2_reference`. -/
theorem result_11_16_clause_2_reference_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (Ra Ri : LearningReference experiment.data.toPhysicalNoiseData.data H)
    (succ : Fin N) {t h Γ εT ℓ : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hH : t + h ≤ H) (hℓ : 0 ≤ ℓ)
    (contrast : ∀ s ∈ Ioc 0 (t + h), |(Ra.target succ s - Ri.target succ s) - Γ| ≤ εT) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let xa := fun s ↦ Ra.path.IccExtend H.coe_nonneg s (.inr (.inl succ))
    let xi := fun s ↦ Ri.path.IccExtend H.coe_nonneg s (.inr (.inl succ))
    ℓ * ((1 - Real.exp (-ν * h)) * (Real.exp (-ν * t) * (Γ - (xa 0 - xi 0)) -
        εT * (2 - Real.exp (-ν * t)))) ≤
      ℓ * ((xa (t + h) - xa t) - (xi (t + h) - xi t)) := by
  intro ν xa xi
  have hν : 0 < ν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  have hHn := H.coe_nonneg
  have hTa := learningReference_target_integrable Ra succ
  have hTi := learningReference_target_integrable Ri succ
  have kernel (u a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b) (Tg : ℝ → ℝ)
      (hT : IntervalIntegrable Tg volume 0 H) :
      IntervalIntegrable (fun s ↦ Real.exp (-ν * (u - s)) * Tg s) volume a b := by
    apply IntervalIntegrable.continuousOn_mul
    · exact hT.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hHn]
        exact Icc_subset_Icc ha hb)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
  -- D(b) = e^{-ν(b-a)} D(a) + ν ∫_a^b e^{-ν(b-s)} ΔT
  have shift (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
      xa b - xi b = Real.exp (-ν * (b - a)) * (xa a - xi a) +
        ν * ∫ s in a..b, Real.exp (-ν * (b - s)) * (Ra.target succ s - Ri.target succ s) := by
    have e1 := learningReference_activity_shift Ra succ ha hab hb
    have e2 := learningReference_activity_shift Ri succ ha hab hb
    have hsub : (∫ s in a..b, Real.exp (-ν * (b - s)) * (Ra.target succ s - Ri.target succ s)) =
        (∫ s in a..b, Real.exp (-ν * (b - s)) * Ra.target succ s) -
          ∫ s in a..b, Real.exp (-ν * (b - s)) * Ri.target succ s := by
      rw [← intervalIntegral.integral_sub (kernel b a b ha hb hab _ hTa)
        (kernel b a b ha hb hab _ hTi)]
      congr 1
      funext s
      ring
    change Ra.path.IccExtend H.coe_nonneg b (.inr (.inl succ)) -
      Ri.path.IccExtend H.coe_nonneg b (.inr (.inl succ)) = _
    rw [e1, e2, hsub]
    change _ = Real.exp (-ν * (b - a)) * (Ra.path.IccExtend H.coe_nonneg a (.inr (.inl succ)) -
      Ri.path.IccExtend H.coe_nonneg a (.inr (.inl succ))) + ν * (_ - _)
    ring
  -- bounds on the weighted contrast integral over (a,b] ⊆ (0,t+h]
  have bound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t + h) :
      (Γ - εT) * (1 - Real.exp (-ν * (b - a))) ≤
        ν * ∫ s in a..b, Real.exp (-ν * (b - s)) * (Ra.target succ s - Ri.target succ s) ∧
      ν * ∫ s in a..b, Real.exp (-ν * (b - s)) * (Ra.target succ s - Ri.target succ s) ≤
        (Γ + εT) * (1 - Real.exp (-ν * (b - a))) := by
    have hbH : b ≤ H := hb.trans hH
    have hI : IntervalIntegrable (fun s ↦ Real.exp (-ν * (b - s)) *
        (Ra.target succ s - Ri.target succ s)) volume a b := by
      have := (kernel b a b ha hbH hab _ hTa).sub (kernel b a b ha hbH hab _ hTi)
      refine this.congr (fun s _ ↦ ?_)
      ring
    have hc (c : ℝ) : IntervalIntegrable (fun s ↦ Real.exp (-ν * (b - s)) * c) volume a b :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hval (c : ℝ) : ν * ∫ s in a..b, Real.exp (-ν * (b - s)) * c =
        c * (1 - Real.exp (-ν * (b - a))) := by
      rw [intervalIntegral.integral_mul_const, ← exp_decay_integral ν a b]
      ring
    have hsub (s : ℝ) (hs : s ∈ Ioc a b) : s ∈ Ioc 0 (t + h) :=
      ⟨lt_of_le_of_lt ha hs.1, hs.2.trans hb⟩
    have hd (s : ℝ) (hs : s ∈ Ioc a b) := abs_le.mp (contrast s (hsub s hs))
    constructor
    · rw [← hval]
      apply mul_le_mul_of_nonneg_left _ hν.le
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on (hc _).1 hI.1 measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_left (by linarith [(hd s hs).1]) (Real.exp_pos _).le
    · rw [← hval]
      apply mul_le_mul_of_nonneg_left _ hν.le
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on hI.1 (hc _).1 measurableSet_Ioc fun s hs ↦
        mul_le_mul_of_nonneg_left (by linarith [(hd s hs).2]) (Real.exp_pos _).le
  have hD1 := shift 0 t le_rfl ht (le_of_add_le_of_nonneg_left hH hh)
  have hD2 := shift t (t + h) ht (le_add_of_nonneg_right hh) hH
  have hB1 := (bound 0 t le_rfl ht (le_add_of_nonneg_right hh)).2
  have hB2 := (bound t (t + h) ht (le_add_of_nonneg_right hh) le_rfl).1
  simp only [sub_zero] at hD1 hB1
  rw [show t + h - t = h by ring] at hD2 hB2
  have he1 : 0 < Real.exp (-ν * h) := Real.exp_pos _
  have he2 : Real.exp (-ν * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he3 : 0 < Real.exp (-ν * t) := Real.exp_pos _
  apply mul_le_mul_of_nonneg_left _ hℓ
  have hDt : xa t - xi t ≤ Real.exp (-ν * t) * (xa 0 - xi 0) +
      (Γ + εT) * (1 - Real.exp (-ν * t)) := by linarith
  have hDth : Real.exp (-ν * h) * (xa t - xi t) + (Γ - εT) * (1 - Real.exp (-ν * h)) ≤
      xa (t + h) - xi (t + h) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hDt (sub_nonneg.mpr he2)]

/-- 11.16 (selection): a bounded read f with |f|≤R whose value is at least c-e on an event G of
failure at most ε has conditional mean at least c-e-2Rε/π on any event S of probability at
least π>0, when |c|≤R. No independence of S and G is used. -/
theorem conditional_mean_lower {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Measurable f) (S G : Set Ω) (hS : MeasurableSet S) (hG : MeasurableSet G)
    {c R π ε e : ℝ} (hπ : 0 < π) (hSμ : π ≤ μ.real S) (hGc : μ.real Gᶜ ≤ ε) (he : 0 ≤ e)
    (hR : ∀ z, |f z| ≤ R) (hc : |c| ≤ R) (hgood : ∀ z ∈ G, c - e ≤ f z) :
    c - e - 2 * R * ε / π ≤ (∫ z in S, f z ∂μ) / μ.real S := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hc
  have hε0 : 0 ≤ ε := measureReal_nonneg.trans hGc
  have hSpos : 0 < μ.real S := hπ.trans_le hSμ
  let g : Ω → ℝ := fun z ↦ (c - e) - 2 * R * Gᶜ.indicator 1 z
  have hgf : ∀ z, g z ≤ f z := by
    intro z
    by_cases hz : z ∈ G
    · simp only [g, Set.indicator_of_notMem (show z ∉ Gᶜ from fun h ↦ h hz), mul_zero, sub_zero]
      exact hgood z hz
    · simp only [g, Set.indicator_of_mem (show z ∈ Gᶜ from hz), Pi.one_apply, mul_one]
      have := (abs_le.mp (hR z)).1
      have := (abs_le.mp hc).2
      linarith
  have hfi : Integrable f μ := by
    refine Integrable.of_bound hf.aestronglyMeasurable R (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hR z
  have hgi : Integrable g μ :=
    (integrable_const _).sub ((integrable_const (1 : ℝ)).indicator hG.compl |>.const_mul _)
  have hint : ∫ z in S, g z ∂μ = (c - e) * μ.real S - 2 * R * μ.real (S ∩ Gᶜ) := by
    have h1 : ∫ z in S, g z ∂μ = ∫ z in S, (c - e) ∂μ - ∫ z in S, 2 * R * Gᶜ.indicator 1 z ∂μ :=
      integral_sub (integrable_const _)
        ((((integrable_const (1 : ℝ)).indicator hG.compl).const_mul (2 * R)).integrableOn)
    rw [h1, setIntegral_const, integral_const_mul, setIntegral_indicator hG.compl]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    ring
  have hmono : ∫ z in S, g z ∂μ ≤ ∫ z in S, f z ∂μ :=
    setIntegral_mono_on hgi.integrableOn hfi.integrableOn hS (fun z _ ↦ hgf z)
  have hSG : μ.real (S ∩ Gᶜ) ≤ ε := (measureReal_mono Set.inter_subset_right).trans hGc
  have hlow : (c - e) * μ.real S - 2 * R * ε ≤ ∫ z in S, f z ∂μ := by
    nlinarith [mul_le_mul_of_nonneg_left hSG (by linarith : (0 : ℝ) ≤ 2 * R)]
  rw [le_div_iff₀ hSpos]
  have h1 : 2 * R * ε / π * μ.real S ≥ 2 * R * ε := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hπ]
    exact mul_le_mul_of_nonneg_left hSμ (by positivity)
  nlinarith

/-- For any case of noise. At the constant case this theorem is `result_11_16_clause_3`. -/
theorem result_11_16_clause_3_general (Ca Ci : NoiseLearning Ω N n T Λ J 𝒩) (succ : Fin N)
    (rateA rateI : Ω → ℝ → ℝ) (Sa Si : Set Ω) {t Δ R0 ℓ ecal Rlo Rmax πa πi ra ri : ℝ}
    (ht : t ∈ Icc 0 (min (Ca.run.horizon : ℝ) (Ci.run.horizon : ℝ)))
    (htΔ : t + Δ ∈ Icc 0 (min (Ca.run.horizon : ℝ) (Ci.run.horizon : ℝ)))
    (hℓ : 0 ≤ ℓ) (hcal : 0 ≤ ecal)
    (hSa : MeasurableSet Sa) (hSi : MeasurableSet Si) (hπa : 0 < πa) (hπi : 0 < πi)
    (protocolA : πa ≤ Ca.run.data.μ.real Sa) (protocolI : πi ≤ Ci.run.data.μ.real Si)
    (measA : ∀ s, Measurable fun z ↦ rateA z s) (measI : ∀ s, Measurable fun z ↦ rateI z s)
    (scaleA : ∀ z s, Rlo ≤ rateA z s ∧ rateA z s ≤ Rlo + Rmax)
    (scaleI : ∀ z s, Rlo ≤ rateI z s ∧ rateI z s ≤ Rlo + Rmax)
    (calibrationA : ∀ z ∈ Ca.run.good, ∀ s ∈ ({t, t + Δ} : Set ℝ),
      |rateA z s - (R0 + ℓ * Ca.run.coordinate z (.inr (.inl succ)) s)| ≤ ecal)
    (calibrationI : ∀ z ∈ Ci.run.good, ∀ s ∈ ({t, t + Δ} : Set ℝ),
      |rateI z s - (R0 + ℓ * Ci.run.coordinate z (.inr (.inl succ)) s)| ≤ ecal)
    (gapA : ∀ z ∈ Ca.run.good, ra ≤ ℓ * (Ca.run.refCoordinate z (.inr (.inl succ)) (t + Δ) -
      Ca.run.refCoordinate z (.inr (.inl succ)) t))
    (gapI : ∀ z ∈ Ci.run.good, ℓ * (Ci.run.refCoordinate z (.inr (.inl succ)) (t + Δ) -
      Ci.run.refCoordinate z (.inr (.inl succ)) t) ≤ ri)
    (hra : |ra| ≤ Rmax) (hri : |ri| ≤ Rmax) :
    let εRa := ℓ * Ca.run.control.error + ecal
    let εRi := ℓ * Ci.run.control.error + ecal
    (ra - ri) - 2 * εRa - 2 * εRi -
        2 * Rmax * (Ca.run.control.failure / πa + Ci.run.control.failure / πi) ≤
      (∫ z in Sa, (rateA z (t + Δ) - rateA z t) ∂Ca.run.data.μ) / Ca.run.data.μ.real Sa -
        (∫ z in Si, (rateI z (t + Δ) - rateI z t) ∂Ci.run.data.μ) / Ci.run.data.μ.real Si := by
  intro εRa εRi
  have htA : t ∈ Icc 0 (Ca.run.horizon : ℝ) := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htI : t ∈ Icc 0 (Ci.run.horizon : ℝ) := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have htΔA : t + Δ ∈ Icc 0 (Ca.run.horizon : ℝ) := ⟨htΔ.1, htΔ.2.trans (min_le_left _ _)⟩
  have htΔI : t + Δ ∈ Icc 0 (Ci.run.horizon : ℝ) := ⟨htΔ.1, htΔ.2.trans (min_le_right _ _)⟩
  have hEnn (C : LearningRun Ω N n T Λ J 𝒩) : 0 ≤ C.control.error := by
    unfold LearningCorridorControl.error learningCorridorError
    have h0 := C.control.hd0
    have h1 := C.control.hdw
    have h2 := C.control.hΔu
    have h3 := C.control.hΔq
    positivity
  have hEa := hEnn Ca.run
  have hEi := hEnn Ci.run
  have incBound (rate : Ω → ℝ → ℝ) (hsc : ∀ z s, Rlo ≤ rate z s ∧ rate z s ≤ Rlo + Rmax) (z : Ω) :
      |rate z (t + Δ) - rate z t| ≤ Rmax := by
    rw [abs_le]
    constructor <;> linarith [(hsc z (t + Δ)).1, (hsc z (t + Δ)).2, (hsc z t).1, (hsc z t).2]
  have goodA : ∀ z ∈ Ca.run.good, ra - 2 * εRa ≤ rateA z (t + Δ) - rateA z t := by
    intro z hz
    have c1 := abs_le.mp (calibrationA z hz (t + Δ) (by simp))
    have c0 := abs_le.mp (calibrationA z hz t (by simp))
    have d1 := abs_le.mp
      (learningRun_coordinate_distance Ca.run z hz (.inr (.inl succ)) (t + Δ) htΔA)
    have d0 := abs_le.mp (learningRun_coordinate_distance Ca.run z hz (.inr (.inl succ)) t htA)
    have g := gapA z hz
    have m1 := mul_le_mul_of_nonneg_left d1.1 hℓ
    have m0 := mul_le_mul_of_nonneg_left d0.2 hℓ
    simp only [εRa]
    nlinarith
  have goodI : ∀ z ∈ Ci.run.good, -ri - 2 * εRi ≤ -(rateI z (t + Δ) - rateI z t) := by
    intro z hz
    have c1 := abs_le.mp (calibrationI z hz (t + Δ) (by simp))
    have c0 := abs_le.mp (calibrationI z hz t (by simp))
    have d1 := abs_le.mp
      (learningRun_coordinate_distance Ci.run z hz (.inr (.inl succ)) (t + Δ) htΔI)
    have d0 := abs_le.mp (learningRun_coordinate_distance Ci.run z hz (.inr (.inl succ)) t htI)
    have g := gapI z hz
    have m1 := mul_le_mul_of_nonneg_left d1.2 hℓ
    have m0 := mul_le_mul_of_nonneg_left d0.1 hℓ
    simp only [εRi]
    nlinarith
  have hA := conditional_mean_lower (μ := Ca.run.data.μ) (fun z ↦ rateA z (t + Δ) - rateA z t)
    ((measA _).sub (measA _)) Sa Ca.run.good hSa (learningRun_good_spec Ca.run).1 hπa protocolA
    (learningRun_good_spec Ca.run).2.2 (by positivity) (incBound rateA scaleA) hra goodA
  have hI := conditional_mean_lower (μ := Ci.run.data.μ) (fun z ↦ -(rateI z (t + Δ) - rateI z t))
    ((measI _).sub (measI _)).neg Si Ci.run.good hSi (learningRun_good_spec Ci.run).1 hπi protocolI
    (learningRun_good_spec Ci.run).2.2 (by positivity)
    (fun z ↦ by rw [abs_neg]; exact incBound rateI scaleI z) (by rw [abs_neg]; exact hri) goodI
  rw [integral_neg, neg_div] at hI
  have hsplit : 2 * Rmax * (Ca.run.control.failure / πa + Ci.run.control.failure / πi) =
      2 * Rmax * Ca.run.control.failure / πa + 2 * Rmax * Ci.run.control.failure / πi := by ring
  linarith

/-! ### 11.10 (SW7), 11.12 (SB1): the complete input rate with both writers -/

/-- 11.10 (SW7), 11.12 (SB1): every coordinate of a verified continuing reference is its start
plus the integral of its complete drift, at every time of [0,H]. -/
theorem learningReference_integral (R : LearningReference d H)
    (j : CoordinateIndex (Fin N) n T Λ) {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) :
    R.path.IccExtend H.coe_nonneg s j = R.start.val j +
      ∫ u in (0:ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u j := by
  have hp : R.path ⟨s, hs⟩ j = R.free ⟨s, hs⟩ j := by rw [learningReference_floor_inactive R]
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs, hp]
  have hi : IntervalIntegrable (learningForcing d H.coe_nonneg R.input R.mode R.path)
      volume 0 s := R.integrable.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc le_rfl hs.2)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ u in (0 : ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u j) =
    (∫ u in (0 : ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u) j at hc
  change R.start.val j + (∫ u in (0 : ℝ)..s,
    learningForcing d H.coe_nonneg R.input R.mode R.path u) j + 0 = _
  rw [add_zero, hc]

/-- 11.10 (SW7), 11.12 (SB1): at almost every time of (0,H) every coordinate of a verified
continuing reference has its complete drift as derivative. -/
theorem learningReference_ae_deriv (R : LearningReference d H) :
    ∀ᵐ t, t ∈ Ioo 0 (H : ℝ) → ∀ j, HasDerivAt (fun s ↦ R.path.IccExtend H.coe_nonneg s j)
      (learningForcing d H.coe_nonneg R.input R.mode R.path t j) t := by
  have hj (j : CoordinateIndex (Fin N) n T Λ) : IntervalIntegrable
      (fun u ↦ learningForcing d H.coe_nonneg R.input R.mode R.path u j) volume 0 H := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have h := fun j ↦ (hj j).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.mpr h] with t ht htI j
  have hmem : t ∈ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le H.coe_nonneg]
    exact ⟨htI.1.le, htI.2.le⟩
  have hd := ((ht j) hmem 0
    (by rw [uIcc_of_le H.coe_nonneg]; exact ⟨le_rfl, H.coe_nonneg⟩)).const_add
    (R.start.val j)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
  exact learningReference_integral R j ⟨hs.1.le, hs.2.le⟩

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_3`. -/
theorem result_11_10_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ H) (u q : Fin N → ℝ) (fixed : ∀ s ∈ Ioo a b, R.input s = u ∧ R.mode s = q) :
    let d := experiment.data.toPhysicalNoiseData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let drift := fun s ↦ assembledDrift d u q (st s)
    let I := fun (l : Fin N) (s : ℝ) ↦ rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (st s) j))
      (fun j ↦ d.residue (mindTrace (st s) j)) (mindRelation (st s)) (mindActivity (st s)) l
    ∀ᵐ t, t ∈ Ioo a b →
      (∀ j, drift t (.inr (.inl j)) = d.activity.ν * (R.target j t - mindActivity (st t) j)) ∧
      ∀ (Dv : Fin N → (Fin n → T → ℝ) →L[ℝ] ℝ) (Dr : Fin N → (Λ → ℝ) →L[ℝ] ℝ) (ψ' : Fin N → ℝ),
      (∀ l, HasFDerivAt (d.drive (u l) (q l)) (Dv l) (mindValue (st t) l)) →
      (∀ l, HasFDerivAt d.residue (Dr l) (mindTrace (st t) l)) →
      (∀ l, HasDerivAt (I l) (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j)))) t) ∧
      ((∀ l, HasDerivAt d.transform.ψ (ψ' l) (I l t)) → ∀ i,
        HasDerivAt (R.useful i) (ψ' i * (Dv i (fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) +
          Dr i (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) +
          ∑ j, (drift t (.inl (i, j)) * mindActivity (st t) j +
            mindRelation (st t) i j * drift t (.inr (.inl j))))) t ∧
        HasDerivAt (R.rest i) (∑ l ∈ Finset.univ.erase i, ψ' l *
          (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
          Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
          ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
            mindRelation (st t) l j * drift t (.inr (.inl j))))) t) := by
  intro d st drift I
  filter_upwards [learningReference_ae_deriv R] with t hder ht
  have htH : t ∈ Ioo 0 (H : ℝ) := ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hfix := fixed t ht
  have hcoord (c : CoordinateIndex (Fin N) n T Λ) : HasDerivAt (fun s ↦ st s c) (drift t c) t := by
    have h := hder htH c
    have he : learningForcing d H.coe_nonneg R.input R.mode R.path t c = drift t c := by
      simp only [learningForcing, drift, hfix.1, hfix.2]
      rfl
    rw [he] at h
    exact h
  have hev : ∀ᶠ s in 𝓝 t, R.input s = u ∧ R.mode s = q := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact fixed s hs
  refine ⟨fun j ↦ ?_, fun Dv Dr ψ' hDv hDr ↦ ?_⟩
  · simp only [drift, assembledDrift, Sum.elim_inr, Sum.elim_inl, LearningReference.target,
      hfix.1, hfix.2]
    rfl
  have hI (l : Fin N) : HasDerivAt (I l) (Dv l (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) +
      Dr l (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) +
      ∑ j, (drift t (.inl (l, j)) * mindActivity (st t) j +
        mindRelation (st t) l j * drift t (.inr (.inl j)))) t := by
    have hv : HasDerivAt (fun s ↦ mindValue (st s) l)
        (fun b τ ↦ drift t (.inr (.inr (.inl (l, b, τ))))) t :=
      hasDerivAt_pi.mpr fun b ↦ hasDerivAt_pi.mpr fun τ ↦ hcoord _
    have hr : HasDerivAt (fun s ↦ mindTrace (st s) l)
        (fun r ↦ drift t (.inr (.inr (.inr (l, r))))) t :=
      hasDerivAt_pi.mpr fun r ↦ hcoord _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
      (hcoord (.inl (l, j))).mul (hcoord (.inr (.inl j))))
    have h := (((hDv l).comp_hasDerivAt t hv).add ((hDr l).comp_hasDerivAt t hr)).add hsum
    convert h using 1 <;> rfl
  refine ⟨hI, fun hψ i ↦ ⟨?_, ?_⟩⟩
  · refine ((hψ i).comp t (hI i)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    simp only [LearningReference.useful, assembledInputs, Function.comp_apply, hs.1, hs.2]
    rfl
  · have hsum := HasDerivAt.fun_sum (u := Finset.univ.erase i) (fun l _ ↦ (hψ l).comp t (hI l))
    refine (hsum.const_add d.activity.σ).congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    simp only [LearningReference.rest, assembledInputs, Function.comp_apply, hs.1, hs.2]
    rfl

/-! ### 11.10 (SW9, SW2): a break fades only as the complete equations make it fade -/

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_5`. -/
theorem result_11_10_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (ℓ : Fin N) {t0 t : ℝ}
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    (∀ i j, mindRelation (st t) i j = mindRelation (st t0) i j +
      ∫ s in t0..t, assembledDrift d (R.input s) (R.mode s) (st s) (.inl (i, j))) ∧
    ((∀ s ∈ Ioc t0 t, R.target ℓ s = 0) →
      mindActivity (st t) ℓ = mindActivity (st t0) ℓ * Real.exp (-d.activity.ν * (t - t0)) ∧
      ∀ l, mindTrace (st t) ℓ l = traceDecay (d.rate l) d.activity.ν (mindTrace (st t0) ℓ l)
        (mindActivity (st t0) ℓ) (t - t0)) := by
  intro d st
  have hHn := H.coe_nonneg
  have hint (c : CoordinateIndex (Fin N) n T Λ) (a : ℝ) (ha : 0 ≤ a) (haH : a ≤ H) :
      IntervalIntegrable (fun u ↦ learningForcing d hHn R.input R.mode R.path u c) volume 0 a := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
    have h1 : IntervalIntegrable (fun u ↦ proj (learningForcing d hHn R.input R.mode R.path u))
        volume 0 H := ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
    exact h1.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hHn]
      exact Icc_subset_Icc le_rfl haH)
  refine ⟨fun i j ↦ ?_, fun hzero ↦ ⟨?_, fun l ↦ ?_⟩⟩
  · have e1 := learningReference_integral R (.inl (i, j)) ⟨h0.trans ht, hH⟩
    have e0 := learningReference_integral R (.inl (i, j)) ⟨h0, ht.trans hH⟩
    have hs := intervalIntegral.integral_interval_sub_left (hint (.inl (i, j)) t (h0.trans ht) hH)
      (hint (.inl (i, j)) t0 h0 (ht.trans hH))
    change mindRelation (st t) i j = mindRelation (st t0) i j +
      ∫ s in t0..t, learningForcing d hHn R.input R.mode R.path s (.inl (i, j))
    change st t (.inl (i, j)) = st t0 (.inl (i, j)) + _
    rw [← hs]
    change R.path.IccExtend hHn t (.inl (i, j)) = R.path.IccExtend hHn t0 (.inl (i, j)) + _
    rw [e1, e0]
    ring
  · have hx := learningReference_activity_const R ℓ h0 ht hH hzero
    change R.path.IccExtend hHn t (.inr (.inl ℓ)) =
      R.path.IccExtend hHn t0 (.inr (.inl ℓ)) * Real.exp (-d.activity.ν * (t - t0))
    rw [hx]
    unfold referenceActivity
    ring
  · -- the trace solves λ(x-r) with x the decaying activity; compare with traceDecay
    set lr := d.rate l
    set ν := d.activity.ν
    set x0 := mindActivity (st t0) ℓ
    set r0 := mindTrace (st t0) ℓ l
    let r : ℝ → ℝ := fun s ↦ R.path.IccExtend hHn s (.inr (.inr (.inr (ℓ, l))))
    let x : ℝ → ℝ := fun s ↦ R.path.IccExtend hHn s (.inr (.inl ℓ))
    have hxc : Continuous x := (continuous_apply _).comp (R.path.IccExtend hHn).continuous
    have hrc : Continuous r := (continuous_apply _).comp (R.path.IccExtend hHn).continuous
    have hfc : Continuous (fun u ↦ lr * (x u - r u)) := continuous_const.mul (hxc.sub hrc)
    have hrd (s : ℝ) (hs : s ∈ Ioo 0 (H : ℝ)) : HasDerivAt r (lr * (x s - r s)) s := by
      have hd := ((hfc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add
        (R.start.val (.inr (.inr (.inr (ℓ, l)))))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact learningReference_integral R _ ⟨hu.1.le, hu.2.le⟩
    have hxdecay (s : ℝ) (hs : s ∈ Icc t0 t) : x s = x0 * Real.exp (-ν * (s - t0)) := by
      have h := learningReference_activity_const R ℓ h0 hs.1 (hs.2.trans hH)
        (c := 0) (fun u hu ↦ hzero u ⟨hu.1, hu.2.trans hs.2⟩)
      change x s = referenceActivity ν 0 x0 (s - t0) at h
      rw [h]
      unfold referenceActivity
      ring
    let rb : ℝ → ℝ := fun s ↦ traceDecay lr ν r0 x0 (s - t0)
    have hrbd (s : ℝ) : HasDerivAt rb (lr * (x0 * Real.exp (-ν * (s - t0)) - rb s)) s := by
      have h := (traceDecay_deriv lr ν r0 x0 (s - t0)).comp s ((hasDerivAt_id s).sub_const t0)
      rw [mul_one] at h
      exact h
    rcases ht.lt_or_eq with hlt | heq
    · let φ : ℝ → ℝ := fun s ↦ Real.exp (lr * s) * (r s - rb s)
      have hφc : ContinuousOn φ (Icc t0 t) := by
        have hrbc : Continuous rb := continuous_iff_continuousAt.mpr fun s ↦ (hrbd s).continuousAt
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hrc.sub hrbc)).continuousOn
      have hφd : ∀ s ∈ Ioo t0 t, HasDerivAt φ 0 s := by
        intro s hs
        have hsH : s ∈ Ioo 0 (H : ℝ) := ⟨lt_of_le_of_lt h0 hs.1, lt_of_lt_of_le hs.2 hH⟩
        have he : HasDerivAt (fun s ↦ Real.exp (lr * s)) (Real.exp (lr * s) * lr) s := by
          have := ((hasDerivAt_id s).const_mul lr).exp
          simpa [mul_comm] using this
        have hd := he.mul ((hrd s hsH).sub (hrbd s))
        refine hd.congr_deriv ?_
        rw [hxdecay s ⟨hs.1.le, hs.2.le⟩]
        simp only [Pi.sub_apply]
        ring
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt hφc hφd
      have hrb0 : rb t0 = r t0 := by
        simp only [rb, sub_self, traceDecay]
        split_ifs <;> simp only [mul_zero, Real.exp_zero, mul_one, sub_self, zero_div,
          add_zero] <;> rfl
      have hφ0 : φ t0 = 0 := by
        simp only [φ, hrb0, sub_self, mul_zero]
      have hφt : φ t = 0 := by
        have h := hcd.symm
        rw [div_eq_zero_iff] at h
        rcases h with h | h
        · linarith
        · linarith
      have hpos := Real.exp_pos (lr * t)
      have : r t - rb t = 0 := by
        rcases mul_eq_zero.mp hφt with h | h
        · linarith
        · exact h
      change r t = rb t
      linarith
    · subst heq
      simp only [sub_self, traceDecay]
      split_ifs <;> simp only [mul_zero, Real.exp_zero, mul_one, sub_self, zero_div,
          add_zero] <;> rfl

/-! ### 11.14 (SF19, ¶8): the old view and the persistence of a completed change -/

/-- 11.14 (SF2), (SF4): the symmetric common target is nondecreasing in total new activity. -/
theorem symmetric_target_mono {Mr I W Hx g X Y : ℝ} (hM : 0 ≤ Mr) (hI : 0 ≤ I) (hW : 0 < W)
    (hH : 0 < Hx) (hX : 0 ≤ X) (hXY : X ≤ Y) :
    max ((I + W * X) / (Hx + Mr * (I + W * X)) - g) 0 ≤
      max ((I + W * Y) / (Hx + Mr * (I + W * Y)) - g) 0 := by
  have hA : 0 ≤ I + W * X := by positivity
  have hB : I + W * X ≤ I + W * Y := by nlinarith
  have hdA : 0 < Hx + Mr * (I + W * X) := by positivity
  have hdB : 0 < Hx + Mr * (I + W * Y) := by nlinarith
  apply max_le_max _ le_rfl
  apply sub_le_sub_right
  rw [div_le_div_iff₀ hdA hdB]
  nlinarith

/-- 11.14 (¶8): in the symmetric held comparison x_j'=ν(T(Σx)-x_j), if every member starts at
or above need and the common target at total M·need exceeds need, every member stays at or
above need at every later time: restoring the conditions does not undo the completed change. -/
theorem symmetric_high_invariant {M : ℕ} {ν I W Hx g need : ℝ} (hν : 0 < ν) (hI : 0 ≤ I)
    (hW : 0 < W) (hH : 0 < Hx) (hn : 0 ≤ need) (x : Fin M → ℝ → ℝ)
    (hx : ∀ j, ∀ t, 0 ≤ t → HasDerivAt (x j) (ν * (max ((I + W * ∑ k, x k t) /
      (Hx + M * (I + W * ∑ k, x k t)) - g) 0 - x j t)) t)
    (hstart : ∀ j, need ≤ x j 0)
    (hhigh : need < max ((I + W * (M * need)) / (Hx + M * (I + W * (M * need))) - g) 0) :
    ∀ t, 0 ≤ t → ∀ j, need ≤ x j t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, j1, hj1⟩ := hcon
  set S := {t : ℝ | t ∈ Icc 0 t1 ∧ ∃ j, x j t < need} with hSdef
  have hSne : S.Nonempty := ⟨t1, ⟨ht1, le_rfl⟩, j1, hj1⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set τ := sInf S with hτ
  have hτ0 : 0 ≤ τ := le_csInf hSne fun t ht ↦ ht.1.1
  have hτ1 : τ ≤ t1 := csInf_le hSbdd ⟨⟨ht1, le_rfl⟩, j1, hj1⟩
  -- before τ every member is high
  have before : ∀ s, 0 ≤ s → s < τ → ∀ j, need ≤ x j s := by
    intro s hs hsτ j
    by_contra h
    push Not at h
    have : τ ≤ s := csInf_le hSbdd ⟨⟨hs, hsτ.le.trans hτ1⟩, j, h⟩
    linarith
  -- at τ every member is high
  have at_τ : ∀ j, need ≤ x j τ := by
    intro j
    rcases hτ0.lt_or_eq with hpos | hzero
    · have hc : ContinuousAt (x j) τ := (hx j τ hτ0).continuousAt
      have hlim : Tendsto (x j) (𝓝[<] τ) (𝓝 (x j τ)) := hc.tendsto.mono_left nhdsWithin_le_nhds
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
      exact before s hs.1.le hs.2 j
    · rw [← hzero]
      exact hstart j
  have hsum : (M : ℝ) * need ≤ ∑ k, x k τ := by
    have := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ at_τ k
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hT : need < max ((I + W * ∑ k, x k τ) / (Hx + M * (I + W * ∑ k, x k τ)) - g) 0 :=
    lt_of_lt_of_le hhigh (symmetric_target_mono (Nat.cast_nonneg M) hI hW hH (by positivity) hsum)
  -- just after τ every member stays high
  have after : ∀ j, ∀ᶠ s in 𝓝[>] τ, need ≤ x j s := by
    intro j
    rcases (at_τ j).lt_or_eq with hgt | heq
    · have hc : ContinuousAt (x j) τ := (hx j τ hτ0).continuousAt
      exact (hc.eventually (lt_mem_nhds hgt)).filter_mono nhdsWithin_le_nhds |>.mono
        fun s hs ↦ hs.le
    · have hd := hx j τ hτ0
      have hpos : 0 < ν * (max ((I + W * ∑ k, x k τ) / (Hx + M * (I + W * ∑ k, x k τ)) - g) 0 -
          x j τ) := mul_pos hν (by rw [← heq]; linarith)
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono τ (fun s (hs : s ∈ Ioi τ) ↦ ne_of_gt hs))
      filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with s hs hsτ
      rw [slope_def_field] at hs
      have hst : 0 < s - τ := sub_pos.mpr hsτ
      have := (lt_div_iff₀ hst).mp hs
      rw [zero_mul] at this
      linarith
  have hall : ∀ᶠ s in 𝓝[>] τ, ∀ j, need ≤ x j s := eventually_all.mpr after
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hτS : τ ∉ S := fun h ↦ by
    obtain ⟨_, j, hj⟩ := h
    linarith [at_τ j]
  obtain ⟨s, hsS, hsu⟩ := exists_lt_of_csInf_lt hSne (show sInf S < u from hu)
  have hsτ : τ ≤ s := csInf_le hSbdd hsS
  have hsτ' : τ < s := lt_of_le_of_ne hsτ (fun h ↦ hτS (h ▸ hsS))
  obtain ⟨_, j, hj⟩ := hsS
  have := hsub ⟨hsτ', hsu⟩ j
  linarith

end
end MindFormal
