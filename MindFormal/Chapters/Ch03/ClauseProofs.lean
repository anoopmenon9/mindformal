import MindFormal.Chapters.Ch03.Proofs
import MindFormal.Run.ReferenceConvolution
import MindFormal.Chapters.Ch03.Confidence
import MindFormal.Equations.TargetCompletion
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The definitions, lemmas and general forms (`…_general`, for any case of noise) that
chapter 3's clause theorems in `Chapters/Ch03` use. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 03.12, 03.19 helper; ORDER O03. Own conditions: held paths from starts
toward constant targets at rate ν>0 (hν), requirements, a first selection of
label i at time t (hf) and a start of i below its requirement (hs). Conclusion:
the requirement is below the target of i and t is its logarithmic arrival. -/
theorem firstAt_reference_time {M : ℕ} {ν : ℝ} (hν : 0 < ν)
    (target start need : Fin M → ℝ) {t : ℝ} {i : Fin M}
    (hf : FirstAt (fun j ↦ referenceActivity ν (target j) (start j)) need t i)
    (hs : start i < need i) :
    need i < target i ∧ t = passageTime ν (target i) (start i) (need i) := by
  have hreach : need i < target i := by
    by_contra h
    exact (not_le_of_gt (unreachable_reference hν hs (le_of_not_gt h) hf.1)) hf.2.1
  refine ⟨hreach, le_antisymm ?_ ((qualification_iff hν hs hreach).1 hf.2.1)⟩
  by_contra h
  have hb := hf.2.2.1 _ (passageTime_pos hν hs hreach).le (lt_of_not_ge h) i
  dsimp only at hb
  rw [referenceActivity_at_passage hν hs hreach] at hb
  exact lt_irrefl _ hb

/-- For any case of noise. At the constant case this theorem is
`result_03_7_clause_7`. -/
theorem result_03_7_clause_7_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) :
    (∀ (path read : ℝ → ℝ) (L ω : ℝ), Continuous read → Tendsto path atTop (𝓝 L) →
      ω < read L → ∃ t, 0 ≤ t ∧ ω < read (path t)) ∧
    (∀ h : ℝ, 0 < h →
      Tendsto (referenceActivity experiment.data.data.activity.ν h 0) atTop (𝓝 h) ∧
      ∀ t, 0 ≤ t → referenceActivity experiment.data.data.activity.ν h 0 t < h) := by
  refine ⟨fun path read L ω hc hpath hL ↦ ?_, fun h hh ↦ ?_⟩
  · have hlim := (hc.tendsto L).comp hpath
    obtain ⟨T0, hT0⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds hL))
    exact ⟨max T0 0, le_max_right _ _, hT0 _ (le_max_left _ _)⟩
  · have hν := experiment.data.data.activity.ν_pos
    exact ⟨reference_target_limit hν h 0,
      fun t ht ↦ unreachable_reference hν hh le_rfl ht⟩

/-- For any case of noise. At the constant case this theorem is
`result_03_7_clause_9`. -/
theorem result_03_7_clause_9_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (a h : Fin M → ℝ) (hh : ∀ j, 0 < h j) (i : Fin M) :
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν (a j) 0) h t i) ↔
      h i < a i ∧ (∀ j, h j < a j → h i / a i ≤ h j / a j) ∧
      (∀ j, h j < a j → h i / a i = h j / a j → i ≤ j)) ∧
    (∀ (c : Fin M → ℝ) (ω : ℝ), (∀ j, h j = ω - c j) → ∀ j,
      Tendsto (fun t ↦ referenceActivity experiment.data.data.activity.ν (a j) 0 t + c j)
        atTop (𝓝 (ω + (a j - h j)))) ∧
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2, 10] j) 0) ![1, 6] t 0) ∧
      ((![2, 10] : Fin 2 → ℝ) 0 - (![1, 6] : Fin 2 → ℝ) 0 <
        (![2, 10] : Fin 2 → ℝ) 1 - (![1, 6] : Fin 2 → ℝ) 1)) := by
  have hν := experiment.data.data.activity.ν_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [firstAt_exists_iff_reachableWinner a (fun _ ↦ 0) h hν (fun j ↦ hh j) i]
    simp only [ReachableWinner, climbFraction, sub_zero]
  · intro c ω hc j
    have hl := (reference_target_limit hν (a j) 0).add_const (c j)
    convert hl using 2
    rw [hc j]
    ring
  · refine ⟨?_, by norm_num⟩
    apply (firstAt_exists_iff_reachableWinner ![2, 10] (fun _ ↦ 0) ![1, 6] hν
      (fun j ↦ by fin_cases j <;> norm_num) 0).2
    refine ⟨by norm_num, fun j _ ↦ ?_, fun j _ he ↦ ?_⟩
    · fin_cases j <;> norm_num [climbFraction]
    · fin_cases j
      · exact le_rfl
      · norm_num [climbFraction] at he

/-- For any case of noise. At the constant case this theorem is
`result_03_12_clause_2`. -/
theorem result_03_12_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (a : Fin M → ℝ) (read : ℝ → ℝ) (ω : ℝ) (ha : ∀ j, 0 ≤ a j) (hc : Continuous read)
    (hm : MonotoneOn read (Ici 0)) :
    ((¬ Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x}) → ∀ t i, ¬ ScoreFirstAt
      (fun j s ↦ read (referenceActivity experiment.data.data.activity.ν (a j) 0 s)) ω t i) ∧
    (Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x} → 0 < scoreRequirement read ω →
      (∀ j, extendedPassageTime experiment.data.data.activity.ν (a j) 0
          (scoreRequirement read ω) =
        if scoreRequirement read ω < a j then
          ((passageTime experiment.data.data.activity.ν (a j) 0
            (scoreRequirement read ω) : ℝ) : WithTop ℝ) else ⊤) ∧
      ∀ t i, ScoreFirstAt
        (fun j s ↦ read (referenceActivity experiment.data.data.activity.ν (a j) 0 s)) ω t i ↔
        scoreRequirement read ω < a i ∧ (∀ j, a j ≤ a i) ∧ (∀ j, a j = a i → i ≤ j) ∧
        t = passageTime experiment.data.data.activity.ν (a i) 0 (scoreRequirement read ω)) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hnn (j : Fin M) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ referenceActivity ν (a j) 0 s :=
    reference_nonnegative hν.le (ha j) le_rfl hs
  refine ⟨fun hne t i hf ↦ ?_, fun hne hpos ↦ ?_⟩
  · exact (not_le_of_gt (score_empty hne _ (hnn i t hf.1))) hf.2.1
  set h := scoreRequirement read ω with hdef
  have hthr := score_threshold hc hm hne
  refine ⟨fun j ↦ ?_, fun t i ↦ ?_⟩
  · simp only [extendedPassageTime, not_le.mpr hpos, ite_false]
  have hbridge := scoreFirstAt_iff_firstAt
    (fun j s ↦ read (referenceActivity ν (a j) 0 s)) (fun j ↦ referenceActivity ν (a j) 0)
    (fun _ ↦ h) ω t i (fun j ↦ hc.comp (by unfold referenceActivity; fun_prop))
    (fun j ↦ by
      rw [referenceActivity_zero]
      exact lt_of_not_ge fun hq ↦ (not_le_of_gt hpos) ((hthr.2 0 le_rfl).mp hq))
    (fun j s hs ↦ hthr.2 _ (hnn j s hs))
  rw [hbridge]
  constructor
  · intro hf
    obtain ⟨hreach, ht⟩ := firstAt_reference_time hν a (fun _ ↦ 0) (fun _ ↦ h) hf hpos
    obtain ⟨-, hmin, hprio⟩ := (firstAt_exists_iff_reachableWinner a (fun _ ↦ 0) (fun _ ↦ h)
      hν (fun _ ↦ hpos) i).1 ⟨t, hf⟩
    simp only [climbFraction, sub_zero] at hmin hprio
    have hai : 0 < a i := hpos.trans hreach
    have hmax : ∀ j, a j ≤ a i := by
      intro j
      by_cases hj : h < a j
      · exact (div_le_div_iff_of_pos_left hpos hai (hpos.trans hj)).1 (hmin j hj)
      · exact (le_of_not_gt hj).trans hreach.le
    refine ⟨hreach, hmax, fun j hj ↦ hprio j (by rw [hj]; exact hreach) (by rw [hj]), ht⟩
  · rintro ⟨hreach, hmax, hprio, ht⟩
    obtain ⟨t', hf'⟩ := largest_target_first a hν hpos i hreach hmax hprio
    have ht' := (firstAt_reference_time hν a (fun _ ↦ 0) (fun _ ↦ h) hf' hpos).2
    rw [ht, ← ht']
    exact hf'

/-- 03.19 helper; ORDER O03. The requirement inf{x>=0: ω<=read x} as an
optional value: absent (none) exactly when no nonnegative activity qualifies. -/
def optionalRequirement (read : ℝ → ℝ) (ω : ℝ) : Option ℝ :=
  if Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x} then some (scoreRequirement read ω) else none

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_2`. -/
theorem result_03_19_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (read : ℝ → ℝ) (ω a z : ℝ) (ha : 0 ≤ a) (hz : 0 ≤ z) (hc : Continuous read)
    (hm : MonotoneOn read (Ici 0)) :
    ReferenceEquation experiment.data.data.activity.ν a
      (referenceActivity experiment.data.data.activity.ν a z) ∧
    referenceActivity experiment.data.data.activity.ν a z 0 = z ∧
    (optionalRequirement read ω = none ↔ ∀ x, 0 ≤ x → read x < ω) ∧
    (∀ x, 0 ≤ x → (ω ≤ read x ↔ ∃ h, optionalRequirement read ω = some h ∧ h ≤ x)) ∧
    (∀ t : ℝ, 0 ≤ t → (optionalPassageTime experiment.data.data.activity.ν a z
        (optionalRequirement read ω) ≤ (t : WithTop ℝ) ↔
      ∃ s ∈ Icc 0 t, ω ≤ read (referenceActivity experiment.data.data.activity.ν a z s))) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hqual : ∀ x, 0 ≤ x → (ω ≤ read x ↔ ∃ h, optionalRequirement read ω = some h ∧ h ≤ x) := by
    intro x hx
    by_cases hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x}
    · simp only [optionalRequirement, hne, ite_true, Option.some.injEq, exists_eq_left']
      exact (score_threshold hc hm hne).2 x hx
    · simp only [optionalRequirement, hne, ite_false, reduceCtorEq, false_and, exists_false,
        iff_false, not_le]
      exact score_empty hne x hx
  refine ⟨referenceActivity_solves ν a z, referenceActivity_zero ν a z, ?_, hqual, ?_⟩
  · constructor
    · intro hnone x hx
      exact lt_of_not_ge fun hq ↦ by
        obtain ⟨h, hh, -⟩ := (hqual x hx).1 hq
        rw [hnone] at hh
        cases hh
    · intro hall
      have hne : ¬ Set.Nonempty {x | 0 ≤ x ∧ ω ≤ read x} :=
        fun ⟨x, hx, hq⟩ ↦ (not_le_of_gt (hall x hx)) hq
      simp only [optionalRequirement, hne, ite_false]
  · intro t ht
    exact score_optional_passage hν ht read (optionalRequirement read ω)
      (fun s hs ↦ hqual _ (reference_nonnegative hν.le ha hz hs))

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_5`. -/
theorem result_03_19_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (a z : Fin M → ℝ) (read : Fin M → ℝ → ℝ) (ω : ℝ) (req : Fin M → Option ℝ)
    (ha : ∀ j, 0 ≤ a j) (hz : ∀ j, 0 ≤ z j)
    (hreq : ∀ j x, 0 ≤ x → (ω ≤ read j x ↔ ∃ h, req j = some h ∧ h ≤ x))
    (hstart : ∀ j h, req j = some h → z j < h)
    (hnofinite : ∀ j h, req j = some h → a j ≤ h) :
    ∀ t i, ¬ ScoreFirstAt
      (fun j s ↦ read j (referenceActivity experiment.data.data.activity.ν (a j) (z j) s))
      ω t i := by
  intro t i hf
  have hν := experiment.data.data.activity.ν_pos
  obtain ⟨h, hh, hle⟩ := (hreq i _ (reference_nonnegative hν.le (ha i) (hz i) hf.1)).1 hf.2.1
  exact (not_le_of_gt (unreachable_reference hν (hstart i h hh) (hnofinite i h hh) hf.1)) hle

/-- 03.12, 03.19 helper; ORDER O03. The certificate (C8)/(OC4): one minus twice
the sum, over coordinates with nonzero loading norm G d, of
exp(-b²/(2G_d²H)), floored at zero. A zero loading contributes nothing. -/
def excursionCertificate {D : Type*} [Fintype D] (b H : ℝ) (G : D → ℝ) : ℝ :=
  max 0 (1 - 2 * ∑ d ∈ Finset.univ.filter (fun d ↦ G d ≠ 0),
    Real.exp (-(b ^ 2 / (2 * G d ^ 2 * H))))

/-- 03.12, 03.19 helper; ORDER O03. Own conditions: b>0 and H>0 (hb, hH) and
loading norms G. Conclusion: scaling every loading by ε>0 and letting ε→0, the
certificate excursionCertificate b H (εG) tends to one. -/
theorem excursionCertificate_tendsto_one {D : Type*} [Fintype D] {b H : ℝ}
    (hb : 0 < b) (hH : 0 < H) (G : D → ℝ) :
    Tendsto (fun ε ↦ excursionCertificate b H (fun d ↦ ε * G d)) (𝓝[>] 0) (𝓝 1) := by
  have hterm (d : D) (hd : G d ≠ 0) : Tendsto
      (fun ε ↦ Real.exp (-(b ^ 2 / (2 * (ε * G d) ^ 2 * H)))) (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun ε : ℝ ↦ 2 * (ε * G d) ^ 2 * H) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hc : Continuous (fun ε : ℝ ↦ 2 * (ε * G d) ^ 2 * H) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε' : 0 < ε := hε
        have hne : ε * G d ≠ 0 := mul_ne_zero hε'.ne' hd
        have hsq : 0 < (ε * G d) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
        exact mul_pos (mul_pos two_pos hsq) hH
    have hinv := (tendsto_inv_nhdsGT_zero.comp hsq)
    have hdiv : Tendsto (fun ε : ℝ ↦ b ^ 2 / (2 * (ε * G d) ^ 2 * H)) (𝓝[>] 0) atTop := by
      have := hinv.const_mul_atTop (pow_pos hb 2)
      simpa only [Function.comp_def, div_eq_mul_inv] using this
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hsum : Tendsto (fun ε ↦ ∑ d ∈ Finset.univ.filter (fun d ↦ G d ≠ 0),
      Real.exp (-(b ^ 2 / (2 * (ε * G d) ^ 2 * H)))) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.filter (fun d ↦ G d ≠ 0))
      (fun d hd ↦ hterm d (Finset.mem_filter.mp hd).2)
    simpa only [Finset.sum_const_zero] using this
  have hmain : Tendsto (fun ε ↦ max 0 (1 - 2 * ∑ d ∈ Finset.univ.filter (fun d ↦ G d ≠ 0),
      Real.exp (-(b ^ 2 / (2 * (ε * G d) ^ 2 * H))))) (𝓝[>] 0) (𝓝 (max 0 (1 - 2 * 0))) :=
    ((hsum.const_mul 2).const_sub 1).max tendsto_const_nhds |>.congr (fun _ ↦ max_comm _ _)
      |>.trans (by rw [max_comm])
  have hfilter (ε : ℝ) (hε : 0 < ε) : Finset.univ.filter (fun d ↦ ε * G d ≠ 0) =
      Finset.univ.filter (fun d ↦ G d ≠ 0) := by
    ext d
    simp [hε.ne']
  have heq : ∀ᶠ ε in 𝓝[>] 0, excursionCertificate b H (fun d ↦ ε * G d) =
      max 0 (1 - 2 * ∑ d ∈ Finset.univ.filter (fun d ↦ G d ≠ 0),
        Real.exp (-(b ^ 2 / (2 * (ε * G d) ^ 2 * H)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [excursionCertificate, hfilter ε hε]
  simpa using hmain.congr' (heq.mono fun _ h ↦ h.symm)

/-- 03.7 P1 on an admitted experiment, at any horizon H: the run continued from its original
start records a first action by H exactly when some output read qualifies at a time in [0,H]. -/
theorem experiment_hit_iff (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (H : ℝ≥0) (z : Ω) :
    (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search 0).event ≠ none ↔
      ∃ t ∈ Icc 0 (H : ℝ), ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalNoiseData.globalData z).realPath t) i := by
  set S := (experiment.data.toPhysicalNoiseData.globalData z).native H false
  constructor
  · intro hz
    cases he : (S.search 0).event with
    | none => exact False.elim (hz he)
    | some p =>
      have ha := (S.search 0).attained p.1 p.2 he
      rw [S.initial_release] at ha
      exact ⟨p.1, ⟨ha.1, ha.2.1⟩, p.2, ha.2.2⟩
  · rintro ⟨t, ht, i, hi⟩
    obtain ⟨s, j, he, _⟩ := native_qualified_by (S.search 0)
      ⟨by simpa only [S.initial_release] using ht.1, ht.2⟩ i hi
    exact fun hn ↦ by rw [hn] at he; cases he

/-- For any case of noise. At the constant case this theorem is
`result_03_7_clause_3`. -/
theorem result_03_7_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (H : ℝ≥0) :
    (⨆ s ∈ Icc 0 (H : ℝ), experiment.data.μ {z | ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalNoiseData.globalData z).realPath s) i}) ≤
      experiment.data.μ {z |
        (((experiment.data.toPhysicalNoiseData.globalData z).native H false).search 0).event ≠
          none} ∧
    (⨆ s ∈ Ici (0 : ℝ), experiment.data.μ {z | ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalNoiseData.globalData z).realPath s) i}) ≤
      experiment.data.μ {z | (experiment.data.toPhysicalNoiseData.globalData z).hitTime false 0 <
        ⊤} := by
  refine ⟨iSup₂_le fun s hs ↦ measure_mono fun z hz ↦
    (experiment_hit_iff experiment H z).mpr ⟨s, hs, hz⟩, iSup₂_le fun s hs ↦ measure_mono ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hz
  let G := experiment.data.toPhysicalNoiseData.globalData z
  have hs0 : (0 : ℝ) ≤ s := hs
  have hsH : s ∈ Icc ((G.native s.toNNReal false).release 0) (s.toNNReal : ℝ) := by
    rw [(G.native s.toNNReal false).initial_release]
    exact ⟨hs0, (Real.coe_toNNReal s hs0).ge⟩
  obtain ⟨t, j, he, -⟩ := native_qualified_by ((G.native s.toNNReal false).search 0) hsH i hi
  have hne : G.finiteEvent s.toNNReal false 0 ≠ none := by
    rw [← physicalGlobal_native_event, he]
    exact Option.some_ne_none _
  have hle := (physicalGlobal_hitTime_le G s.toNNReal false 0).mpr hne
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_14`. -/
theorem result_03_19_clause_14_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    {H K : ℝ≥0} (hHK : H ≤ K) {p : ℝ × Fin N}
    (hfirst : (experiment.data.toPhysicalNoiseData.globalData z).finiteEvent H false 0 =
      some p) :
    (experiment.data.toPhysicalNoiseData.globalData z).finiteEvent K false 0 = some p ∧
      (experiment.data.toPhysicalNoiseData.globalData z).event false 0 = some p := by
  set G := experiment.data.toPhysicalNoiseData.globalData z
  have hev : G.event false 0 = some p ∧ p.1 ≤ H := by
    rw [physicalGlobal_event_eq] at hfirst
    cases he : G.event false 0 with
    | none => rw [he] at hfirst; cases hfirst
    | some q =>
      rw [he] at hfirst
      simp only [censorNativeEvent] at hfirst
      split_ifs at hfirst with hq
      · cases hfirst; exact ⟨rfl, hq⟩
  refine ⟨?_, hev.1⟩
  have hpK : p.1 ≤ (K : ℝ) := hev.2.trans (by exact_mod_cast hHK)
  rw [physicalGlobal_event_eq, hev.1]
  simp [censorNativeEvent, hpK]

/-- 03.19 helper; ORDER O03. The held activity from start s under a
time-varying target path a at rate ν: e^{-νt}s+ν∫_0^t e^{-ν(t-u)}a(u)du. -/
def heldPath (ν s : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * t) * s + ν * ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * a u

/-- 03.19 (OC1)–(OC3): first qualification with requirements in [0,∞], an infinite requirement
(an empty qualifying set) never qualifying; at the first time, the least label in the fixed
order among those qualifying. -/
def FirstAtTop {M : ℕ} (x : Fin M → ℝ → ℝ) (need : Fin M → WithTop ℝ) (t : ℝ) (i : Fin M) :
    Prop :=
  0 ≤ t ∧ need i ≤ (x i t : WithTop ℝ) ∧
  (∀ s, 0 ≤ s → s < t → ∀ j, (x j s : WithTop ℝ) < need j) ∧
  (∀ j, need j ≤ (x j t : WithTop ℝ) → i ≤ j)

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_13`. -/
theorem result_03_19_clause_13_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (z : Fin M → ℝ) (a : Fin M → ℝ → ℝ) (h : Fin M → WithTop ℝ) (U : Fin M → ℝ) (Hb : Fin M)
    (hint : ∀ j t, IntervalIntegrable (a j) volume 0 t)
    (hstart : ∀ j, z j ≤ z Hb) (htarget : ∀ j u, 0 ≤ u → a j u ≤ a Hb u)
    (hneed : ∀ j, h Hb ≤ h j) (hU : ∀ j, U j ≤ U Hb) :
    (∀ j t, 0 ≤ t → h j ≤ (heldPath experiment.data.data.activity.ν (z j) (a j) t : WithTop ℝ) →
      h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t : WithTop ℝ)) ∧
    (∀ t i, FirstAtTop (fun j ↦ heldPath experiment.data.data.activity.ν (z j) (a j)) h t i →
      h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t : WithTop ℝ) ∧ i ≤ Hb) ∧
    ((∀ j, U j < U Hb → j < Hb → ∀ t, 0 ≤ t →
        h j ≤ (heldPath experiment.data.data.activity.ν (z j) (a j) t : WithTop ℝ) →
        ∃ t', 0 ≤ t' ∧ t' < t ∧
          h Hb ≤ (heldPath experiment.data.data.activity.ν (z Hb) (a Hb) t' : WithTop ℝ)) →
      ∀ t i, FirstAtTop (fun j ↦ heldPath experiment.data.data.activity.ν (z j) (a j)) h t i →
        U i = U Hb) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hdom (j : Fin M) (t : ℝ) (ht : 0 ≤ t) :
      heldPath ν (z j) (a j) t ≤ heldPath ν (z Hb) (a Hb) t := by
    unfold heldPath
    have hmono : (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * a j u) ≤
        ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * a Hb u := by
      apply intervalIntegral.integral_mono_on ht
      · exact ((hint j t).continuousOn_mul (by fun_prop))
      · exact ((hint Hb t).continuousOn_mul (by fun_prop))
      · intro u hu
        exact mul_le_mul_of_nonneg_left (htarget j u hu.1) (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left (hstart j) (Real.exp_pos (-ν * t)).le
    nlinarith
  have hq (j : Fin M) (t : ℝ) (ht : 0 ≤ t)
      (hj : h j ≤ (heldPath ν (z j) (a j) t : WithTop ℝ)) :
      h Hb ≤ (heldPath ν (z Hb) (a Hb) t : WithTop ℝ) :=
    (hneed j).trans (hj.trans (WithTop.coe_le_coe.mpr (hdom j t ht)))
  have hsecond : ∀ t i, FirstAtTop (fun j ↦ heldPath ν (z j) (a j)) h t i →
      h Hb ≤ (heldPath ν (z Hb) (a Hb) t : WithTop ℝ) ∧ i ≤ Hb := by
    intro t i hf
    have hH := hq i t hf.1 hf.2.1
    exact ⟨hH, hf.2.2.2 Hb hH⟩
  refine ⟨hq, hsecond, fun hprov t i hf ↦ ?_⟩
  obtain ⟨hH, hiH⟩ := hsecond t i hf
  by_contra hne
  have hlt : U i < U Hb := lt_of_le_of_ne (hU i) hne
  have hiH' : i < Hb := lt_of_le_of_ne hiH (fun h' ↦ hne (by rw [h']))
  obtain ⟨t', ht'0, ht't, hH'⟩ := hprov i hlt hiH' t hf.1 hf.2.1
  exact absurd hH' (not_le.mpr (hf.2.2.1 t' ht'0 ht't Hb))

/-- 03.19 (OC2): a held path toward a constant target from a start stays at most the larger of
the two. -/
theorem referenceActivity_le_max_start {ν c x t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    referenceActivity ν c x t ≤ max x c := by
  unfold referenceActivity
  have he0 := Real.exp_pos (-ν * t)
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total x c with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_6`. -/
theorem result_03_19_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (U a : Fin M → ℝ) (h : Fin M → WithTop ℝ) (s : ℝ) (Hb : Fin M) (hH : ℝ)
    (hHb : h Hb = hH) (hs : ∀ j, (s : WithTop ℝ) < h j)
    (hU : ∀ j, U j ≤ U Hb) (hreach : hH < a Hb)
    (htarget : ∀ j, a j ≤ a Hb) (hneed : ∀ j, h Hb ≤ h j)
    (htie : ∀ j (r : ℝ), h j = r → r < a j → climbFraction (a j) s r = climbFraction (a Hb) s hH →
      Hb ≤ j ∨ U j = U Hb) :
    (∃ i t, FirstAtTop (fun j ↦ referenceActivity experiment.data.data.activity.ν (a j) s) h t i ∧
      ∀ j, U j ≤ U i) ∧
    (normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 0 = 2/5 ∧
      normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 1 = 3/10 ∧
      2 * (1/10 : ℝ) + 2/5 + 3/10 < 1 ∧
      FirstAt (fun j : Fin 2 ↦ referenceActivity 1
          (normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) j.castSucc) (1/20))
        (fun j : Fin 2 ↦ 3/10 - ![1/5, 1/10] j) (Real.log (7/6)) 0 ∧
      referenceActivity 1 (3/10) (1/20) (Real.log (5/2)) = 3/10 - 1/10 ∧
      Real.log (7/6) < Real.log (5/2)) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  -- a finite requirement for every option, beyond reach where the requirement is infinite
  set h' : Fin M → ℝ := fun j ↦ if hj : h j = ⊤ then max (max s (a j)) hH + 1 else (h j).untop hj
    with hh'
  have hfin (j : Fin M) (hj : h j ≠ ⊤) : h j = ((h' j : ℝ) : WithTop ℝ) := by
    simp only [hh', hj, dite_false, WithTop.coe_untop]
  have htop (j : Fin M) (hj : h j = ⊤) : h' j = max (max s (a j)) hH + 1 := by
    simp only [hh', hj, dite_true]
  have hpath (j : Fin M) (t : ℝ) (ht : 0 ≤ t) : referenceActivity ν (a j) s t ≤ max s (a j) :=
    referenceActivity_le_max_start hν.le ht
  have hle_iff (j : Fin M) (t : ℝ) (ht : 0 ≤ t) :
      h j ≤ (referenceActivity ν (a j) s t : WithTop ℝ) ↔ h' j ≤ referenceActivity ν (a j) s t := by
    by_cases hj : h j = ⊤
    · rw [hj, htop j hj]
      simp only [top_le_iff, WithTop.coe_ne_top, false_iff, not_le]
      linarith [hpath j t ht, le_max_left (max s (a j)) hH]
    · rw [hfin j hj, WithTop.coe_le_coe]
  have hlt_iff (j : Fin M) (t : ℝ) (ht : 0 ≤ t) :
      (referenceActivity ν (a j) s t : WithTop ℝ) < h j ↔ referenceActivity ν (a j) s t < h' j := by
    rw [← not_le, hle_iff j t ht, not_le]
  have hfirst (t : ℝ) (i : Fin M) :
      FirstAtTop (fun j ↦ referenceActivity ν (a j) s) h t i ↔
        FirstAt (fun j ↦ referenceActivity ν (a j) s) h' t i := by
    constructor
    · rintro ⟨ht, hi, hb, hp⟩
      exact ⟨ht, (hle_iff i t ht).mp hi, fun u hu hut j ↦ (hlt_iff j u hu).mp (hb u hu hut j),
        fun j hj ↦ hp j ((hle_iff j t ht).mpr hj)⟩
    · rintro ⟨ht, hi, hb, hp⟩
      exact ⟨ht, (hle_iff i t ht).mpr hi, fun u hu hut j ↦ (hlt_iff j u hu).mpr (hb u hu hut j),
        fun j hj ↦ hp j ((hle_iff j t ht).mp hj)⟩
  have hHb' : h' Hb = hH := by
    have := hfin Hb (by rw [hHb]; exact WithTop.coe_ne_top)
    rw [hHb] at this
    exact (WithTop.coe_inj.mp this).symm
  have hs' (j : Fin M) : s < h' j := by
    by_cases hj : h j = ⊤
    · rw [htop j hj]; linarith [le_max_left s (a j), le_max_left (max s (a j)) hH]
    · have := hs j; rw [hfin j hj] at this; exact WithTop.coe_lt_coe.mp this
  have hneed' (j : Fin M) : h' Hb ≤ h' j := by
    rw [hHb']
    by_cases hj : h j = ⊤
    · rw [htop j hj]; linarith [le_max_right (max s (a j)) hH]
    · have := hneed j; rw [hHb, hfin j hj] at this; exact WithTop.coe_le_coe.mp this
  have hunreach (j : Fin M) (hj : h' j < a j) : h j ≠ ⊤ := by
    intro htj
    rw [htop j htj] at hj
    linarith [le_max_right s (a j), le_max_left (max s (a j)) hH]
  refine ⟨?_, ?_⟩
  · let S := Finset.univ.filter (fun j ↦ h' j < a j ∧
      climbFraction (a j) s (h' j) = climbFraction (a Hb) s (h' Hb))
    have hHS : Hb ∈ S := by simp [S, hHb', hreach]
    let w := S.min' ⟨Hb, hHS⟩
    have hwS : w ∈ S := S.min'_mem _
    have hw := (Finset.mem_filter.mp hwS).2
    have hmin : ∀ j, h' j < a j →
        climbFraction (a Hb) s (h' Hb) ≤ climbFraction (a j) s (h' j) :=
      fun j hj ↦ ordered_fraction (hs' Hb) (hneed' j) hj (htarget j)
    have hwin : ReachableWinner a (fun _ ↦ s) h' w := by
      refine ⟨hw.1, fun j hj ↦ hw.2 ▸ hmin j hj, fun j hj he ↦ ?_⟩
      exact S.min'_le j (by simp [S, hj, he.symm.trans hw.2])
    obtain ⟨t, hf⟩ := (firstAt_exists_iff_reachableWinner a (fun _ ↦ s) h' hν hs' w).2 hwin
    refine ⟨w, t, (hfirst t w).mpr hf, fun j ↦ ?_⟩
    have hwfin := hunreach w hw.1
    rcases htie w (h' w) (hfin w hwfin) hw.1 (hHb' ▸ hw.2) with hle | heq
    · have hwH : w = Hb := le_antisymm (S.min'_le Hb hHS) hle
      rw [hwH]; exact hU j
    · rw [heq]; exact hU j
  · -- (OC9)'s completion: one complete pool of the transformed inputs (5,4,0), σ=1, g=1/10
    have hTH : normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 0 = 2/5 := by
      simp only [normalizedTarget, pool, Fin.sum_univ_three]; norm_num
    have hTL : normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) 1 = 3/10 := by
      simp only [normalizedTarget, pool, Fin.sum_univ_three]; norm_num
    have htargets : (fun j : Fin 2 ↦ referenceActivity 1
        (normalizedTarget 1 (1/10) (![5, 4, 0] : Fin 3 → ℝ) j.castSucc) (1/20)) =
        fun j ↦ referenceActivity 1 ((![2/5, 3/10] : Fin 2 → ℝ) j) ((fun _ ↦ (1/20 : ℝ)) j) := by
      funext j; fin_cases j
      · exact congrArg (fun c ↦ referenceActivity 1 c (1/20)) hTH
      · exact congrArg (fun c ↦ referenceActivity 1 c (1/20)) hTL
    have hneeds : (fun j : Fin 2 ↦ (3/10 : ℝ) - ![1/5, 1/10] j) = ![1/10, 1/5] := by
      funext j; fin_cases j <;> norm_num
    have h1 : (0 : ℝ) < 1 := one_pos
    have hlog : Real.log (7/6) < Real.log (5/2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    refine ⟨hTH, hTL, by norm_num, ?_, ?_, hlog⟩
    · rw [htargets, hneeds]
      obtain ⟨t, hf⟩ := (firstAt_exists_iff_reachableWinner ![2/5, 3/10] (fun _ ↦ 1/20)
        ![1/10, 1/5] h1 (fun j ↦ by fin_cases j <;> norm_num) 0).2
          ⟨by norm_num, fun j _ ↦ by fin_cases j <;> norm_num [climbFraction],
            fun j _ _ ↦ Fin.zero_le j⟩
      have ht := (firstAt_reference_time h1 ![2/5, 3/10] (fun _ ↦ 1/20) ![1/10, 1/5] hf
        (by norm_num)).2
      have hval : passageTime 1 ((![2/5, 3/10] : Fin 2 → ℝ) 0) (1/20)
          ((![1/10, 1/5] : Fin 2 → ℝ) 0) = Real.log (7/6) := by
        simp only [passageTime]; norm_num
      rw [ht, hval] at hf
      exact hf
    · have hp := referenceActivity_at_passage h1 (show (1/20 : ℝ) < 1/5 by norm_num)
        (show (1/5 : ℝ) < 3/10 by norm_num)
      have hval : passageTime 1 (3/10) (1/20) (1/5) = Real.log (5/2) := by
        simp only [passageTime]; norm_num
      rw [hval] at hp
      rw [hp]; norm_num

/-- 03.7 helper; ORDER O03. Own conditions: a target path integrable on [0,t1]
and [t1,t2] (h1, h2). Conclusion: the held path restarts at t1:
x̄(t2)=e^{-ν(t2-t1)}x̄(t1)+ν∫_{t1}^{t2}e^{-ν(t2-u)}a(u)du. -/
theorem heldPath_restart {ν s : ℝ} {a : ℝ → ℝ} {t1 t2 : ℝ}
    (h1 : IntervalIntegrable a volume 0 t1) (h2 : IntervalIntegrable a volume t1 t2) :
    heldPath ν s a t2 = Real.exp (-ν * (t2 - t1)) * heldPath ν s a t1 +
      ν * ∫ u in t1..t2, Real.exp (-ν * (t2 - u)) * a u := by
  unfold heldPath
  have hi1 : IntervalIntegrable (fun u ↦ Real.exp (-ν * (t2 - u)) * a u) volume 0 t1 :=
    h1.continuousOn_mul (by fun_prop)
  have hi2 : IntervalIntegrable (fun u ↦ Real.exp (-ν * (t2 - u)) * a u) volume t1 t2 :=
    h2.continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hfac : (∫ u in (0 : ℝ)..t1, Real.exp (-ν * (t2 - u)) * a u) =
      Real.exp (-ν * (t2 - t1)) * ∫ u in (0 : ℝ)..t1, Real.exp (-ν * (t1 - u)) * a u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hexp : Real.exp (-ν * t2) = Real.exp (-ν * (t2 - t1)) * Real.exp (-ν * t1) := by
    rw [← Real.exp_add]; ring_nf
  rw [hfac, hexp]
  ring

/-- 03.7 helper; ORDER O03. Own conditions: rate ν>0 (hν), times 0<=t1<=t2
(h0, h12) and a target nondecreasing on [0,∞) (ha). Conclusion: the restart
integral ν∫_{t1}^{t2}e^{-ν(t2-u)}a(u)du lies between a(t1) and a(t2) times the
closed fraction 1-e^{-ν(t2-t1)}. -/
theorem heldPath_increment_bounds {ν : ℝ} (hν : 0 < ν) {a : ℝ → ℝ} {t1 t2 : ℝ}
    (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (ha : MonotoneOn a (Ici 0)) :
    a t1 * (1 - Real.exp (-ν * (t2 - t1))) ≤
      ν * ∫ u in t1..t2, Real.exp (-ν * (t2 - u)) * a u ∧
    ν * ∫ u in t1..t2, Real.exp (-ν * (t2 - u)) * a u ≤
      a t2 * (1 - Real.exp (-ν * (t2 - t1))) := by
  have hmon : MonotoneOn a (uIcc t1 t2) := ha.mono (by
    intro u hu; rw [uIcc_of_le h12] at hu; exact le_trans h0 hu.1)
  have hint : IntervalIntegrable (fun u ↦ Real.exp (-ν * (t2 - u)) * a u) volume t1 t2 :=
    hmon.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hcint : ∀ c : ℝ, IntervalIntegrable (fun u ↦ Real.exp (-ν * (t2 - u)) * c) volume t1 t2 :=
    fun c ↦ (by fun_prop : Continuous (fun u ↦ Real.exp (-ν * (t2 - u)) * c)).intervalIntegrable _ _
  have hE := exp_decay_integral ν t1 t2
  have hconst (c : ℝ) : ν * ∫ u in t1..t2, Real.exp (-ν * (t2 - u)) * c =
      c * (1 - Real.exp (-ν * (t2 - t1))) := by
    rw [intervalIntegral.integral_mul_const, ← hE]; ring
  constructor
  · rw [← hconst]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on h12 (hcint _) hint
    intro u hu
    exact mul_le_mul_of_nonneg_left (ha (by simpa using h0) (by simpa using le_trans h0 hu.1)
      hu.1) (Real.exp_pos _).le
  · rw [← hconst]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on h12 hint (hcint _)
    intro u hu
    exact mul_le_mul_of_nonneg_left (ha (by simpa using le_trans h0 hu.1)
      (by simpa using le_trans h0 h12) hu.2) (Real.exp_pos _).le

/-- For any case of noise. At the constant case this theorem is
`result_03_7_clause_10`. -/
theorem result_03_7_clause_10_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (x0 B : ℝ) (a : ℝ → ℝ) (hx0 : 0 ≤ x0) (hstart : x0 ≤ a 0) (ha : MonotoneOn a (Ici 0))
    (hB : ∀ u, 0 ≤ u → a u ≤ B) :
    MonotoneOn (heldPath experiment.data.data.activity.ν x0 a) (Ici 0) ∧
    (∀ t, 0 ≤ t → heldPath experiment.data.data.activity.ν x0 a t ≤ a t) ∧
    (∃ L, Tendsto (heldPath experiment.data.data.activity.ν x0 a) atTop (𝓝 L) ∧
      ∀ t, 0 ≤ t → heldPath experiment.data.data.activity.ν x0 a t ≤ L) ∧
    (∀ (read : ℝ → ℝ) (ω L : ℝ), MonotoneOn read (Ici 0) →
      Tendsto (heldPath experiment.data.data.activity.ν x0 a) atTop (𝓝 L) → read L < ω →
      ∀ t, 0 ≤ t → read (heldPath experiment.data.data.activity.ν x0 a t) < ω) ∧
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2, 2] j) 0) ![1, 3/2] t 0) ∧
      ∃ t1, 0 ≤ t1 ∧ (3/2 : ℝ) ≤ referenceActivity experiment.data.data.activity.ν 2 0 t1) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hint (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) : IntervalIntegrable a volume t1 t2 :=
    (ha.mono (by intro u hu; rw [uIcc_of_le h12] at hu; exact le_trans h1 hu.1)).intervalIntegrable
  have hrestart (t1 t2 : ℝ) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) := heldPath_restart (ν := ν) (s := x0)
    (hint 0 t1 le_rfl h1) (hint t1 t2 h1 h12)
  have hx00 : heldPath ν x0 a 0 = x0 := by simp [heldPath]
  have hfrac (t1 t2 : ℝ) (h12 : t1 ≤ t2) : 0 ≤ 1 - Real.exp (-ν * (t2 - t1)) ∧
      Real.exp (-ν * (t2 - t1)) ≤ 1 := by
    have : Real.exp (-ν * (t2 - t1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ⟨by linarith, this⟩
  have hbelow : ∀ t, 0 ≤ t → heldPath ν x0 a t ≤ a t := by
    intro t ht
    have hr := hrestart 0 t le_rfl ht
    have hb := (heldPath_increment_bounds hν le_rfl ht ha).2
    have hat : a 0 ≤ a t := ha (by simp) (by simpa using ht) ht
    rw [hx00, sub_zero] at hr
    rw [hr]
    have := hfrac 0 t ht
    simp only [sub_zero] at this hb
    nlinarith [Real.exp_pos (-ν * t)]
  have hmono : MonotoneOn (heldPath ν x0 a) (Ici 0) := by
    intro t1 h1 t2 _ h12
    have h1' : (0 : ℝ) ≤ t1 := h1
    have hr := hrestart t1 t2 h1' h12
    have hb := (heldPath_increment_bounds hν h1' h12 ha).1
    have hx1 := hbelow t1 h1'
    have := hfrac t1 t2 h12
    rw [hr]
    nlinarith [Real.exp_pos (-ν * (t2 - t1))]
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ heldPath ν x0 a t := fun t ht ↦ hx00 ▸ hx0 |>.trans
    (hx00 ▸ hmono (le_refl (0 : ℝ)) ht ht)
  let x' := fun t ↦ heldPath ν x0 a (max t 0)
  have hmono' : Monotone x' := fun t1 t2 h12 ↦
    hmono (le_max_right t1 0) (le_max_right t2 0) (max_le_max h12 le_rfl)
  have hbdd : BddAbove (Set.range x') :=
    ⟨B, by rintro _ ⟨t, rfl⟩; exact (hbelow _ (le_max_right t 0)).trans (hB _ (le_max_right t 0))⟩
  have heq : x' =ᶠ[atTop] heldPath ν x0 a := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [x', max_eq_left ht]
  have hlim' := tendsto_atTop_ciSup hmono' hbdd
  have hle (L : ℝ) (hL : Tendsto (heldPath ν x0 a) atTop (𝓝 L)) (t : ℝ) (ht : 0 ≤ t) :
      heldPath ν x0 a t ≤ L := by
    have := hmono'.ge_of_tendsto (hL.congr' heq.symm) t
    simpa [x', max_eq_left ht] using this
  refine ⟨hmono, hbelow, ⟨_, hlim'.congr' heq, hle _ (hlim'.congr' heq)⟩, ?_, ?_⟩
  · intro read ω L hr hL hω t ht
    have hL0 : 0 ≤ L := (hnonneg t ht).trans (hle L hL t ht)
    exact lt_of_le_of_lt (hr (hnonneg t ht) hL0 (hle L hL t ht)) hω
  · refine ⟨?_, passageTime ν 2 0 (3/2), (passageTime_pos hν (by norm_num) (by norm_num)).le,
      (referenceActivity_at_passage hν (by norm_num) (by norm_num)).ge⟩
    apply (firstAt_exists_iff_reachableWinner ![2, 2] (fun _ ↦ 0) ![1, 3/2] hν
      (fun j ↦ by fin_cases j <;> norm_num) 0).2
    refine ⟨by norm_num, fun j _ ↦ ?_, fun j _ he ↦ ?_⟩
    · fin_cases j <;> norm_num [climbFraction]
    · fin_cases j
      · exact le_rfl
      · norm_num [climbFraction] at he

/-- For any case of noise. At the constant case this theorem is
`result_03_10_clause_1`. -/
theorem result_03_10_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) (c : Bool) (i : Fin N)
    (hi : nativeContentProcess experiment.data.toPhysicalNoiseData c t z = some i) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let R := G.native t c
    ∃ k, (R.search k).event = some ((t : ℝ), i) ∧ R.release k ≤ t ∧
      (∀ s, R.release k ≤ s → s < t → ∀ j, G.reads.guards c (G.realPath s) j < 0) ∧
      0 ≤ G.reads.guards c (G.realPath t) i ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j ≤ G.reads.scores c (G.realPath t) i) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j = G.reads.scores c (G.realPath t) i → i ≤ j) ∧
      R.release (k + 1) = t + experiment.data.toPhysicalNoiseData.pause c := by
  obtain ⟨k, he, hr, hq, hb, hm, hp, hn⟩ :=
    nativeContentProcess_selection experiment.data.toPhysicalNoiseData c t z i hi
  exact ⟨k, he, hr, hb, hq, hm, hp, hn⟩

/-- For any case of noise. At the constant case this theorem is
`result_03_1_clause_6`. -/
theorem result_03_1_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) :
    let S := experiment.data.toPhysicalNoiseData
    let G := S.globalData z
    let P := G.realPath t
    let Y := fun j ↦ S.reads.attention (physicalReadState j P)
    let O := fun j ↦ S.reads.output (physicalReadState j P)
    ((G.native t true).release 0 = 0 ∧ (G.native t false).release 0 = 0) ∧
    (∀ i, constructedFocus S t z = some i →
      (S.reads.awarenessBar ≤ mindActivity P.val i ∧ S.reads.attentionBar ≤ Y i ∧
        (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j ≤ Y i) ∧
        (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j = Y i → i ≤ j)) ∧
      ∃ k, ((G.native t true).search k).event = some ((t : ℝ), i) ∧
        (G.native t true).release k ≤ t ∧ (G.native t true).release (k + 1) = t + S.pause true) ∧
    (∀ i, constructedAction S t z = some i →
      (S.reads.outputs i = true ∧ S.reads.actionBar ≤ O i ∧
        (∀ j, S.reads.outputs j = true → O j ≤ O i) ∧
        (∀ j, S.reads.outputs j = true → O j = O i → i ≤ j)) ∧
      ∃ k, ((G.native t false).search k).event = some ((t : ℝ), i) ∧
        (G.native t false).release k ≤ t ∧
          (G.native t false).release (k + 1) = t + S.pause false) := by
  intro S G P Y O
  refine ⟨⟨(G.native t true).initial_release, (G.native t false).initial_release⟩,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨k, he, hr, -, -, -, -, hn⟩ := nativeContentProcess_selection S true t z i hi
    exact ⟨constructed_focus_IV S t z i hi, k, he, hr, hn⟩
  · obtain ⟨k, he, hr, -, -, -, -, hn⟩ := nativeContentProcess_selection S false t z i hi
    exact ⟨constructed_action_V S t z i hi, k, he, hr, hn⟩

/-- 03.19 helper; ORDER O03. The optimizer's full value (OC1) of content i on
the actual run: the sum over every value horizon τ and element b of
w_{bτ}v_{ib}(τ). -/
def LiveData.fullUtility (C : LiveData Ω N n T Λ J 𝒩) (w : Fin n → T → ℝ)
    (i : Fin N) (z : Ω) (t : ℝ) : ℝ :=
  ∑ τ, C.utility (fun b ↦ w b τ) τ i z t

/-- 03.19 helper; ORDER O03. The same full value on the verified reference. -/
def LiveData.referenceFullUtility (C : LiveData Ω N n T Λ J 𝒩) (w : Fin n → T → ℝ)
    (i : Fin N) (t : ℝ) : ℝ :=
  ∑ τ, C.referenceUtility (fun b ↦ w b τ) τ i t

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_10`. -/
theorem result_03_19_clause_10_general (C : NoiseFrozen Ω N n T Λ J 𝒩) (winner : Fin N)
    (w : Fin n → T → ℝ) {μ : ℝ} (hout : C.run.data.reads.outputs winner = true)
    (herr : C.run.error < μ)
    (OC13winner : C.run.data.reads.actionBar + μ ≤ C.run.score winner C.run.horizon)
    (OC13rivals : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ), C.run.score j t ≤ C.run.data.reads.actionBar - μ)
    (OC14 : ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
      ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
      2 * (∑ τ, ∑ b, |w b τ|) * C.run.control.error <
        C.run.referenceFullUtility w winner t - C.run.referenceFullUtility w j t) :
    1 - C.run.control.failure ≤ C.run.data.μ.real {z | z ∈ C.run.act 0 winner 0 C.run.horizon ∧
      ∀ j, j ≠ winner → C.run.data.reads.outputs j = true →
        ∀ t ∈ Icc 0 (C.run.horizon : ℝ),
        C.run.fullUtility w j z t < C.run.fullUtility w winner z t} := by
  have hw := (live_03_19 C.run winner hout herr OC13winner OC13rivals).1
  have herrfull (i : Fin N) {z : Ω} (hz : z ∈ C.run.good) {t : ℝ}
      (ht : t ∈ Icc 0 (C.run.horizon : ℝ)) :
      |C.run.fullUtility w i z t - C.run.referenceFullUtility w i t| ≤
        (∑ τ, ∑ b, |w b τ|) * C.run.control.error := by
    unfold LiveData.fullUtility LiveData.referenceFullUtility
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun τ _ ↦ live_utility_error C.run (fun b ↦ w b τ) τ i hz ht)
  refine (live_good_spec C.run).2.1.trans (measureReal_mono ?_)
  intro z hz
  refine ⟨hw hz, fun j hj hjout t ht ↦ ?_⟩
  have hi := abs_le.mp (herrfull winner hz ht)
  have ho := abs_le.mp (herrfull j hz ht)
  have hg := OC14 j hj hjout t ht
  nlinarith [hi.1, ho.2]

/-- 03.7 helper. The actual state distribution at time t of an admitted experiment, for any
case of noise, as a probability measure on physical states. -/
def NoiseExperiment.actualStateLaw (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (t : ℝ) :
    ProbabilityMeasure (PhysicalState N n T Λ) :=
  ⟨experiment.data.μ.map (fun z ↦ (experiment.data.toPhysicalNoiseData.globalData z).realPath t),
    inferInstance⟩

/-- 03.7 helper. The actual state distribution at time t of an admitted constant-noise
experiment, as a probability measure on physical states. -/
def actualStateLaw (experiment : AdmittedExperiment Ω N n T Λ J) (t : ℝ) :
    ProbabilityMeasure (PhysicalState N n T Λ) :=
  experiment.toNoise.actualStateLaw t

/-- For any case of noise. At the constant case this theorem is
`result_03_7_clause_6`. -/
theorem result_03_7_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (π : ProbabilityMeasure (PhysicalState N n T Λ))
    (hconv : Tendsto experiment.actualStateLaw atTop (𝓝 π)) :
    (π : Measure (PhysicalState N n T Λ)) {s | ∃ i, 0 < experiment.data.reads.guards false s i} ≤
      experiment.data.μ {z | (experiment.data.toPhysicalNoiseData.globalData z).hitTime false 0 <
        ⊤} := by
  set U := {s : PhysicalState N n T Λ | ∃ i, 0 < experiment.data.reads.guards false s i} with hU
  have hopen : IsOpen U := by
    have : U = ⋃ i, (fun s ↦ experiment.data.reads.guards false s i) ⁻¹' Ioi 0 := by
      ext s; simp [hU]
    rw [this]
    exact isOpen_iUnion fun i ↦ isOpen_Ioi.preimage
      ((continuous_apply i).comp (experiment.data.reads.guards false).continuous)
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hopen
  have hbound : ∀ t, 0 ≤ t → ((experiment.actualStateLaw t : ProbabilityMeasure _) : Measure _) U ≤
      experiment.data.μ {z | (experiment.data.toPhysicalNoiseData.globalData z).hitTime false 0 <
        ⊤} := by
    intro t ht
    have hmeas := frozen_actual_measurable experiment.data.toPhysicalNoiseData t
    change (experiment.data.μ.map _) U ≤ _
    rw [Measure.map_apply hmeas hopen.measurableSet]
    have h3 := (result_03_7_clause_3_general experiment 0).2
    refine le_trans (measure_mono ?_) ((le_iSup₂ (f := fun s (_ : s ∈ Ici (0:ℝ)) ↦
      experiment.data.μ {z | ∃ i, 0 ≤ experiment.data.reads.guards false
        ((experiment.data.toPhysicalNoiseData.globalData z).realPath s) i}) t ht).trans h3)
    rintro z ⟨i, hi⟩
    exact ⟨i, hi.le⟩
  refine hport.trans ?_
  apply liminf_le_of_frequently_le'
  exact (eventually_ge_atTop 0).mono (fun t ht ↦ hbound t ht) |>.frequently

/-- For any case of noise. At the constant case this theorem is
`result_03_18_clause_4`. -/
theorem result_03_18_clause_4_general (CL CH : NoiseFrozen Ω N n T Λ J 𝒩) (kL kH : ℕ) (A B : Fin N)
    (lowGroup : LiveConfidenceGroup CL.run kL B) (highGroup : LiveConfidenceGroup CH.run kH A)
    (lowIntegrable : Integrable lowGroup.time lowGroup.law)
    (highL2 : MemLp highGroup.time 2 highGroup.law) {M : ℝ} (hM : 0 ≤ M)
    (secondMoment : (∫ z, highGroup.time z ^ 2 ∂highGroup.law) ≤ M ^ 2)
    (sourceGap : 0 < lowGroup.lower - highGroup.upper)
    (tailMargin : M * Real.sqrt (lowGroup.failure + highGroup.failure) <
      (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper)) :
    (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper) -
        M * Real.sqrt (lowGroup.failure + highGroup.failure) ≤
      (∫ z, lowGroup.time z ∂lowGroup.law) - (∫ z, highGroup.time z ∂highGroup.law) ∧
    0 < (1 - (lowGroup.failure + highGroup.failure)) * (lowGroup.lower - highGroup.upper) -
        M * Real.sqrt (lowGroup.failure + highGroup.failure) := by
  let μ := lowGroup.law.prod highGroup.law
  have hgl := (live_good_spec CL.run).1
  have hgh := (live_good_spec CH.run).1
  have hl := live_confidence_group CL.run kL B lowGroup
  have hh := live_confidence_group CH.run kH A highGroup
  have hbad : μ.real (CL.run.good ×ˢ CH.run.good)ᶜ ≤ lowGroup.failure + highGroup.failure := by
    have hp := probReal_add_probReal_compl (μ := μ) (hgl.prod hgh)
    have hpl := probReal_add_probReal_compl (μ := lowGroup.law) hgl
    have hph := probReal_add_probReal_compl (μ := highGroup.law) hgh
    change (lowGroup.law.prod highGroup.law).real _ + _ = 1 at hp
    rw [measureReal_prod_prod] at hp
    have hn : 0 ≤ lowGroup.law.real CL.run.goodᶜ * highGroup.law.real CH.run.goodᶜ :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    have el : lowGroup.law.real CL.run.good = 1 - lowGroup.law.real CL.run.goodᶜ := by linarith
    have eh : highGroup.law.real CH.run.good = 1 - highGroup.law.real CH.run.goodᶜ := by linarith
    rw [el, eh] at hp
    nlinarith [hl.1, hh.1]
  have hli : Integrable (fun z : Ω × Ω ↦ lowGroup.time z.1) μ :=
    lowIntegrable.comp_fst highGroup.law
  have hhi : MemLp (fun z : Ω × Ω ↦ highGroup.time z.2) 2 μ :=
    highL2.comp_measurePreserving measurePreserving_snd
  have hhis : Integrable (fun z : Ω × Ω ↦ highGroup.time z.2) μ := hhi.integrable (by norm_num)
  have hs : (∫ z : Ω × Ω, (highGroup.time z.2) ^ 2 ∂μ) ≤ M ^ 2 := by
    rw [integral_prod _ hhi.integrable_sq]
    simpa using secondMoment
  have hgap := live_mean_gap μ (CL.run.good ×ˢ CH.run.good) (hgl.prod hgh)
    (fun z : Ω × Ω ↦ lowGroup.time z.1) (fun z : Ω × Ω ↦ highGroup.time z.2)
    (fun z ↦ sub_nonneg.mpr (lowGroup.promptBeforeFinalAct z.1))
    (fun z ↦ sub_nonneg.mpr (highGroup.promptBeforeFinalAct z.2)) hli hhi sourceGap.le hM hs hbad
    (fun z hz ↦ by
      have hlo := (hl.2 z.1 hz.1).1.1
      have hhu := (hh.2 z.2 hz.2).1.2
      linarith)
  rw [integral_prod _ hli, integral_prod _ hhis] at hgap
  simp only [integral_const, probReal_univ, one_smul] at hgap
  exact ⟨hgap, by linarith⟩

/-- 03.14 helper; ORDER O03. The (D2) envelope F_m(z)=1-e^{-z}Σ_{k<m}z^k/k!. -/
def depthFraction (m : ℕ) (z : ℝ) : ℝ :=
  1 - Real.exp (-z) * ∑ k ∈ Finset.range m, z ^ k / (Nat.factorial k : ℝ)

/-- 03.14 helper; ORDER O03. Conclusion: F_{m+1} has derivative
e^{-z}z^m/m! at every z, which equals F_m(z)-F_{m+1}(z). -/
theorem depthFraction_hasDerivAt (m : ℕ) (z : ℝ) :
    HasDerivAt (depthFraction (m + 1)) (Real.exp (-z) * z ^ m / (Nat.factorial m : ℝ)) z ∧
    Real.exp (-z) * z ^ m / (Nat.factorial m : ℝ) =
      depthFraction m z - depthFraction (m + 1) z := by
  have hsum : ∀ m : ℕ, HasDerivAt
      (fun z ↦ ∑ k ∈ Finset.range (m + 1), z ^ k / (Nat.factorial k : ℝ))
      (∑ k ∈ Finset.range m, z ^ k / (Nat.factorial k : ℝ)) z := by
    intro m
    induction m with
    | zero => simpa using hasDerivAt_const z (1 : ℝ)
    | succ m ih =>
      have hlast : HasDerivAt (fun z : ℝ ↦ z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
          (z ^ m / (Nat.factorial m : ℝ)) z := by
        have := ((hasDerivAt_pow (m + 1) z).div_const (Nat.factorial (m + 1) : ℝ))
        convert this using 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have := ih.add hlast
      simp only [Finset.sum_range_succ] at this ⊢
      exact this
  have hd := ((hasDerivAt_neg z).exp.mul (hsum m)).const_sub 1
  have hform : depthFraction (m + 1) = fun x ↦
      1 - Real.exp (-x) * ∑ k ∈ Finset.range (m + 1), x ^ k / (Nat.factorial k : ℝ) := rfl
  refine ⟨?_, ?_⟩
  · rw [hform]
    convert hd using 1
    rw [Finset.sum_range_succ]
    ring
  · simp only [depthFraction, Finset.sum_range_succ]; ring

/-- 03.14 helper; ORDER O03. Own conditions: a rate ν, an order m and a time t.
Conclusion, the identity (D6) in time: ν∫_0^t e^{-ν(t-s)}F_m(νs)ds=F_{m+1}(νt). -/
theorem depthFraction_convolution (ν : ℝ) (m : ℕ) (t : ℝ) :
    ν * ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * depthFraction m (ν * s) =
      depthFraction (m + 1) (ν * t) := by
  have hcont : Continuous (fun s ↦ depthFraction m (ν * s)) := by
    unfold depthFraction; fun_prop
  have hderiv (s : ℝ) : HasDerivAt (fun u ↦ Real.exp (ν * u) * depthFraction (m + 1) (ν * u))
      (ν * Real.exp (ν * s) * depthFraction m (ν * s)) s := by
    have h1 := ((hasDerivAt_id s).const_mul ν).exp
    have h2 := (depthFraction_hasDerivAt m (ν * s)).1.comp s ((hasDerivAt_id s).const_mul ν)
    have hk := (depthFraction_hasDerivAt m (ν * s)).2
    refine (h1.mul h2).congr_deriv ?_
    simp only [id_eq, Function.comp_apply]
    linear_combination (Real.exp (ν * s) * ν) * hk
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hderiv s)
    ((by fun_prop : Continuous (fun s ↦ ν * Real.exp (ν * s))).mul hcont |>.intervalIntegrable _ _)
  simp only [mul_zero, Real.exp_zero, one_mul] at hint
  have hF0 : depthFraction (m + 1) 0 = 0 := by
    simp [depthFraction, Finset.sum_range_succ', Real.exp_zero]
  rw [hF0, sub_zero] at hint
  have hfac : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * depthFraction m (ν * s)) =
      Real.exp (-ν * t) * ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * depthFraction m (ν * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hmove : (∫ s in (0 : ℝ)..t, ν * Real.exp (ν * s) * depthFraction m (ν * s)) =
      ν * ∫ s in (0 : ℝ)..t, Real.exp (ν * s) * depthFraction m (ν * s) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
  rw [hfac, ← mul_assoc, mul_comm ν, mul_assoc, ← hmove, hint, ← mul_assoc, ← Real.exp_add]
  simp

/-- 03.14 helper; ORDER O03. For z>=0, 0<=F_{m+1}(z)<=z^{m+1}/(m+1)!. -/
theorem depthFraction_bounds (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ depthFraction (m + 1) z ∧
      depthFraction (m + 1) z ≤ z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  have hd (u : ℝ) := (depthFraction_hasDerivAt m u).1
  have hF0 : depthFraction (m + 1) 0 = 0 := by
    simp [depthFraction, Finset.sum_range_succ', Real.exp_zero]
  constructor
  · have hmono : MonotoneOn (depthFraction (m + 1)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hd u).deriv]
          have : 0 ≤ u := le_of_lt (by simpa using hu)
          positivity)
    simpa [hF0] using hmono (le_refl (0:ℝ)) hz hz
  · have hpoly (u : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
        (u ^ m / (Nat.factorial m : ℝ)) u := by
      have := ((hasDerivAt_pow (m + 1) u).div_const (Nat.factorial (m + 1) : ℝ))
      convert this using 1
      rw [Nat.factorial_succ]; push_cast; field_simp
    have := derivative_upper hz (fun u _ ↦ hd u) (fun u _ ↦ hpoly u)
      (fun u hu ↦ by
        have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
        have h2 : 0 ≤ u ^ m / (Nat.factorial m : ℝ) := by have := hu.1; positivity
        calc Real.exp (-u) * u ^ m / (Nat.factorial m : ℝ)
            = Real.exp (-u) * (u ^ m / (Nat.factorial m : ℝ)) := by ring
          _ ≤ 1 * (u ^ m / (Nat.factorial m : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
          _ = _ := one_mul _)
      (by simp [hF0])
    exact this

/-- 03.14 helper; ORDER O03. Route depth in the held comparison: every content
has depth at least 0; depth at least d+1 means zero held drive at all
nonnegative times, nonpositive held residue, and depth at least d for every
positive incoming source. -/
def RouteDepth {M : ℕ} (e : Fin M → ℝ → ℝ) (R : Fin M → ℝ) (W : Fin M → Fin M → ℝ) :
    ℕ → Fin M → Prop
  | 0, _ => True
  | d + 1, i => (∀ s, 0 ≤ s → e i s = 0) ∧ R i ≤ 0 ∧ ∀ k, 0 < W i k → RouteDepth e R W d k

/-- For any case of noise. At the constant case this theorem is
`result_03_14_clause_3`. -/
theorem result_03_14_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (e : Fin M → ℝ → ℝ) (R : Fin M → ℝ) (W : Fin M → Fin M → ℝ) (x : Fin M → ℝ → ℝ)
    {Lψ K : ℝ} (hL : 0 ≤ Lψ) (hK0 : 0 ≤ K) (hK : ∀ i, ∑ l, max (W i l) 0 ≤ K)
    (hψ : ∀ z, 0 ≤ z → z ≤ K → experiment.data.data.transform.ψ z ≤ Lψ * z)
    (hflow : ∀ i t, 0 ≤ t → x i t = heldPath experiment.data.data.activity.ν 0
      (fun s ↦ normalizedTarget experiment.data.data.activity.σ experiment.data.data.activity.g
        (fun k ↦ experiment.data.data.transform.ψ (e k s + R k + ∑ l, W k l * x l s)) i) t)
    (hint : ∀ i t, IntervalIntegrable (fun s ↦ normalizedTarget experiment.data.data.activity.σ
        experiment.data.data.activity.g
        (fun k ↦ experiment.data.data.transform.ψ (e k s + R k + ∑ l, W k l * x l s)) i)
        volume 0 t) :
    (∀ d i, RouteDepth e R W d i → ∀ t, 0 ≤ t →
      0 ≤ x i t ∧
      x i t ≤ (1 - experiment.data.data.activity.g) *
        (Lψ * K / experiment.data.data.activity.σ) ^ d *
          depthFraction (d + 1) (experiment.data.data.activity.ν * t) ∧
      (1 - experiment.data.data.activity.g) * (Lψ * K / experiment.data.data.activity.σ) ^ d *
          depthFraction (d + 1) (experiment.data.data.activity.ν * t) ≤
        (1 - experiment.data.data.activity.g) * (Lψ * K / experiment.data.data.activity.σ) ^ d *
          ((experiment.data.data.activity.ν * t) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) ∧
    (∀ i, RouteDepth e R W 1 i →
      Lψ * ∑ l, max (W i l) 0 ≤ experiment.data.data.activity.g * experiment.data.data.activity.σ →
      ∀ t, 0 ≤ t → x i t = 0) := by
  set ν := experiment.data.data.activity.ν with hνdef
  set σ := experiment.data.data.activity.σ with hσdef
  set g := experiment.data.data.activity.g with hgdef
  set ψ := experiment.data.data.transform.ψ with hψdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have hσ : 0 < σ := experiment.data.data.activity.σ_pos
  have hg1 : g < 1 := experiment.data.data.activity.g_lt_one
  have hψ0 : ∀ z, 0 ≤ ψ z := experiment.data.data.transform.nonneg
  set Tg := fun i s ↦ normalizedTarget σ g
    (fun k ↦ ψ (e k s + R k + ∑ l, W k l * x l s)) i with hTg
  have hpool (s : ℝ) : σ ≤ pool σ (fun k ↦ ψ (e k s + R k + ∑ l, W k l * x l s)) := by
    unfold pool; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      hψ0 (e k s + R k + ∑ l, W k l * x l s)]
  have hT0 (i : Fin M) (s : ℝ) : 0 ≤ Tg i s := le_max_right _ _
  have hTshare (i : Fin M) (s : ℝ) :
      Tg i s ≤ ψ (e i s + R i + ∑ l, W i l * x l s) / σ := by
    apply max_le _ (div_nonneg (hψ0 _) hσ.le)
    have hP := hpool s
    have : ψ (e i s + R i + ∑ l, W i l * x l s) /
        pool σ (fun k ↦ ψ (e k s + R k + ∑ l, W k l * x l s)) ≤
        ψ (e i s + R i + ∑ l, W i l * x l s) / σ :=
      div_le_div_of_nonneg_left (hψ0 _) hσ hP
    linarith [experiment.data.data.activity.g_pos]
  have hTle (i : Fin M) (s : ℝ) : Tg i s ≤ 1 - g := by
    apply max_le _ (by linarith)
    have hP := hpool s
    have hle : ψ (e i s + R i + ∑ l, W i l * x l s) ≤
        pool σ (fun k ↦ ψ (e k s + R k + ∑ l, W k l * x l s)) := by
      unfold pool
      have := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦
        hψ0 (e k s + R k + ∑ l, W k l * x l s)) (Finset.mem_univ i)
      linarith
    have := (div_le_one (hσ.trans_le hP)).mpr hle
    linarith
  have hconvInt (i : Fin M) (t : ℝ) : IntervalIntegrable
      (fun s ↦ Real.exp (-ν * (t - s)) * Tg i s) volume 0 t :=
    (hint i t).continuousOn_mul (by fun_prop)
  have hnonneg (i : Fin M) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x i t := by
    rw [hflow i t ht]
    unfold heldPath
    simp only [mul_zero, zero_add]
    exact mul_nonneg hν.le (intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (hT0 i s))
  have hbound (i : Fin M) (t : ℝ) (ht : 0 ≤ t) (B : ℝ → ℝ) (hB : Continuous B)
      (hTB : ∀ s ∈ Icc 0 t, Tg i s ≤ B s) :
      x i t ≤ ν * ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * B s := by
    rw [hflow i t ht]
    unfold heldPath
    simp only [mul_zero, zero_add]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on ht (hconvInt i t)
      ((by fun_prop : Continuous fun s ↦ Real.exp (-ν * (t - s))).mul hB |>.intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hTB s hs) (Real.exp_pos _).le
  have hF1 (t : ℝ) : depthFraction 1 (ν * t) = 1 - Real.exp (-ν * t) := by
    simp [depthFraction]
  have hbase (i : Fin M) (t : ℝ) (ht : 0 ≤ t) : x i t ≤ (1 - g) * depthFraction 1 (ν * t) := by
    have h := hbound i t ht (fun _ ↦ 1 - g) continuous_const (fun s _ ↦ hTle i s)
    have hE := exp_decay_integral ν 0 t
    rw [intervalIntegral.integral_mul_const] at h
    rw [hF1]
    simp only [sub_zero] at hE
    nlinarith
  have hle1 (l : Fin M) (s : ℝ) (hs : 0 ≤ s) : x l s ≤ 1 := by
    have h := hbase l s hs
    have h1 : depthFraction 1 (ν * s) ≤ 1 := by
      rw [hF1]; linarith [Real.exp_pos (-ν * s)]
    have h2 : 0 ≤ depthFraction 1 (ν * s) := (depthFraction_bounds 0 (by positivity)).1
    nlinarith [experiment.data.data.activity.g_pos]
  have hraw (i : Fin M) (s : ℝ) (hs : 0 ≤ s) (hdepth : (∀ s, 0 ≤ s → e i s = 0) ∧ R i ≤ 0) :
      ψ (e i s + R i + ∑ l, W i l * x l s) ≤ Lψ * (∑ l, max (W i l) 0 * x l s) := by
    have hS : e i s + R i + ∑ l, W i l * x l s ≤ ∑ l, max (W i l) 0 * x l s := by
      rw [hdepth.1 s hs, zero_add]
      have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_right (le_max_left (W i l) 0) (hnonneg l s hs)
      linarith [hdepth.2]
    have hSnn : 0 ≤ ∑ l, max (W i l) 0 * x l s :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (le_max_right _ _) (hnonneg l s hs)
    have hSK : ∑ l, max (W i l) 0 * x l s ≤ K :=
      (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ mul_le_of_le_one_right (le_max_right _ _)
        (hle1 l s hs)).trans (hK i)
    by_cases hpos : e i s + R i + ∑ l, W i l * x l s ≤ 0
    · have hz : ψ (e i s + R i + ∑ l, W i l * x l s) = 0 :=
        experiment.data.data.transform.zero_of_nonpos _ hpos
      rw [hz]
      exact mul_nonneg hL hSnn
    · rw [not_le] at hpos
      have hmono : MonotoneOn ψ (Ioi 0) := experiment.data.data.transform.increasing.monotoneOn
      exact (hmono hpos (hpos.trans_le hS) hS).trans (hψ _ hSnn hSK)
  have hinput (i : Fin M) (s : ℝ) (hs : 0 ≤ s) (hdepth : (∀ s, 0 ≤ s → e i s = 0) ∧ R i ≤ 0) :
      Tg i s ≤ Lψ * (∑ l, max (W i l) 0 * x l s) / σ :=
    (hTshare i s).trans (div_le_div_of_nonneg_right (hraw i s hs hdepth) hσ.le)
  have hmain : ∀ d i, RouteDepth e R W d i → ∀ t, 0 ≤ t →
      x i t ≤ (1 - g) * (Lψ * K / σ) ^ d * depthFraction (d + 1) (ν * t) := by
    intro d
    induction d with
    | zero => intro i _ t ht; simpa using hbase i t ht
    | succ d ih =>
      intro i hi t ht
      obtain ⟨he, hR, hsrc⟩ := hi
      have hcontB : Continuous fun s ↦ (1 - g) * (Lψ * K / σ) ^ (d + 1) *
          depthFraction (d + 1) (ν * s) := by unfold depthFraction; fun_prop
      have h := hbound i t ht _ hcontB (fun s hs ↦ by
        refine (hinput i s hs.1 ⟨he, hR⟩).trans ?_
        have hF : 0 ≤ depthFraction (d + 1) (ν * s) :=
          (depthFraction_bounds d (mul_nonneg hν.le hs.1)).1
        have hterm : ∀ l, max (W i l) 0 * x l s ≤
            max (W i l) 0 * ((1 - g) * (Lψ * K / σ) ^ d * depthFraction (d + 1) (ν * s)) := by
          intro l
          by_cases hw : 0 < W i l
          · exact mul_le_mul_of_nonneg_left (ih l (hsrc l hw) s hs.1) (le_max_right _ _)
          · rw [max_eq_right (le_of_not_gt hw), zero_mul, zero_mul]
        have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
        rw [← Finset.sum_mul] at hsum
        have hBnn : 0 ≤ (1 - g) * (Lψ * K / σ) ^ d * depthFraction (d + 1) (ν * s) :=
          mul_nonneg (mul_nonneg (by linarith)
            (pow_nonneg (div_nonneg (mul_nonneg hL hK0) hσ.le) _))
            hF
        have hK' := mul_le_mul_of_nonneg_right (hK i) hBnn
        rw [div_le_iff₀ hσ]
        have : Lψ * ∑ l, max (W i l) 0 * x l s ≤
            Lψ * (K * ((1 - g) * (Lψ * K / σ) ^ d * depthFraction (d + 1) (ν * s))) :=
          mul_le_mul_of_nonneg_left (hsum.trans hK') hL
        have hc : (Lψ * K / σ) ^ (d + 1) * σ = (Lψ * K / σ) ^ d * (Lψ * K) := by
          rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hσ.ne']
        calc Lψ * ∑ l, max (W i l) 0 * x l s
            ≤ Lψ * (K * ((1 - g) * (Lψ * K / σ) ^ d * depthFraction (d + 1) (ν * s))) := this
          _ = (1 - g) * ((Lψ * K / σ) ^ d * (Lψ * K)) * depthFraction (d + 1) (ν * s) := by ring
          _ = (1 - g) * ((Lψ * K / σ) ^ (d + 1) * σ) * depthFraction (d + 1) (ν * s) := by
            rw [hc]
          _ = (1 - g) * (Lψ * K / σ) ^ (d + 1) * depthFraction (d + 1) (ν * s) * σ := by ring)
      have hconv := depthFraction_convolution ν (d + 1) t
      have hmove : (∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) *
          ((1 - g) * (Lψ * K / σ) ^ (d + 1) * depthFraction (d + 1) (ν * s))) =
          (1 - g) * (Lψ * K / σ) ^ (d + 1) *
            ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * depthFraction (d + 1) (ν * s) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext s; ring
      rw [hmove] at h
      calc x i t ≤ _ := h
        _ = (1 - g) * (Lψ * K / σ) ^ (d + 1) *
            (ν * ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * depthFraction (d + 1) (ν * s)) := by
          ring
        _ = _ := by rw [hconv]
  refine ⟨fun d i hi t ht ↦ ⟨hnonneg i t ht, hmain d i hi t ht, ?_⟩, fun i hi hgate t ht ↦ ?_⟩
  · apply mul_le_mul_of_nonneg_left (depthFraction_bounds d (mul_nonneg hν.le ht)).2
    exact mul_nonneg (by linarith) (pow_nonneg (div_nonneg (mul_nonneg hL hK0) hσ.le) _)
  · obtain ⟨he, hR, -⟩ := hi
    have hzero : ∀ s ∈ Icc 0 t, Tg i s ≤ 0 := by
      intro s hs
      have hS1 : ∑ l, max (W i l) 0 * x l s ≤ ∑ l, max (W i l) 0 :=
        Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right (le_max_right _ _) (hle1 l s hs.1)
      have hJ : ψ (e i s + R i + ∑ l, W i l * x l s) ≤ g * σ :=
        (hraw i s hs.1 ⟨he, hR⟩).trans ((mul_le_mul_of_nonneg_left hS1 hL).trans hgate)
      have hP := hpool s
      have hshare : ψ (e i s + R i + ∑ l, W i l * x l s) /
          pool σ (fun k ↦ ψ (e k s + R k + ∑ l, W k l * x l s)) ≤ g := by
        rw [div_le_iff₀ (hσ.trans_le hP)]
        nlinarith [experiment.data.data.activity.g_pos]
      exact max_le (by linarith) le_rfl
    have hle := hbound i t ht (fun _ ↦ 0) continuous_const hzero
    simp only [mul_zero, intervalIntegral.integral_zero] at hle
    exact le_antisymm hle (hnonneg i t ht)

/-- 03.14 helper; ORDER O03. Own conditions: rate ν>0 (hν), a target path T
right-continuous at the start (hT, continuity within [0,∞) at 0), integrable
on every [0,t] (hint), and ε>0 (hε). Conclusion: for some δ>0 the held path
from rest satisfies (T(0)-ε)(1-e^{-νt})<=x̄(t)<=(T(0)+ε)(1-e^{-νt}) on [0,δ]. -/
theorem heldPath_start_bracket {ν : ℝ} (hν : 0 < ν) {T : ℝ → ℝ}
    (hT : ContinuousWithinAt T (Ici 0) 0) (hint : ∀ t, IntervalIntegrable T volume 0 t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ t ∈ Icc 0 δ,
      (T 0 - ε) * (1 - Real.exp (-ν * t)) ≤ heldPath ν 0 T t ∧
      heldPath ν 0 T t ≤ (T 0 + ε) * (1 - Real.exp (-ν * t)) := by
  obtain ⟨δ0, hδ0, hball⟩ := Metric.continuousWithinAt_iff.mp hT ε hε
  refine ⟨δ0 / 2, half_pos hδ0, fun t ht ↦ ?_⟩
  have hclose : ∀ s ∈ Icc 0 t, |T s - T 0| ≤ ε := by
    intro s hs
    have hd : dist s 0 < δ0 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2, ht.2]
    have := hball hs.1 hd
    rw [Real.dist_eq] at this
    exact this.le
  have hE := exp_decay_integral ν 0 t
  simp only [sub_zero] at hE
  have hint' : IntervalIntegrable (fun s ↦ Real.exp (-ν * (t - s)) * T s) volume 0 t :=
    (hint t).continuousOn_mul (by fun_prop)
  have hcint (c : ℝ) : IntervalIntegrable (fun s ↦ Real.exp (-ν * (t - s)) * c) volume 0 t :=
    (by fun_prop : Continuous (fun s ↦ Real.exp (-ν * (t - s)) * c)).intervalIntegrable _ _
  have hconst (c : ℝ) : ν * ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s)) * c =
      c * (1 - Real.exp (-ν * t)) := by
    rw [intervalIntegral.integral_mul_const, ← hE]; ring
  unfold heldPath
  simp only [mul_zero, zero_add]
  constructor
  · rw [← hconst]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on ht.1 (hcint _) hint'
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [(abs_le.mp (hclose s hs)).1]
  · rw [← hconst]
    apply mul_le_mul_of_nonneg_left _ hν.le
    apply intervalIntegral.integral_mono_on ht.1 hint' (hcint _)
    intro s hs
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [(abs_le.mp (hclose s hs)).2]

/-- For any case of noise. At the constant case this theorem is
`result_03_14_clause_4`. -/
theorem result_03_14_clause_4_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M : ℕ}
    (Tg : Fin M → ℝ → ℝ) (hT : ∀ i, ContinuousWithinAt (Tg i) (Ici 0) 0)
    (hint : ∀ i t, IntervalIntegrable (Tg i) volume 0 t) (hTnn : ∀ i s, 0 ≤ s → 0 ≤ Tg i s)
    (hmaxpos : ∃ i, 0 < Tg i 0) :
    (∃ h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 → ∀ t i,
      FirstAt (fun j ↦ heldPath experiment.data.data.activity.ν 0 (Tg j)) (fun _ ↦ h) t i →
      ∀ j, Tg j 0 ≤ Tg i 0) ∧
    (∀ (o : ℝ → ℝ), Continuous o → StrictMono o → ∃ ω0, o 0 < ω0 ∧ ∀ ω, o 0 < ω → ω < ω0 →
      ∀ t i, ScoreFirstAt (fun j s ↦ o (heldPath experiment.data.data.activity.ν 0 (Tg j) s))
        ω t i → ∀ j, Tg j 0 ≤ Tg i 0) ∧
    (∀ hs : Fin M, (∀ j, j ≠ hs → Tg j 0 < Tg hs 0) → ∃ h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 →
      ∃ H μ, 0 < H ∧ 0 < μ ∧
        h + μ ≤ heldPath experiment.data.data.activity.ν 0 (Tg hs) H ∧
        ∀ j, j ≠ hs → ∀ t ∈ Icc 0 H,
          heldPath experiment.data.data.activity.ν 0 (Tg j) t ≤ h - μ) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have : Nonempty (Fin M) := ⟨hmaxpos.choose⟩
  set φ := fun t : ℝ ↦ 1 - Real.exp (-ν * t) with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφmono : StrictMono φ := fun a b hab ↦ by
    simp only [hφ]
    have : Real.exp (-ν * b) < Real.exp (-ν * a) := Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  have hφcont : Continuous φ := by simp only [hφ]; fun_prop
  have hφlt1 (t : ℝ) : φ t < 1 := by simp only [hφ]; linarith [Real.exp_pos (-ν * t)]
  -- the largest initial target and a uniform bracket near the start
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ Tg j 0)
    Finset.univ_nonempty
  have hamax : 0 < Tg imax 0 := by
    obtain ⟨i, hi⟩ := hmaxpos; exact hi.trans_le (himax i (Finset.mem_univ _))
  have bracket (ε : ℝ) (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ j, ∀ t ∈ Icc 0 δ,
      (Tg j 0 - ε) * φ t ≤ heldPath ν 0 (Tg j) t ∧ heldPath ν 0 (Tg j) t ≤ (Tg j 0 + ε) * φ t := by
    choose δ hδ hb using fun j ↦ heldPath_start_bracket hν (hT j) (hint j) hε
    obtain ⟨jm, -, hjm⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
    refine ⟨δ jm, hδ jm, fun j t ht ↦ hb j t ⟨ht.1, ht.2.trans (hjm j (Finset.mem_univ _))⟩⟩
  -- (i): a winner at a small requirement has a largest initial target
  have part1 : ∃ h0, 0 < h0 ∧ ∀ h, 0 < h → h < h0 → ∀ t i,
      FirstAt (fun j ↦ heldPath ν 0 (Tg j)) (fun _ ↦ h) t i → ∀ j, Tg j 0 ≤ Tg i 0 := by
    let lower := Finset.univ.filter (fun j ↦ Tg j 0 < Tg imax 0)
    let gap := if hlow : lower.Nonempty then
      Tg imax 0 - lower.sup' hlow (fun j ↦ Tg j 0) else Tg imax 0
    have hgap : 0 < gap := by
      by_cases hlow : lower.Nonempty
      · simp only [gap, hlow, dite_true]
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hlow (fun j ↦ Tg j 0)
        rw [hjeq]; exact sub_pos.mpr (Finset.mem_filter.mp hj).2
      · simp only [gap, hlow, dite_false]; exact hamax
    have hgapj : ∀ j, Tg j 0 < Tg imax 0 → Tg j 0 + gap ≤ Tg imax 0 := by
      intro j hj
      have hlow : lower.Nonempty := ⟨j, by simp [lower, hj]⟩
      simp only [gap, hlow, dite_true]
      have := Finset.le_sup' (fun j ↦ Tg j 0) (show j ∈ lower by simp [lower, hj])
      linarith
    have hgap_le : gap ≤ Tg imax 0 := by
      by_cases hlow : lower.Nonempty
      · simp only [gap, hlow, dite_true]
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hlow (fun j ↦ Tg j 0)
        rw [hjeq]; linarith [hTnn j 0 le_rfl]
      · simp only [gap, hlow, dite_false]; exact le_rfl
    obtain ⟨δ, hδ, hb⟩ := bracket (gap / 3) (by linarith)
    have hA : 0 < Tg imax 0 - gap / 3 := by linarith
    refine ⟨(Tg imax 0 - gap / 3) * φ δ, mul_pos hA (by
      have := hφmono hδ; rw [hφ0] at this; exact this), fun h hh hh0 t i hf j ↦ ?_⟩
    by_contra hcon
    rw [not_le] at hcon
    have hi_low : Tg i 0 < Tg imax 0 := hcon.trans_le (himax j (Finset.mem_univ _))
    -- the largest target reaches h by a time H' <= δ
    obtain ⟨H', hH'0, hH'δ, hH'⟩ : ∃ H', 0 ≤ H' ∧ H' ≤ δ ∧ (Tg imax 0 - gap / 3) * φ H' = h := by
      have hcont : ContinuousOn (fun u ↦ (Tg imax 0 - gap / 3) * φ u) (Icc 0 δ) :=
        (continuous_const.mul hφcont).continuousOn
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hδ.le hcont
        ⟨by simp only [hφ0, mul_zero]; exact hh.le, hh0.le⟩
      exact ⟨u, hu.1, hu.2, hue⟩
    have ht_le : t ≤ H' := by
      by_contra hlt
      rw [not_le] at hlt
      have := hf.2.2.1 H' hH'0 hlt imax
      linarith [(hb imax H' ⟨hH'0, hH'δ⟩).1]
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le hf.1 with h0 | h0
      · have := hf.2.1
        rw [← h0] at this
        simp [heldPath] at this
        linarith
      · exact h0
    have htδ : t ∈ Icc 0 δ := ⟨hf.1, ht_le.trans hH'δ⟩
    have hφt : 0 < φ t := by have := hφmono ht_pos; rwa [hφ0] at this
    have hxi := (hb i t htδ).2
    have hBi : (Tg i 0 + gap / 3) * φ t < (Tg imax 0 - gap / 3) * φ t := by
      apply mul_lt_mul_of_pos_right _ hφt
      linarith [hgapj i hi_low]
    -- the largest target was already above h strictly before t
    have hAt : h < (Tg imax 0 - gap / 3) * φ t := by linarith [hf.2.1]
    obtain ⟨s, hs0, hst, hs⟩ : ∃ s, 0 ≤ s ∧ s < t ∧ h ≤ (Tg imax 0 - gap / 3) * φ s := by
      have hcont : ContinuousOn (fun u ↦ (Tg imax 0 - gap / 3) * φ u) (Icc 0 t) :=
        (continuous_const.mul hφcont).continuousOn
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht_pos.le hcont
        ⟨by simp only [hφ0, mul_zero]; exact hh.le, hAt.le⟩
      rcases eq_or_lt_of_le hu.2 with hut | hut
      · rw [hut] at hue; linarith
      · exact ⟨u, hu.1, hut, hue.ge⟩
    have := hf.2.2.1 s hs0 hst imax
    linarith [(hb imax s ⟨hs0, hst.le.trans htδ.2⟩).1]
  refine ⟨part1, fun o ho hmo ↦ ?_, fun hs huniq ↦ ?_⟩
  · obtain ⟨h0, hh0, hwin⟩ := part1
    refine ⟨o (h0 / 2), hmo (half_pos hh0), fun ω hω hω0 t i hf ↦ ?_⟩
    have hnn (j : Fin M) (u : ℝ) (hu : 0 ≤ u) : 0 ≤ heldPath ν 0 (Tg j) u := by
      unfold heldPath
      simp only [mul_zero, zero_add]
      exact mul_nonneg hν.le (intervalIntegral.integral_nonneg hu fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hTnn j s hs.1))
    have hne : Set.Nonempty {x | 0 ≤ x ∧ ω ≤ o x} := ⟨h0 / 2, by linarith, hω0.le⟩
    have hthr := score_threshold ho (hmo.monotone.monotoneOn _) hne
    have hpos : 0 < scoreRequirement o ω := by
      rcases eq_or_lt_of_le hthr.1 with h | h
      · have := (hthr.2 0 le_rfl).mpr h.symm.le; linarith
      · exact h
    have hlt : scoreRequirement o ω < h0 := by
      have := (hthr.2 (h0 / 2) (by linarith)).mp hω0.le; linarith
    have hcont (j : Fin M) : Continuous (heldPath ν 0 (Tg j)) := by
      have hprim : Continuous (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (ν * s) * Tg j s) :=
        intervalIntegral.continuous_primitive (fun a b ↦
          ((hint j a).symm.trans (hint j b)).continuousOn_mul (by fun_prop)) 0
      have heq : heldPath ν 0 (Tg j) = fun u ↦
          ν * (Real.exp (-ν * u) * ∫ s in (0 : ℝ)..u, Real.exp (ν * s) * Tg j s) := by
        funext u
        unfold heldPath
        simp only [mul_zero, zero_add]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext s
        rw [← mul_assoc, ← Real.exp_add]; ring_nf
      rw [heq]; fun_prop
    have hbridge := scoreFirstAt_iff_firstAt (fun j s ↦ o (heldPath ν 0 (Tg j) s))
      (fun j ↦ heldPath ν 0 (Tg j)) (fun _ ↦ scoreRequirement o ω) ω t i
      (fun j ↦ ho.comp (hcont j))
      (fun j ↦ by simp only [heldPath, mul_zero, zero_add, intervalIntegral.integral_same,
        Real.exp_zero]; simpa using hω)
      (fun j u hu ↦ hthr.2 _ (hnn j u hu))
    exact hwin _ hpos hlt t i (hbridge.mp hf)
  · -- (iii): the unique largest output wins every small bar by explicit margins
    set A := Tg hs 0 with hAdef
    obtain ⟨j2, -, hj2⟩ : ∃ j2 ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ Finset.univ,
        (if j = hs then 0 else Tg j 0) ≤ (if j2 = hs then 0 else Tg j2 0) :=
      Finset.exists_max_image _ _ Finset.univ_nonempty
    set B0 := if j2 = hs then 0 else Tg j2 0 with hB0
    have hB0lt : B0 < A := by
      by_cases h : j2 = hs
      · simp only [hB0, h, ite_true]
        exact hamax.trans_le (by
          by_cases hi : imax = hs
          · rw [hi]
          · exact (huniq imax hi).le)
      · simp only [hB0, h, ite_false]; exact huniq j2 h
    have hB0nn : 0 ≤ B0 := by
      by_cases h : j2 = hs
      · simp [hB0, h]
      · simp only [hB0, h, ite_false]; exact hTnn j2 0 le_rfl
    have hrival : ∀ j, j ≠ hs → Tg j 0 ≤ B0 := by
      intro j hj
      have := hj2 j (Finset.mem_univ _)
      simpa [hj] using this
    set ε := (A - B0) / 3 with hε
    have hεpos : 0 < ε := by linarith
    obtain ⟨δ, hδ, hb⟩ := bracket ε hεpos
    have hφδ : 0 < φ δ := by have := hφmono hδ; rwa [hφ0] at this
    set Ah := A - ε with hAh
    set Bh := B0 + ε with hBh
    have hAB : Bh < Ah := by linarith
    have hBhpos : 0 < Bh := by linarith
    have hsum : 0 < Ah + Bh := by linarith
    refine ⟨(Ah + Bh) / 2 * φ δ, mul_pos (half_pos hsum) hφδ, fun h hh hh0 ↦ ?_⟩
    have hfrac : 2 * h / (Ah + Bh) < φ δ := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    obtain ⟨H, hH0, hHδ, hHφ⟩ : ∃ H, 0 ≤ H ∧ H ≤ δ ∧ φ H = 2 * h / (Ah + Bh) := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hδ.le hφcont.continuousOn
        ⟨by rw [hφ0]; exact div_nonneg (by linarith) hsum.le, hfrac.le⟩
      exact ⟨u, hu.1, hu.2, hue⟩
    have hHpos : 0 < H := by
      rcases eq_or_lt_of_le hH0 with h0 | h0
      · rw [← h0, hφ0] at hHφ
        have : 0 < 2 * h / (Ah + Bh) := div_pos (by linarith) hsum
        linarith
      · exact h0
    refine ⟨H, h * (Ah - Bh) / (Ah + Bh), hHpos, by
      apply div_pos (mul_pos hh (by linarith)) (by linarith), ?_, ?_⟩
    · have h1 := (hb hs H ⟨hH0, hHδ⟩).1
      calc h + h * (Ah - Bh) / (Ah + Bh) = Ah * (2 * h / (Ah + Bh)) := by
            field_simp [hsum.ne']; ring
        _ = (Tg hs 0 - ε) * φ H := by rw [hHφ]
        _ ≤ _ := h1
    · intro j hj t ht
      have htδ : t ∈ Icc 0 δ := ⟨ht.1, ht.2.trans hHδ⟩
      have h2 := (hb j t htδ).2
      have hφt : φ t ≤ φ H := hφmono.monotone ht.2
      have hφt0 : 0 ≤ φ t := by have := hφmono.monotone ht.1; rwa [hφ0] at this
      calc heldPath ν 0 (Tg j) t ≤ (Tg j 0 + ε) * φ t := h2
        _ ≤ Bh * φ t := mul_le_mul_of_nonneg_right (by linarith [hrival j hj]) hφt0
        _ ≤ Bh * φ H := mul_le_mul_of_nonneg_left hφt hBhpos.le
        _ = h - h * (Ah - Bh) / (Ah + Bh) := by rw [hHφ]; field_simp [hsum.ne']; ring

/-- 03.2 helper; ORDER O03. The safe-history operator Qf=1_B·Pf of a history
kernel P and safe set B, on [0,∞]-valued functions of histories. -/
def safeStep {S : Type*} [MeasurableSpace S] (P : Kernel S S) (B : Set S)
    (f : S → ℝ≥0∞) : S → ℝ≥0∞ :=
  B.indicator (fun s ↦ ∫⁻ y, f y ∂(P s))

/-- 03.2 helper; ORDER O03. The homogeneous history chain's step kernels for
the Ionescu–Tulcea construction: the next history is drawn from P at the
current one. -/
def chainKernel {S : Type*} [MeasurableSpace S] (P : Kernel S S) (k : ℕ) :
    Kernel (Π _ : Finset.Iic k, S) S :=
  P.comap (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P] (k : ℕ) :
    IsMarkovKernel (chainKernel P k) := by
  unfold chainKernel; infer_instance

/-- 03.2 helper; ORDER O03. Own conditions: a Markov history kernel P, a
measurable safe set B (hB), a step count N, a measurable final weight f (hf)
and a start s. Conclusion: under the chain's law of histories 0..N from s, the
expected weight f(X_N) on the event that every history up to N is safe equals
Q^N(1_B·f)(s). -/
theorem chain_safe_weight {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    {B : Set S} (hB : MeasurableSet B) (N : ℕ) :
    ∀ (f : S → ℝ≥0∞), Measurable f → ∀ s,
      ∫⁻ x, {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B}.indicator
          (fun x ↦ f (x ⟨N, Finset.mem_Iic.2 le_rfl⟩)) x
        ∂(Kernel.partialTraj (X := fun _ ↦ S) (chainKernel P) 0 N (fun _ ↦ s)) =
      (safeStep P B)^[N] (B.indicator f) s := by
  have hsafe (M : ℕ) : MeasurableSet {x : Π _ : Finset.Iic M, S | ∀ i, x i ∈ B} := by
    have : {x : Π _ : Finset.Iic M, S | ∀ i, x i ∈ B} = ⋂ i, (fun x ↦ x i) ⁻¹' B := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hB
  induction N with
  | zero =>
    intro f hf s
    have hm : Measurable ({x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B}.indicator
        (fun x ↦ f (x ⟨0, Finset.mem_Iic.2 le_rfl⟩))) :=
      (hf.comp (measurable_pi_apply _)).indicator (hsafe 0)
    rw [Kernel.partialTraj_self, Kernel.id_apply, lintegral_dirac' _ hm]
    simp only [Function.iterate_zero, id]
    by_cases hs : s ∈ B
    · have hmem : (fun _ ↦ s : Π _ : Finset.Iic 0, S) ∈
          {x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B} := fun _ ↦ hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
    · have hnmem : (fun _ ↦ s : Π _ : Finset.Iic 0, S) ∉
          {x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B} := fun h ↦ hs (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnmem]
  | succ N ih =>
    intro f hf s
    have hg : Measurable ({x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B}.indicator
        (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))) :=
      (hf.comp (measurable_pi_apply _)).indicator (hsafe (N + 1))
    have hP := measurable_IicProdIoc (X := fun _ : ℕ ↦ S) (m := N) (n := N + 1)
    have hgc : Measurable (fun a ↦ {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B}.indicator
        (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
          (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) a)) := by
      exact hg.comp hP
    rw [Kernel.partialTraj_succ_of_le (Nat.zero_le N), Kernel.lintegral_map _ hP _ hg,
      Kernel.lintegral_comp _ _ _ hgc]
    have hinner (x : Π _ : Finset.Iic N, S) :
        ∫⁻ p, {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
              (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) p)
          ∂((Kernel.id ×ₖ ((chainKernel P N).map (MeasurableEquiv.piSingleton
            (X := fun _ ↦ S) N))) x) =
        {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B}.indicator
          (fun x ↦ (fun s' ↦ ∫⁻ y, B.indicator f y ∂(P s'))
            (x ⟨N, Finset.mem_Iic.2 le_rfl⟩)) x := by
      have hgx : Measurable (fun b : Π _ : Finset.Ioc N (N + 1), S ↦
          {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
            (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) (x, b))) := by
        exact hgc.comp measurable_prodMk_left
      rw [Kernel.lintegral_id_prod hgc,
        Kernel.lintegral_map _ (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S) N).measurable _
          hgx]
      simp only [chainKernel, Kernel.comap_apply]
      by_cases hx : ∀ i, x i ∈ B
      · rw [Set.indicator_of_mem (show x ∈ {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B} from hx)]
        congr 1; funext y
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem]
          · simp [IicProdIoc, MeasurableEquiv.piSingleton]
          · intro i
            simp only [IicProdIoc, MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_mk]
            split_ifs with h
            · exact hx _
            · simpa using hy
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
          intro h
          apply hy
          simpa [IicProdIoc, MeasurableEquiv.piSingleton] using h ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩
      · rw [Set.indicator_of_notMem (show x ∉ {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B} from hx)]
        simp only [not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        have hzero : ∀ y, {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
            (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ ↦ S) N y)) = 0 := by
          intro y
          apply Set.indicator_of_notMem
          intro h
          apply hi
          simpa [IicProdIoc, Finset.mem_Iic.1 i.2] using
            h ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ N))⟩
        rw [lintegral_congr hzero, lintegral_zero]
    simp_rw [hinner]
    have hF : Measurable (fun s' ↦ ∫⁻ y, B.indicator f y ∂(P s')) :=
      (hf.indicator hB).lintegral_kernel
    rw [ih _ hF s, Function.iterate_succ_apply]
    rfl

/-- 03.2 helper; ORDER O03. The iterated kernel weight of step-dependent sets:
R_0f=1_{B_0}f and R_{N+1}f=R_N(P(1_{B_{N+1}}f)). -/
def cylinderWeight {S : Type*} [MeasurableSpace S] (P : Kernel S S) (B : ℕ → Set S) :
    ℕ → (S → ℝ≥0∞) → S → ℝ≥0∞
  | 0, f => (B 0).indicator f
  | N + 1, f => cylinderWeight P B N (fun s' ↦ ∫⁻ y, (B (N + 1)).indicator f y ∂(P s'))

/-- 03.2 helper; ORDER O03. Own conditions: a Markov kernel P, measurable
step sets B_k (hB), a step count N, a measurable final weight f and a start s.
Conclusion: under the chain's law of states 0..N from s, the expected weight
f(X_N) on the event that X_k lies in B_k for every k<=N equals R_Nf(s). -/
theorem chain_cylinder_weight {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    {B : ℕ → Set S} (hB : ∀ k, MeasurableSet (B k)) (N : ℕ) :
    ∀ (f : S → ℝ≥0∞), Measurable f → ∀ s,
      ∫⁻ x, {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B i.1}.indicator
          (fun x ↦ f (x ⟨N, Finset.mem_Iic.2 le_rfl⟩)) x
        ∂(Kernel.partialTraj (X := fun _ ↦ S) (chainKernel P) 0 N (fun _ ↦ s)) =
      cylinderWeight P B N f s := by
  have hsafe (M : ℕ) : MeasurableSet {x : Π _ : Finset.Iic M, S | ∀ i, x i ∈ B i.1} := by
    have : {x : Π _ : Finset.Iic M, S | ∀ i, x i ∈ B i.1} = ⋂ i, (fun x ↦ x i) ⁻¹' B i.1 := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (hB i.1)
  induction N with
  | zero =>
    intro f hf s
    have hm : Measurable ({x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B i.1}.indicator
        (fun x ↦ f (x ⟨0, Finset.mem_Iic.2 le_rfl⟩))) :=
      (hf.comp (measurable_pi_apply _)).indicator (hsafe 0)
    rw [Kernel.partialTraj_self, Kernel.id_apply, lintegral_dirac' _ hm]
    simp only [cylinderWeight]
    by_cases hs : s ∈ B 0
    · have hmem : (fun _ ↦ s : Π _ : Finset.Iic 0, S) ∈
          {x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B i.1} := fun i ↦ by
            have h0 : i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := Subtype.ext (by
              simpa using Finset.mem_Iic.1 i.2)
            subst h0; exact hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
    · have hnmem : (fun _ ↦ s : Π _ : Finset.Iic 0, S) ∉
          {x : Π _ : Finset.Iic 0, S | ∀ i, x i ∈ B i.1} :=
        fun h ↦ hs (h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnmem]
  | succ N ih =>
    intro f hf s
    have hg : Measurable ({x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B i.1}.indicator
        (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))) :=
      (hf.comp (measurable_pi_apply _)).indicator (hsafe (N + 1))
    have hP := measurable_IicProdIoc (X := fun _ : ℕ ↦ S) (m := N) (n := N + 1)
    have hgc : Measurable (fun a ↦ {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B i.1}.indicator
        (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
          (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) a)) := by
      exact hg.comp hP
    rw [Kernel.partialTraj_succ_of_le (Nat.zero_le N), Kernel.lintegral_map _ hP _ hg,
      Kernel.lintegral_comp _ _ _ hgc]
    have hinner (x : Π _ : Finset.Iic N, S) :
        ∫⁻ p, {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B i.1}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
              (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) p)
          ∂((Kernel.id ×ₖ ((chainKernel P N).map (MeasurableEquiv.piSingleton
            (X := fun _ ↦ S) N))) x) =
        {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B i.1}.indicator
          (fun x ↦ (fun s' ↦ ∫⁻ y, (B (N + 1)).indicator f y ∂(P s'))
            (x ⟨N, Finset.mem_Iic.2 le_rfl⟩)) x := by
      have hgx : Measurable (fun b : Π _ : Finset.Ioc N (N + 1), S ↦
          {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B i.1}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
            (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1) (x, b))) := by
        exact hgc.comp measurable_prodMk_left
      rw [Kernel.lintegral_id_prod hgc,
        Kernel.lintegral_map _ (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ S) N).measurable _
          hgx]
      simp only [chainKernel, Kernel.comap_apply]
      by_cases hx : ∀ i : Finset.Iic N, x i ∈ B i.1
      · rw [Set.indicator_of_mem (show x ∈ {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B i.1} from hx)]
        congr 1; funext y
        by_cases hy : y ∈ B (N + 1)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem]
          · simp [IicProdIoc, MeasurableEquiv.piSingleton]
          · intro i
            simp only [IicProdIoc, MeasurableEquiv.piSingleton, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_mk]
            split_ifs with h
            · exact hx ⟨i.1, Finset.mem_Iic.2 h⟩
            · have hi : i.1 = N + 1 := le_antisymm (Finset.mem_Iic.1 i.2) (Nat.lt_of_not_le h)
              simpa [hi] using hy
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
          intro h
          apply hy
          simpa [IicProdIoc, MeasurableEquiv.piSingleton] using h ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩
      · rw [Set.indicator_of_notMem
          (show x ∉ {x : Π _ : Finset.Iic N, S | ∀ i, x i ∈ B i.1} from hx)]
        simp only [not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        have hzero : ∀ y, {x : Π _ : Finset.Iic (N + 1), S | ∀ i, x i ∈ B i.1}.indicator
            (fun x ↦ f (x ⟨N + 1, Finset.mem_Iic.2 le_rfl⟩))
            (IicProdIoc (X := fun _ : ℕ ↦ S) N (N + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ ↦ S) N y)) = 0 := by
          intro y
          apply Set.indicator_of_notMem
          intro h
          apply hi
          simpa [IicProdIoc, Finset.mem_Iic.1 i.2] using
            h ⟨i.1, Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.2).trans (Nat.le_succ N))⟩
        rw [lintegral_congr hzero, lintegral_zero]
    simp_rw [hinner]
    have hF : Measurable (fun s' ↦ ∫⁻ y, (B (N + 1)).indicator f y ∂(P s')) :=
      (hf.indicator (hB (N + 1))).lintegral_kernel
    rw [ih _ hF s]
    rfl

/-- 03.19 (OC10a): the late route's transformed inputs: the head L with constant input 2/5, the
follower H fed only by W_HL=6 from the head's activity x, the primary content with zero input. -/
def lateInputs (x : ℝ) : Fin 3 → ℝ := ![2/5, 6 * x, 0]

/-- 03.19 (OC10a): the head's held target from the complete pool, σ=1, g=1/10. -/
def lateHead (x : ℝ) : ℝ := normalizedTarget 1 (1/10) (lateInputs x) 0

/-- 03.19 (OC10a): the follower's held target from the same complete pool. -/
def lateFollower (x : ℝ) : ℝ := normalizedTarget 1 (1/10) (lateInputs x) 1

theorem late_pool (x : ℝ) : pool 1 (lateInputs x) = 7/5 + 6 * x := by
  simp [pool, lateInputs, Fin.sum_univ_three]; ring

theorem lateHead_eq {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/10) :
    lateHead x = (2/5) / (7/5 + 6 * x) - 1/10 := by
  unfold lateHead normalizedTarget
  rw [late_pool]
  have hp : 0 < 7/5 + 6 * x := by linarith
  apply max_eq_left
  rw [sub_nonneg, le_div_iff₀ hp]
  simp [lateInputs]
  linarith

theorem lateFollower_eq {x : ℝ} : lateFollower x = max (6 * x / (7/5 + 6 * x) - 1/10) 0 := by
  unfold lateFollower normalizedTarget
  rw [late_pool]
  simp [lateInputs]

/-- 03.19 (OC10a): the head's clock, the separable time integral of its held equation
x'=a_L(x)-x from rest: φ(x)=-(5/8)log(1-10x)-(3/8)log(1+30x/13). -/
def lateClock (y : ℝ) : ℝ := -(5/8) * Real.log (1 - 10 * y) - (3/8) * Real.log (1 + 30 * y / 13)

theorem lateClock_hasDeriv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1/10) :
    HasDerivAt lateClock ((lateHead y - y)⁻¹) y := by
  have h1 : 0 < 1 - 10 * y := by linarith
  have h2 : 0 < 1 + 30 * y / 13 := by linarith
  have d1 : HasDerivAt (fun y ↦ Real.log (1 - 10 * y)) ((-10) / (1 - 10 * y)) y := by
    have := ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).const_mul 10)).log h1.ne'
    simpa using this
  have d2 : HasDerivAt (fun y ↦ Real.log (1 + 30 * y / 13)) ((30/13) / (1 + 30 * y / 13)) y := by
    have := ((hasDerivAt_const y (1:ℝ)).add (((hasDerivAt_id y).const_mul 30).div_const 13)).log
      h2.ne'
    simpa using this
  have hd := (d1.const_mul (-(5/8))).sub (d2.const_mul (3/8))
  convert hd using 1
  · ext z; simp only [lateClock, Pi.sub_apply]
  · rw [lateHead_eq hy0 hy1.le]
    have hp : 0 < 7/5 + 6 * y := by linarith
    have hq : 0 < 13/5 + 6 * y := by linarith
    have hG : (2/5) / (7/5 + 6 * y) - 1/10 - y = (1/10 - y) * (13/5 + 6 * y) / (7/5 + 6 * y) := by
      field_simp; ring
    rw [hG]
    field_simp
    ring

/-- 03.19 (OC10a): on [0,1/10) the head's held drift a_L(y)-y is positive and at most 13/70. -/
theorem lateDrift_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1/10) :
    0 < lateHead y - y ∧ lateHead y ≤ 13/70 := by
  rw [lateHead_eq hy0 hy1.le]
  have hp : 0 < 7/5 + 6 * y := by linarith
  constructor
  · have hG : (2/5) / (7/5 + 6 * y) - 1/10 - y =
        (1/10 - y) * (13/5 + 6 * y) / (7/5 + 6 * y) := by field_simp; ring
    rw [hG]; apply div_pos (mul_pos (by linarith) (by linarith)) hp
  · rw [div_sub' (by positivity), div_le_iff₀ hp]; nlinarith

/-- 03.19 (OC10a): the clock grows at least as fast as its argument on [0,1/10). -/
theorem lateClock_sub_mono {y1 y2 : ℝ} (h0 : 0 ≤ y1) (h12 : y1 ≤ y2) (h2 : y2 < 1/10) :
    y2 - y1 ≤ lateClock y2 - lateClock y1 := by
  have hmono : MonotoneOn (fun y ↦ lateClock y - y) (Ico 0 (1/10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1/10))
    · intro y hy
      exact ((lateClock_hasDeriv hy.1 hy.2).sub (hasDerivAt_id' y)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      exact ((lateClock_hasDeriv hy.1.le hy.2).sub (hasDerivAt_id' y)).differentiableAt
        |>.differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have hd : HasDerivAt (fun y ↦ lateClock y - y) ((lateHead y - y)⁻¹ - 1) y :=
        (lateClock_hasDeriv hy.1.le hy.2).sub (hasDerivAt_id' y)
      rw [hd.deriv]
      obtain ⟨hpos, hle⟩ := lateDrift_bounds hy.1.le hy.2
      have : 1 ≤ (lateHead y - y)⁻¹ := by
        rw [one_le_inv₀ hpos]; linarith [hy.1]
      linarith
  have := hmono ⟨h0, h12.trans_lt h2⟩ ⟨h0.trans h12, h2⟩ h12
  simp only at this
  linarith

theorem lateClock_zero : lateClock 0 = 0 := by simp [lateClock]

/-- 03.19 (OC10a): the clock exceeds every τ≥0 before 1/10. -/
theorem lateClock_unbounded {τ : ℝ} (hτ : 0 ≤ τ) : ∃ b, 0 ≤ b ∧ b < 1/10 ∧ τ ≤ lateClock b := by
  set c : ℝ := τ + (3/8) * Real.log (16/13)
  set b : ℝ := (1 - Real.exp (-(8/5) * c)) / 10
  have hc : 0 ≤ c := by
    have : 0 ≤ Real.log (16/13) := Real.log_nonneg (by norm_num)
    positivity
  have he1 : Real.exp (-(8/5) * c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-(8/5) * c)
  refine ⟨b, by simp only [b]; linarith, by simp only [b]; linarith, ?_⟩
  have h1 : 1 - 10 * b = Real.exp (-(8/5) * c) := by simp only [b]; ring
  have hlog : Real.log (1 + 30 * b / 13) ≤ Real.log (16/13) := by
    apply Real.log_le_log (by simp only [b]; nlinarith)
    simp only [b]; nlinarith
  unfold lateClock
  rw [h1, Real.log_exp]
  have : -(5/8) * (-(8/5) * c) = c := by ring
  have hcdef : c = τ + 3/8 * Real.log (16/13) := rfl
  linarith

/-- 03.19 (OC10a): every τ≥0 is the clock of exactly one y in [0,1/10). -/
theorem lateClock_surj {τ : ℝ} (hτ : 0 ≤ τ) : ∃ y, (0 ≤ y ∧ y < 1/10) ∧ lateClock y = τ := by
  obtain ⟨b, hb0, hb1, hτb⟩ := lateClock_unbounded hτ
  have hcont : ContinuousOn lateClock (Icc 0 b) := fun y hy ↦
    (lateClock_hasDeriv hy.1 (hy.2.trans_lt hb1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hyτ⟩ := intermediate_value_Icc hb0 hcont ⟨by rw [lateClock_zero]; exact hτ, hτb⟩
  exact ⟨y, ⟨hy.1, hy.2.trans_lt hb1⟩, hyτ⟩

/-- 03.19 (OC10a): the head's held activity from rest, the inverse of its clock; zero before
time zero. -/
def lateHeadPath (τ : ℝ) : ℝ :=
  if h : 0 ≤ τ then Classical.choose (lateClock_surj h) else 0

theorem lateHeadPath_spec {τ : ℝ} (hτ : 0 ≤ τ) :
    (0 ≤ lateHeadPath τ ∧ lateHeadPath τ < 1/10) ∧ lateClock (lateHeadPath τ) = τ := by
  unfold lateHeadPath
  rw [dite_eq_left hτ]
  exact Classical.choose_spec (lateClock_surj hτ)

theorem lateHeadPath_lipschitz {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |lateHeadPath t - lateHeadPath s| ≤ |t - s| := by
  obtain ⟨hs1, hs2⟩ := lateHeadPath_spec hs
  obtain ⟨ht1, ht2⟩ := lateHeadPath_spec ht
  rcases le_total (lateHeadPath s) (lateHeadPath t) with h | h
  · have := lateClock_sub_mono hs1.1 h ht1.2
    rw [hs2, ht2] at this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact this
  · have := lateClock_sub_mono ht1.1 h hs1.2
    rw [hs2, ht2] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem lateClock_strictMono {y1 y2 : ℝ} (h0 : 0 ≤ y1) (h12 : y1 < y2) (h2 : y2 < 1/10) :
    lateClock y1 < lateClock y2 := by
  have := lateClock_sub_mono h0 h12.le h2
  linarith

theorem lateHeadPath_clock {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1/10) :
    lateHeadPath (lateClock y) = y := by
  have hc : 0 ≤ lateClock y := by
    have := lateClock_sub_mono le_rfl h0 h1
    rw [lateClock_zero] at this; linarith
  obtain ⟨⟨hy0, hy1⟩, hyc⟩ := lateHeadPath_spec hc
  rcases lt_trichotomy (lateHeadPath (lateClock y)) y with h | h | h
  · have := lateClock_strictMono hy0 h h1; linarith
  · exact h
  · have := lateClock_strictMono h0 h hy1; linarith

theorem lateHeadPath_zero : lateHeadPath 0 = 0 := by
  have := lateHeadPath_clock (y := 0) le_rfl (by norm_num)
  rwa [lateClock_zero] at this

theorem lateHeadPath_continuousOn : ContinuousOn lateHeadPath (Ici 0) := by
  have hL : LipschitzOnWith 1 lateHeadPath (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have := lateHeadPath_lipschitz (s := t) (t := s) ht hs
    exact this
  exact hL.continuousOn

theorem lateHeadPath_hasDeriv {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt lateHeadPath (lateHead (lateHeadPath τ) - lateHeadPath τ) τ := by
  obtain ⟨⟨h0, h1⟩, hc⟩ := lateHeadPath_spec hτ.le
  have hcont : ContinuousAt lateHeadPath τ :=
    lateHeadPath_continuousOn.continuousAt (Ici_mem_nhds hτ)
  have hpos := (lateDrift_bounds h0 h1).1
  have h := HasDerivAt.of_local_left_inverse hcont (lateClock_hasDeriv h0 h1)
    (inv_ne_zero hpos.ne') (by
      filter_upwards [Ici_mem_nhds hτ] with y hy
      exact (lateHeadPath_spec hy).2)
  rwa [inv_inv] at h

/-- 03.19 (OC10a): the head's held drift along its path is continuous on [0,τ]. -/
theorem lateDrift_continuousOn (τ : ℝ) :
    ContinuousOn (fun s ↦ lateHead (lateHeadPath s) - lateHeadPath s) (Icc 0 τ) := by
  have hY : ContinuousOn lateHeadPath (Icc 0 τ) :=
    lateHeadPath_continuousOn.mono (fun s hs ↦ hs.1)
  have hform : EqOn (fun s ↦ lateHead (lateHeadPath s) - lateHeadPath s)
      (fun s ↦ (2/5) / (7/5 + 6 * lateHeadPath s) - 1/10 - lateHeadPath s) (Icc 0 τ) := by
    intro s hs
    obtain ⟨⟨h0, h1⟩, _⟩ := lateHeadPath_spec hs.1
    simp only [lateHead_eq h0 h1.le]
  refine ContinuousOn.congr ?_ hform
  apply ContinuousOn.sub _ hY
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.div continuousOn_const (continuousOn_const.add (continuousOn_const.mul hY))
  intro s hs
  obtain ⟨⟨h0, _⟩, _⟩ := lateHeadPath_spec hs.1
  exact (by linarith : (0:ℝ) < 7/5 + 6 * lateHeadPath s).ne'

/-- 03.19 (OC10a): the head's path solves its held equation x(τ)=∫₀^τ(a_L(x)-x) from rest. -/
theorem lateHeadPath_integral {τ : ℝ} (hτ : 0 ≤ τ) :
    lateHeadPath τ = ∫ s in (0:ℝ)..τ, (lateHead (lateHeadPath s) - lateHeadPath s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ
    (lateHeadPath_continuousOn.mono (fun s hs ↦ hs.1))
    (fun s hs ↦ (lateHeadPath_hasDeriv hs.1).hasDerivWithinAt)
    ((lateDrift_continuousOn τ).intervalIntegrable_of_Icc hτ), lateHeadPath_zero, sub_zero]

/-- 03.19 (OC10b): the head's activity lies between (1/10)(1-e^{-τ}) and
min{1/10,(13/70)(1-e^{-τ})}. -/
theorem lateHeadPath_bounds {τ : ℝ} (hτ : 0 ≤ τ) :
    (1/10) * (1 - Real.exp (-τ)) ≤ lateHeadPath τ ∧ lateHeadPath τ < 1/10 ∧
      lateHeadPath τ ≤ (13/70) * (1 - Real.exp (-τ)) := by
  obtain ⟨⟨h0, h1⟩, hc⟩ := lateHeadPath_spec hτ
  set y := lateHeadPath τ
  refine ⟨?_, h1, ?_⟩
  · have hlog2 : 0 ≤ Real.log (1 + 30 * y / 13) := Real.log_nonneg (by linarith)
    have hlog1 : Real.log (1 - 10 * y) ≤ -τ := by
      unfold lateClock at hc
      linarith
    have := Real.exp_le_exp.mpr hlog1
    rw [Real.exp_log (by linarith)] at this
    linarith
  · -- g(τ)=(13/70)(e^τ-1)-e^τ y(τ) is nondecreasing from g(0)=0
    set g : ℝ → ℝ := fun t ↦ (13/70) * (Real.exp t - 1) - Real.exp t * lateHeadPath t with hg
    have hmono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuousOn_const.mul
          (Real.continuous_exp.continuousOn.sub continuousOn_const))).sub
          (Real.continuous_exp.continuousOn.mul lateHeadPath_continuousOn)
      · intro t ht
        rw [interior_Ici] at ht
        exact (((Real.hasDerivAt_exp t).sub_const 1).const_mul (13/70) |>.sub
          ((Real.hasDerivAt_exp t).mul
            (lateHeadPath_hasDeriv ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd := (((Real.hasDerivAt_exp t).sub_const 1).const_mul (13/70)).sub
          ((Real.hasDerivAt_exp t).mul (lateHeadPath_hasDeriv ht))
        rw [show deriv g t = _ from hd.deriv]
        obtain ⟨⟨ht0, ht1⟩, _⟩ := lateHeadPath_spec ht.le
        have hb := (lateDrift_bounds ht0 ht1).2
        have he := Real.exp_pos t
        nlinarith
    have h := hmono (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hτ) hτ
    simp only [hg, Real.exp_zero, sub_self, mul_zero, lateHeadPath_zero] at h
    have he := Real.exp_pos τ
    have hinv : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
    have : y ≤ (13/70) * (Real.exp τ - 1) / Real.exp τ := by
      rw [le_div_iff₀ he]; linarith
    calc y ≤ (13/70) * (Real.exp τ - 1) / Real.exp τ := this
      _ = (13/70) * (1 - Real.exp (-τ)) := by
          field_simp
          rw [Real.exp_neg]
          field_simp

/-- 03.19 (OC10a): the follower's target is zero while the head's activity is at most 7/270, and
rises with it from 0 to 1/5 at 1/10. -/
theorem lateFollower_props :
    (∀ x, 0 ≤ x → x ≤ 7/270 → lateFollower x = 0) ∧
    (∀ x y, 0 ≤ x → x ≤ y → lateFollower x ≤ lateFollower y) ∧
    lateFollower (1/10) = 1/5 ∧ (∀ x, 0 ≤ lateFollower x) ∧
    ContinuousAt lateFollower (1/10) := by
  refine ⟨fun x hx hx7 ↦ ?_, fun x y hx hxy ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · rw [lateFollower_eq]
    apply max_eq_right
    have hp : 0 < 7/5 + 6 * x := by linarith
    rw [sub_nonpos, div_le_iff₀ hp]; linarith
  · rw [lateFollower_eq, lateFollower_eq]
    apply max_le_max _ le_rfl
    have hpx : 0 < 7/5 + 6 * x := by linarith
    have hpy : 0 < 7/5 + 6 * y := by linarith
    rw [sub_le_sub_iff_right, div_le_div_iff₀ hpx hpy]; nlinarith
  · rw [lateFollower_eq]; norm_num
  · rw [lateFollower_eq]; exact le_max_right _ _
  · have : lateFollower = fun x ↦ max (6 * x / (7/5 + 6 * x) - 1/10) 0 := funext fun x ↦
      lateFollower_eq
    rw [this]
    apply ContinuousAt.sup _ continuousAt_const
    apply ContinuousAt.sub _ continuousAt_const
    apply ContinuousAt.div (continuousAt_const.mul continuousAt_id)
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    norm_num

/-- 03.19 (OC10b): the head's activity converges to 1/10. -/
theorem lateHeadPath_tendsto : Tendsto lateHeadPath atTop (𝓝 (1/10)) := by
  have hlow : Tendsto (fun τ ↦ (1/10 : ℝ) * (1 - Real.exp (-τ))) atTop (𝓝 (1/10)) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1).const_mul (1/10 : ℝ)
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 0] with τ hτ using (lateHeadPath_bounds hτ).1
  · filter_upwards [eventually_ge_atTop 0] with τ hτ using (lateHeadPath_bounds hτ).2.1.le

/-- 03.19 (OC10a): the follower's held path converges to 1/5, the limit of its target. -/
theorem lateFollowerPath_tendsto :
    Tendsto (heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))) atTop (𝓝 (1/5)) := by
  obtain ⟨_, hmono, h15, hnn, hcont⟩ := lateFollower_props
  set a : ℝ → ℝ := fun s ↦ lateFollower (lateHeadPath s) with ha
  have hupper (s : ℝ) (hs : 0 ≤ s) : a s ≤ 1/5 := by
    rw [← h15]; exact hmono _ _ (lateHeadPath_spec hs).1.1 (lateHeadPath_spec hs).1.2.le
  have hlim : Tendsto a atTop (𝓝 (1/5)) := by
    have := hcont.tendsto.comp lateHeadPath_tendsto
    rwa [h15] at this
  have hcontA : ∀ T, ContinuousOn a (Icc 0 T) := by
    intro T
    have hY : ContinuousOn lateHeadPath (Icc 0 T) :=
      lateHeadPath_continuousOn.mono (fun s hs ↦ hs.1)
    have hF : ContinuousOn lateFollower (Icc 0 (1/10)) := by
      have : EqOn lateFollower (fun x ↦ max (6 * x / (7/5 + 6 * x) - 1/10) 0) (Icc 0 (1/10)) :=
        fun x _ ↦ lateFollower_eq
      refine ContinuousOn.congr ?_ this
      apply ContinuousOn.sup _ continuousOn_const
      apply ContinuousOn.sub _ continuousOn_const
      apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      intro x hx; exact (by linarith [hx.1] : (0:ℝ) < 7/5 + 6 * x).ne'
    exact hF.comp hY (fun s hs ↦ ⟨(lateHeadPath_spec hs.1).1.1, (lateHeadPath_spec hs.1).1.2.le⟩)
  have hk (t : ℝ) : Continuous (fun s ↦ Real.exp (-1 * (t - s))) := by fun_prop
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · -- eventually above any c<1/5
    set ε := (1/5 - c) / 2 with hε
    have hε0 : 0 < ε := by simp only [hε]; linarith
    obtain ⟨T0, hT0⟩ := (eventually_ge_atTop (0:ℝ)).and
      ((tendsto_order.1 hlim).1 (1/5 - ε) (by linarith)) |>.exists_forall_of_atTop
    have hT0' : 0 ≤ T0 := (hT0 T0 le_rfl).1
    have hdecay : Tendsto (fun t ↦ (1/5 - ε) * (1 - Real.exp (-(t - T0)))) atTop (𝓝 (1/5 - ε)) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(t - T0)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-T0) tendsto_id)
      have := ((Real.tendsto_exp_atBot.comp h1).const_sub 1).const_mul (1/5 - ε)
      simpa using this
    filter_upwards [(tendsto_order.1 hdecay).1 c (by linarith), eventually_ge_atTop T0]
      with t ht htT
    refine lt_of_lt_of_le ht ?_
    unfold heldPath
    simp only [mul_zero, zero_add, one_mul]
    have hA : IntervalIntegrable a volume 0 t :=
      (hcontA t).intervalIntegrable_of_Icc (hT0'.trans htT)
    have hI1 : IntervalIntegrable (fun s ↦ Real.exp (-1 * (t - s)) * a s) volume 0 T0 :=
      (hA.mono_set (by
        rw [uIcc_of_le hT0', uIcc_of_le (hT0'.trans htT)]
        exact Icc_subset_Icc le_rfl htT)).continuousOn_mul (hk t).continuousOn
    have hI2 : IntervalIntegrable (fun s ↦ Real.exp (-1 * (t - s)) * a s) volume T0 t :=
      (hA.mono_set (by
        rw [uIcc_of_le htT, uIcc_of_le (hT0'.trans htT)]
        exact Icc_subset_Icc hT0' le_rfl)).continuousOn_mul (hk t).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    rw [← hsplit]
    have hfirst : 0 ≤ ∫ s in (0:ℝ)..T0, Real.exp (-1 * (t - s)) * a s :=
      intervalIntegral.integral_nonneg hT0' (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hnn _))
    have hsecond : ∫ s in T0..t, Real.exp (-1 * (t - s)) * (1/5 - ε) ≤
        ∫ s in T0..t, Real.exp (-1 * (t - s)) * a s := by
      apply intervalIntegral.integral_mono_on htT
        ((by fun_prop : Continuous
          (fun s ↦ Real.exp (-1 * (t - s)) * (1/5 - ε : ℝ))).intervalIntegrable T0 t) hI2
      · intro s hs
        exact mul_le_mul_of_nonneg_left (hT0 s hs.1).2.le (Real.exp_pos _).le
    have hconst : ∫ s in T0..t, Real.exp (-1 * (t - s)) * (1/5 - ε) =
        (1/5 - ε) * (1 - Real.exp (-(t - T0))) := by
      rw [intervalIntegral.integral_mul_const]
      have := exp_decay_integral 1 T0 t
      simp only [one_mul, neg_mul] at this ⊢
      rw [this]; ring
    linarith
  · -- always at most 1/5 < c
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    refine lt_of_le_of_lt ?_ hc
    unfold heldPath
    simp only [mul_zero, zero_add, one_mul]
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-1 * (t - s)) * a s) volume 0 t :=
      ((hcontA t).intervalIntegrable_of_Icc ht).continuousOn_mul (hk t).continuousOn
    have hle : ∫ s in (0:ℝ)..t, Real.exp (-1 * (t - s)) * a s ≤
        ∫ s in (0:ℝ)..t, Real.exp (-1 * (t - s)) * (1/5) :=
      intervalIntegral.integral_mono_on ht hint
        ((by fun_prop : Continuous (fun s ↦ Real.exp (-1 * (t - s)) * (1/5 : ℝ))).intervalIntegrable
          0 t)
        (fun s hs ↦ mul_le_mul_of_nonneg_left (hupper s hs.1) (Real.exp_pos _).le)
    have hconst : ∫ s in (0:ℝ)..t, Real.exp (-1 * (t - s)) * (1/5) =
        (1/5) * (1 - Real.exp (-(t - 0))) := by
      rw [intervalIntegral.integral_mul_const]
      have := exp_decay_integral 1 0 t
      simp only [one_mul, neg_mul] at this ⊢
      rw [this]; ring
    have he := Real.exp_pos (-(t - 0))
    linarith

/-- 03.19 (OC10a)–(OC10b): through L0=log(10/9) the head's activity stays below 7/270, so the
follower's target, and its held activity from rest, stay exactly zero. -/
theorem lateFollowerPath_zero {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.log (10/9)) :
    heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s)) t = 0 := by
  have hzero : ∀ s ∈ uIcc 0 t, Real.exp (-1 * (t - s)) * lateFollower (lateHeadPath s) = 0 := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    have hb := (lateHeadPath_bounds hs.1).2.2
    have he : 9/10 ≤ Real.exp (-s) := by
      have : -Real.log (10/9) ≤ -s := by linarith [hs.2]
      have h2 := Real.exp_le_exp.mpr this
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h2
      norm_num at h2 ⊢; linarith
    have hle : lateHeadPath s ≤ 7/270 := by
      have : (13/70 : ℝ) * (1 - Real.exp (-s)) ≤ 13/700 := by nlinarith
      linarith
    rw [lateFollower_props.1 _ (lateHeadPath_spec hs.1).1.1 hle, mul_zero]
  unfold heldPath
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  ring

/-- 03.19 (OC10a)–(OC10b), the late route: from rest, the head L (constant input 2/5, value 0)
and the follower H (only the learned route W_HL=6, value 1/400), with targets from the complete
pool (σ=1, g=1/10) and scores O=x+U at bar 1/200: the head qualifies first, at its clock time of
1/200, while the follower's activity is still exactly zero; the follower is more valuable and
needs less activity; yet the head converges to 1/10 and the follower's target and activity to
1/5. -/
theorem late_route :
    (∀ τ, 0 ≤ τ → lateHeadPath τ =
      ∫ s in (0:ℝ)..τ, (lateHead (lateHeadPath s) - lateHeadPath s)) ∧
    (∀ τ, 0 ≤ τ → (1/10) * (1 - Real.exp (-τ)) ≤ lateHeadPath τ ∧
      lateHeadPath τ ≤ min (1/10) ((13/70) * (1 - Real.exp (-τ)))) ∧
    (∀ t, 0 ≤ t → t ≤ Real.log (10/9) →
      heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s)) t = 0) ∧
    (0 : ℝ) < 1/400 ∧ (1/200 : ℝ) - 1/400 < 1/200 - 0 ∧
    FirstAt ![lateHeadPath, heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))]
      ![1/200 - 0, 1/200 - 1/400] (lateClock (1/200)) 0 ∧
    Tendsto lateHeadPath atTop (𝓝 (1/10)) ∧
    Tendsto (fun τ ↦ lateFollower (lateHeadPath τ)) atTop (𝓝 (1/5)) ∧
    Tendsto (heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))) atTop (𝓝 (1/5)) := by
  obtain ⟨_, _, h15, _, hcont⟩ := lateFollower_props
  have ht1 : 0 ≤ lateClock (1/200) := by
    have := lateClock_sub_mono le_rfl (by norm_num : (0:ℝ) ≤ 1/200) (by norm_num)
    rw [lateClock_zero] at this; linarith
  have hY1 : lateHeadPath (lateClock (1/200)) = 1/200 := lateHeadPath_clock (by norm_num)
    (by norm_num)
  have hL0 : lateClock (1/200) ≤ Real.log (10/9) := by
    have hL0n : 0 ≤ Real.log (10/9) := Real.log_nonneg (by norm_num)
    obtain ⟨⟨h0, h1⟩, hc⟩ := lateHeadPath_spec hL0n
    have hlow := (lateHeadPath_bounds hL0n).1
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hlow
    have : (1/200 : ℝ) ≤ lateHeadPath (Real.log (10/9)) := by linarith
    have hm := lateClock_sub_mono (by norm_num : (0:ℝ) ≤ 1/200) this h1
    rw [hc] at hm; linarith
  refine ⟨fun τ hτ ↦ lateHeadPath_integral hτ, fun τ hτ ↦ ?_, fun t ht0 ht ↦
    lateFollowerPath_zero ht0 ht, by norm_num, by norm_num, ⟨ht1, ?_, ?_, ?_⟩,
    lateHeadPath_tendsto, ?_, lateFollowerPath_tendsto⟩
  · obtain ⟨hlo, hlt, hup⟩ := lateHeadPath_bounds hτ
    exact ⟨hlo, le_min hlt.le hup⟩
  · change 1/200 - 0 ≤ lateHeadPath (lateClock (1/200))
    rw [hY1]; norm_num
  · intro u hu hut j
    fin_cases j
    · change lateHeadPath u < 1/200 - 0
      by_contra hn
      push Not at hn
      obtain ⟨⟨h0, h1⟩, hc⟩ := lateHeadPath_spec hu
      have hm := lateClock_sub_mono (by norm_num : (0:ℝ) ≤ 1/200) (by linarith) h1
      rw [hc] at hm; linarith
    · change heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s)) u < 1/200 - 1/400
      rw [lateFollowerPath_zero hu (hut.le.trans hL0)]; norm_num
  · intro j _
    exact Fin.zero_le j
  · have := hcont.tendsto.comp lateHeadPath_tendsto
    rwa [h15] at this

/-- For any case of noise. At the constant case this theorem is
`result_03_19_clause_12`. -/
theorem result_03_19_clause_12_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) :
    ((∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![3/20, 2/5] j) 0) ![1/10, 1/5] t 1) ∧
      (3/10 : ℝ) - 1/5 < 3/10 - 1/10) ∧
    (∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2/5, 3/10] j) (![0, 19/100] j)) ![1/10, 1/5] t 1) ∧
    ((3/10 : ℝ) - 1/10 > 1/10 - 0 ∧
      ((3/10 : ℝ) - ((3/10 : ℝ) - 3 * (1/10)) = 3/10) ∧ ((3/10 : ℝ) - ((1/10 : ℝ) - 3 * 0) = 1/5) ∧
      ∃ t, FirstAt (fun j ↦ referenceActivity experiment.data.data.activity.ν
        (![2/5, 3/10] j) 0) ![3/10, 1/5] t 1) ∧
    ((∀ τ, 0 ≤ τ → lateHeadPath τ =
      ∫ s in (0:ℝ)..τ, (lateHead (lateHeadPath s) - lateHeadPath s)) ∧
    (∀ τ, 0 ≤ τ → (1/10) * (1 - Real.exp (-τ)) ≤ lateHeadPath τ ∧
      lateHeadPath τ ≤ min (1/10) ((13/70) * (1 - Real.exp (-τ)))) ∧
    (∀ t, 0 ≤ t → t ≤ Real.log (10/9) →
      heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s)) t = 0) ∧
    (0 : ℝ) < 1/400 ∧ (1/200 : ℝ) - 1/400 < 1/200 - 0 ∧
    FirstAt ![lateHeadPath, heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))]
      ![1/200 - 0, 1/200 - 1/400] (lateClock (1/200)) 0 ∧
    Tendsto lateHeadPath atTop (𝓝 (1/10)) ∧
    Tendsto (fun τ ↦ lateFollower (lateHeadPath τ)) atTop (𝓝 (1/5)) ∧
    Tendsto (heldPath 1 0 (fun s ↦ lateFollower (lateHeadPath s))) atTop (𝓝 (1/5))) := by
  set ν := experiment.data.data.activity.ν with hνdef
  have hν : 0 < ν := experiment.data.data.activity.ν_pos
  have race (a z h : Fin 2 → ℝ) (hs : ∀ j, z j < h j) (hreach : h 1 < a 1)
      (hfrac : (h 0 < a 0 → climbFraction (a 1) (z 1) (h 1) < climbFraction (a 0) (z 0) (h 0))) :
      ∃ t, FirstAt (fun j ↦ referenceActivity ν (a j) (z j)) h t 1 := by
    apply (firstAt_exists_iff_reachableWinner a z h hν hs 1).2
    refine ⟨hreach, fun j hj ↦ ?_, fun j hj he ↦ ?_⟩
    · fin_cases j
      · exact (hfrac hj).le
      · exact le_rfl
    · fin_cases j
      · exact absurd he (ne_of_lt (hfrac hj))
      · exact le_rfl
  refine ⟨⟨?_, by norm_num⟩, ?_, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, ?_⟩
  · exact race _ (fun _ ↦ 0) _ (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
      (fun _ ↦ by norm_num [climbFraction])
  · exact race _ _ _ (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
      (fun _ ↦ by norm_num [climbFraction])
  · exact race _ (fun _ ↦ 0) _ (fun j ↦ by fin_cases j <;> norm_num) (by norm_num)
      (fun _ ↦ by norm_num [climbFraction])
  · exact late_route

/-- 03.19 (OC2): a read's requirement h=inf{x≥0 : O(x)≥ω}, infinite when its qualifying set is
empty. -/
def requirementTop (O : ℝ → ℝ) (ω : ℝ) : WithTop ℝ :=
  if {x | 0 ≤ x ∧ ω ≤ O x}.Nonempty then ((scoreRequirement O ω : ℝ) : WithTop ℝ) else ⊤

/-- 03.19 §2: a read at least another's at every nonnegative activity has a requirement in [0,∞]
at most the other's, an empty qualifying set included. -/
theorem requirementTop_mono {OH Oj : ℝ → ℝ} {ω : ℝ} (hscore : ∀ x, 0 ≤ x → Oj x ≤ OH x) :
    requirementTop OH ω ≤ requirementTop Oj ω := by
  unfold requirementTop
  by_cases hj : {x | 0 ≤ x ∧ ω ≤ Oj x}.Nonempty
  · have hH : {x | 0 ≤ x ∧ ω ≤ OH x}.Nonempty := by
      obtain ⟨x, hx⟩ := hj
      exact ⟨x, hx.1, hx.2.trans (hscore x hx.1)⟩
    rw [ite_eq_left hH, ite_eq_left hj, WithTop.coe_le_coe]
    apply csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ hj
    exact fun x hx ↦ ⟨hx.1, hx.2.trans (hscore x hx.1)⟩
  · rw [ite_eq_right hj]
    exact le_top

/-- 03.19 §2: the drive (u+q)(1+min(|v|,1)) of one scalar value element at one horizon. -/
def signedValueDrive (u q : ℝ) (v : Fin 1 → Unit → ℝ) : ℝ := (u + q) * (1 + min |v 0 ()| 1)

/-- 03.19 §2: the drive (u+q)(1+min(|v|,1)) meets every drive condition of the admission:
Lipschitz on bounded parts of its domain, nonnegative, nondecreasing in input, raised by
attention, nondecreasing in value magnitude, bounded along each value coordinate, and zero at
zero input without attention. -/
theorem signedValueDrive_admissible :
    LipschitzOnBalls (fun z : ℝ × ℝ × (Fin 1 → Unit → ℝ) ↦ signedValueDrive z.1 z.2.1 z.2.2)
      {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} ∧
    (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v, 0 ≤ signedValueDrive u q v) ∧
    (∀ q ∈ ({0,1} : Set ℝ), ∀ v, MonotoneOn (fun u ↦ signedValueDrive u q v) (Ici 0)) ∧
    (∀ u, 0 ≤ u → ∀ v, signedValueDrive u 0 v < signedValueDrive u 1 v) ∧
    (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
      (∀ b t, |v b t| ≤ |w b t|) → signedValueDrive u q v ≤ signedValueDrive u q w) ∧
    (∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v b t,
      ∃ K : ℝ, ∀ r : ℝ,
        |signedValueDrive u q (Function.update v b (Function.update (v b) t r))| ≤ K) ∧
    (∀ v, signedValueDrive 0 0 v = 0) := by
  have hm (v : Fin 1 → Unit → ℝ) : 1 ≤ 1 + min |v 0 ()| 1 ∧ 1 + min |v 0 ()| 1 ≤ 2 :=
    ⟨by linarith [le_min (abs_nonneg (v 0 ())) zero_le_one], by linarith [min_le_right |v 0 ()| 1]⟩
  have hq01 (q : ℝ) (hq : q ∈ ({0,1} : Set ℝ)) : 0 ≤ q := by
    rcases hq with rfl | rfl <;> norm_num
  refine ⟨?_, fun u hu q hq v ↦ ?_, fun q hq v ↦ ?_, fun u hu v ↦ ?_, fun u hu q hq v w hvw ↦ ?_,
    fun u hu q hq v b t ↦ ⟨(u + q) * 2, fun r ↦ ?_⟩, fun v ↦ by simp [signedValueDrive]⟩
  · intro R hR
    refine ⟨⟨2 * R + 4, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ ?_⟩
    have hzb : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.2
    have hu : |z.1| ≤ R := (norm_fst_le z).trans hzb
    have hq : |z.2.1| ≤ R := ((norm_fst_le z.2).trans (norm_snd_le z)).trans hzb
    have hd1 : |z.1 - z'.1| ≤ dist z z' := by
      rw [dist_eq_norm]; exact norm_fst_le (z - z')
    have hd2 : |z.2.1 - z'.2.1| ≤ dist z z' := by
      rw [dist_eq_norm]; exact (norm_fst_le (z - z').2).trans (norm_snd_le (z - z'))
    have hd3 : |z.2.2 0 () - z'.2.2 0 ()| ≤ dist z z' := by
      rw [dist_eq_norm]
      have h1 : ‖(z - z').2.2 0 ()‖ ≤ ‖(z - z').2.2 0‖ := norm_le_pi_norm _ ()
      have h2 : ‖(z - z').2.2 0‖ ≤ ‖(z - z').2.2‖ := norm_le_pi_norm _ 0
      have h3 : ‖(z - z').2.2‖ ≤ ‖(z - z').2‖ := norm_snd_le _
      have h4 : ‖(z - z').2‖ ≤ ‖z - z'‖ := norm_snd_le _
      simpa using h1.trans (h2.trans (h3.trans h4))
    have hmin : |min |z.2.2 0 ()| 1 - min |z'.2.2 0 ()| 1| ≤ |z.2.2 0 () - z'.2.2 0 ()| :=
      (abs_min_sub_min_le_max _ _ _ _).trans (by
        rw [max_le_iff]; exact ⟨abs_abs_sub_abs_le_abs_sub _ _, by simp⟩)
    rw [Real.dist_eq]
    simp only [signedValueDrive]
    have hsplit : (z.1 + z.2.1) * (1 + min |z.2.2 0 ()| 1) -
        (z'.1 + z'.2.1) * (1 + min |z'.2.2 0 ()| 1) =
        (z.1 + z.2.1) * (min |z.2.2 0 ()| 1 - min |z'.2.2 0 ()| 1) +
          ((z.1 - z'.1) + (z.2.1 - z'.2.1)) * (1 + min |z'.2.2 0 ()| 1) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith [(hm z'.2.2).1] : 0 < 1 + min |z'.2.2 0 ()| 1)]
    have h1 : |z.1 + z.2.1| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
    have h2 : |(z.1 - z'.1) + (z.2.1 - z'.2.1)| ≤ 2 * dist z z' :=
      (abs_add_le _ _).trans (by linarith)
    have hdist := dist_nonneg (x := z) (y := z')
    have e1 := mul_le_mul h1 (hmin.trans hd3) (abs_nonneg _) (by linarith)
    have e2 := mul_le_mul h2 (hm z'.2.2).2 (by linarith [(hm z'.2.2).1]) (by linarith)
    change _ ≤ (2 * R + 4) * dist z z'
    nlinarith
  · exact mul_nonneg (by linarith [hq01 q hq]) (by linarith [(hm v).1])
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [(hm v).1])
  · simp only [signedValueDrive]
    nlinarith [(hm v).1]
  · simp only [signedValueDrive]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hq01 q hq])
    have := hvw 0 ()
    linarith [min_le_min_right 1 this]
  · simp only [signedValueDrive]
    rw [abs_mul, abs_of_nonneg (by linarith [hq01 q hq] : 0 ≤ u + q),
      abs_of_pos (by linarith [(hm (Function.update v b (Function.update (v b) t r))).1] :
        (0 : ℝ) < 1 + min |Function.update v b (Function.update (v b) t r) 0 ()| 1)]
    exact mul_le_mul_of_nonneg_left (hm _).2 (by linarith [hq01 q hq])

end
end MindFormal
