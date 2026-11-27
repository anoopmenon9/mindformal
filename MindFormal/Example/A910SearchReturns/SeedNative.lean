import MindFormal.Run.A910SearchReturns.SeedQuery
import MindFormal.Example.A910SearchReturns.CueNative
import MindFormal.Tools.DeterministicBrownianShift.AnisotropicTube
import MindFormal.Tools.DeterministicBrownianShift.PastTube
import MindFormal.Tools.A881AcquiredRoutes.QueryNoise
import MindFormal.Run.A881AcquiredRoutes.QueryProbability
set_option linter.style.header false
set_option linter.style.longLine false

/-! 11.7's seed run on the primitive stochastic data: the cue family's
admitted instance and eight original sources, the empty start, and the
world that presents the cue alone (never the thought) before 200 and from
218. The seed event is a translated original-source tube on [0,200]: the
thought's own activity source follows the drive (3/4)t, every other source
stays near zero. Its price is the R9 product, paid in full energy; the later
read pays only the original future increments on [200,224]. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory ProbabilityTheory MindFormal.CompanionNoisePilot
open MindFormal.A908NativePairs MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal

theorem seedSched_measurable : Measurable seedSched := by
  apply measurable_pi_iff.mpr
  intro i
  unfold seedSched
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The seed world on D's instance, noise, start, reads and clocks. -/
def seedRun (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) :
    PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8) :=
  { D with
    world := fun t _ _ ↦ seedSched t
    causal := {
      joint := seedSched_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)
      history_progressive := fun _ ↦ seedSched_measurable.comp
        (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst.fst))
      common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
        ⟨1, zero_le_one, fun t _ ↦ by
          refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
          have hb := seedSched_bounds t i
          change ‖seedSched t i‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2⟩ }
    nonnegative := fun _ _ _ t _ i ↦ (seedSched_bounds t i).1 }

/-- The thought's activity source carries slope 3/(4ε₅) in Brownian units; the others none. -/
def seedSlope (ε : Fin 8 → ℝ) (j : Fin 8) : ℝ := if j = 5 then 3 / 4 / ε 5 else 0

def seedControl (ε : Fin 8 → ℝ) (j : Fin 8) (t : ℝ) : ℝ := seedSlope ε j * t

/-- The drive in activity units: (3/4)t on the thought's activity source, zero elsewhere. -/
def seedDrive (j : Fin 8) (t : ℝ) : ℝ := if j = 5 then 3 / 4 * t else 0

/-- The R9 seed price on [0,200] with radius 10⁻⁷ in every activity, relation and value. -/
def rawSeedPrice (ε : Fin 8 → ℝ) : ℝ :=
  (∏ j, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell 200 (1 / 10 ^ 7 / ε j))) ^ 2 *
    Real.exp (-(∫ s in Ioc (0 : ℝ) 200, ∑ j, (deriv (seedControl ε j) s) ^ 2))

/-- The later read's bill: the original future increments on [200,224]. -/
def seedReadFailure (ε : Fin 8 → ℝ) : ℝ :=
  min 1 (A881AcquiredRoutes.queryNoiseBill (24 : ℝ≥0) ε (fun _ ↦ 1 / 10 ^ 7))

theorem seedControl_scaled {ε : Fin 8 → ℝ} (hε : ∀ j, 0 < ε j) (j : Fin 8) (t : ℝ) :
    ε j * seedControl ε j t = seedDrive j t := by
  unfold seedControl seedSlope seedDrive
  split_ifs with h
  · subst h
    have := (hε 5).ne'
    field_simp
  · ring

/-- Only the thought's activity coordinate draws on source 5. -/
theorem seedK_source (c : CoordinateIndex (Fin 2) 1 Unit Unit) (t : ℝ) :
    (∀ j, respSource c = some j → seedK t c = seedDrive j (min t 200)) ∧
      (respSource c = none → seedK t c = 0) := by
  rcases c with ⟨a, b⟩ | a | ⟨a, k, u⟩ | ⟨a, l⟩
  · refine ⟨fun j hj ↦ ?_, fun h ↦ by simp [respSource] at h⟩
    simp only [respSource, Option.some.injEq] at hj
    subst hj
    have h5 : (⟨2 * a.val + b.val, by omega⟩ : Fin 8) ≠ 5 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [seedK, seedDrive, h5]
  · refine ⟨fun j hj ↦ ?_, fun h ↦ by simp [respSource] at h⟩
    simp only [respSource, Option.some.injEq] at hj
    subst hj
    fin_cases a
    · have h5 : (⟨4 + 0, by omega⟩ : Fin 8) ≠ 5 := by decide
      simp [seedK, seedDrive]
    · simp [seedK, seedDrive]
  · refine ⟨fun j hj ↦ ?_, fun h ↦ by simp [respSource] at h⟩
    simp only [respSource, Option.some.injEq] at hj
    subst hj
    have h5 : (⟨6 + a.val, by omega⟩ : Fin 8) ≠ 5 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [seedK, seedDrive, h5]
  · exact ⟨fun j hj ↦ by simp [respSource] at hj, fun _ ↦ by simp [seedK]⟩

variable {D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)} {ε : Fin 8 → ℝ}

theorem seedRun_driver {ω : Ω} (hg : (seedRun D).Good ω) (t : ℝ≥0) :
    ((seedRun D).globalData ω).driver t = D.driver.path t ω := by
  simp only [PhysicalNoiseData.globalData, hg, dite_true, ContinuousMap.coe_mk]
  rfl

theorem CueProtocol.seed_setup (P : CueProtocol D ε) {ω : Ω} (hg : (seedRun D).Good ω) :
    SeedSetup ((seedRun D).globalData ω) := by
  classical
  refine ⟨P.data, ?_, P.reads, ?_⟩
  · intro t ht
    change (if (seedRun D).Good ω then seedSched (max t 0) else 0) = seedSched t
    rw [max_eq_left ht]; simp only [hg, ite_true]
  · rw [physicalGlobal_state_zero]
    change (D.start ω).val = 0
    rw [P.start ω]; rfl

theorem CueProtocol.seed_complete_run (P : CueProtocol D ε) : (seedRun D).EvaluatedCompleteRun := by
  apply physicalBrownian_evaluatedCompleteRun
  change ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt D.data.presence
    (presenceDifferential D.data r) {r | 0 ≤ r} r
  rw [P.data]
  intro r _
  simpa [cueData, presenceDifferential] using (hasFDerivAt_apply () r).hasFDerivWithinAt

/-- The driver of the seed run is the loaded original source of each coordinate. -/
theorem CueProtocol.seed_driver_eq (P : CueProtocol D ε) {ω : Ω} (hg : (seedRun D).Good ω)
    (t : ℝ≥0) (c : CoordinateIndex (Fin 2) 1 Unit Unit) :
    ((seedRun D).globalData ω).driver t c =
      match respSource c with
      | some j => ε j * D.noise.brownian j t ω
      | none => 0 := by
  classical
  rw [seedRun_driver hg]
  change constantLoading D.noise.matrix D.noise.brownian t ω c = _
  rw [P.matrix]
  unfold constantLoading respMatrix
  cases hs : respSource c with
  | none => simp
  | some k =>
    simp only [Option.some.injEq]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
    simp

/-- On the past tube the seed run's innovations stay within b of their drive through 200. -/
theorem CueProtocol.seed_past_noise (P : CueProtocol D ε) {ω : Ω} (hg : (seedRun D).Good ω)
    {b : ℝ} (hb : 0 ≤ b)
    (hpast : ∀ j, ∀ t ≤ (200 : ℝ≥0), |ε j * D.noise.brownian j t ω - seedDrive j t| ≤ b) :
    SeedNoise ((seedRun D).globalData ω) 200 b := by
  intro t ht c
  have hle : t.toNNReal ≤ (200 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2)
  have hs := seedK_source c t
  rw [P.seed_driver_eq hg]
  cases hc : respSource c with
  | none => simp [hs.2 hc, hb]
  | some j =>
    simp only
    rw [hs.1 j hc, min_eq_left ht.2]
    have := hpast j t.toNNReal hle
    rwa [Real.coe_toNNReal t ht.1] at this

/-- With the later increments within b, the innovations stay within 2b of their drive through 224. -/
theorem CueProtocol.seed_full_noise (P : CueProtocol D ε) {ω : Ω} (hg : (seedRun D).Good ω)
    {b : ℝ} (hb : 0 ≤ b)
    (hpast : ∀ j, ∀ t ≤ (200 : ℝ≥0), |ε j * D.noise.brownian j t ω - seedDrive j t| ≤ b)
    (hfut : ∀ j, ∀ t ≤ (24 : ℝ≥0),
      |ε j * (D.noise.brownian j (200 + t) ω - D.noise.brownian j 200 ω)| ≤ b) :
    SeedNoise ((seedRun D).globalData ω) 224 (2 * b) := by
  intro t ht c
  rcases le_total t 200 with h | h
  · have := P.seed_past_noise hg hb hpast t ⟨ht.1, h⟩ c
    linarith
  · have hs := seedK_source c t
    rw [P.seed_driver_eq hg]
    have ht' : t.toNNReal = 200 + (t - 200).toNNReal := by
      ext; simp [Real.coe_toNNReal t ht.1, Real.coe_toNNReal (t - 200) (by linarith)]
    have hle : (t - 200).toNNReal ≤ (24 : ℝ≥0) :=
      Real.toNNReal_le_iff_le_coe.mpr (by simp; linarith [ht.2])
    cases hc : respSource c with
    | none => simp [hs.2 hc]; linarith
    | some j =>
      simp only
      rw [hs.1 j hc, min_eq_right h, ht']
      have h1 := hfut j _ hle
      have h2 := hpast j 200 le_rfl
      have e : ε j * D.noise.brownian j (200 + (t - 200).toNNReal) ω - seedDrive j 200 =
          ε j * (D.noise.brownian j (200 + (t - 200).toNNReal) ω - D.noise.brownian j 200 ω) +
            (ε j * D.noise.brownian j 200 ω - seedDrive j ((200 : ℝ≥0) : ℝ)) := by
        push_cast; ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)

theorem seedControl_deriv (ε : Fin 8 → ℝ) (j : Fin 8) :
    deriv (seedControl ε j) = fun _ ↦ seedSlope ε j := by
  funext x
  unfold seedControl
  rw [deriv_const_mul_field']
  simp

/-- The R9 price is positive and bounds the strict translated tube on [0,200]. -/
theorem CueProtocol.seed_price (P : CueProtocol D ε) [IsProbabilityMeasure D.μ] :
    0 < rawSeedPrice ε ∧ rawSeedPrice ε ≤ D.μ.real {ω | ∀ j, ∀ t ≤ (200 : ℝ≥0),
      |D.noise.brownian j t ω - seedControl ε j (t : ℝ)| < 1 / 10 ^ 7 / ε j} := by
  have hac (j : Fin 8) : AbsolutelyContinuousOnInterval (seedControl ε j) 0 ((200 : ℝ≥0) : ℝ) := by
    have h : ContDiff ℝ 1 (seedControl ε j) := by unfold seedControl; fun_prop
    exact h.contDiffOn.absolutelyContinuousOnInterval
  have h₀ (j : Fin 8) : seedControl ε j 0 = 0 := by simp [seedControl]
  have hc (j : Fin 8) : MemLp (deriv (seedControl ε j)) 2
      (volume.restrict (Ioc (0 : ℝ) ((200 : ℝ≥0) : ℝ))) := by
    rw [seedControl_deriv]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) ((200 : ℝ≥0) : ℝ))) := by
      constructor; simp
    exact memLp_const _
  have h := absolutelyContinuous_anisotropic_lower_bound P.sources (H := (200 : ℝ≥0))
    (by norm_num) (seedControl ε) hac h₀ hc (fun j ↦ 1 / 10 ^ 7 / ε j)
    (fun j ↦ div_pos (by norm_num) (P.ε_pos j))
  simpa [rawSeedPrice] using h

/-- The later read's failure is below one. -/
theorem CueProtocol.read_failure_lt (P : CueProtocol D ε) : seedReadFailure ε < 1 := by
  have hbill : A881AcquiredRoutes.queryNoiseBill (24 : ℝ≥0) ε (fun _ ↦ 1 / 10 ^ 7) ≤
      16 * Real.exp (-(1 / 10 ^ 7 : ℝ) ^ 2 / (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * 24)) := by
    unfold A881AcquiredRoutes.queryNoiseBill
    calc
      _ ≤ ∑ _j : Fin 8, 2 * Real.exp (-(1 / 10 ^ 7 : ℝ) ^ 2 / (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * 24)) := by
        apply Finset.sum_le_sum
        intro j _
        have := A881AcquiredRoutes.gaussian_tail_loading_mono (H := 24) (s := ε j)
          (S := 1 / 10 ^ 10) (b := 1 / 10 ^ 7) (by norm_num) (P.ε_pos j) (P.ε_le j)
        simpa using this
      _ = _ := by simp; ring
  have hsmall : 16 * Real.exp (-(1 / 10 ^ 7 : ℝ) ^ 2 / (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * 24)) < 1 := by
    have h : -(1 / 10 ^ 7 : ℝ) ^ 2 / (2 * (1 / 10 ^ 10 : ℝ) ^ 2 * 24) ≤ -5 := by norm_num
    have he := Real.exp_le_exp.mpr h
    have h5 : Real.exp (-5) < 1 / 20 := by
      have := exp_neg_three_lt
      have h2 : Real.exp (-5) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    linarith
  exact (min_le_right _ _).trans_lt (hbill.trans_lt hsmall)

/-- 11.7's seed run on the original sources: the seed event (the thought's own innovation
follows the drive on [0,200]) has the R9 price and on it the raw crossing and the writing
hold; the event that also has the later increments within 10⁻⁷ has the separate price
p(1-q), and on it the crossing does not persist and the cue later recruits the thought. -/
theorem seed_native (D : PhysicalBrownianData Ω 2 1 Unit Unit (Fin 8)) [IsProbabilityMeasure D.μ]
    {ε : Fin 8 → ℝ} (P : CueProtocol D ε) :
    (seedRun D).EvaluatedCompleteRun ∧ 0 < rawSeedPrice ε ∧ seedReadFailure ε < 1 ∧
    ∃ Eseed E : Set Ω, MeasurableSet Eseed ∧ MeasurableSet E ∧ E ⊆ Eseed ∧
      rawSeedPrice ε ≤ D.μ.real Eseed ∧
      rawSeedPrice ε * (1 - seedReadFailure ε) ≤ D.μ.real E ∧
      (∀ ω ∈ Eseed,
        (∀ t, ((seedRun D).globalData ω).driver t = D.driver.path t ω) ∧
        ((seedRun D).globalData ω).state 0 = 0 ∧
        (∀ t, 0 ≤ t → ((seedRun D).globalData ω).input t = seedSched t) ∧
        (∀ t ∈ Icc (0 : ℝ) 200, ((seedRun D).globalData ω).pulse t = 0) ∧
        (∀ t ∈ Icc (3 : ℝ) 200, 71 / 100 ≤ mindActivity (((seedRun D).globalData ω).state t) 1 ∧
          ((seedRun D).globalData ω).target 1 t ≤ 1 / 100) ∧
        (∀ j, 53 / 100000 ≤ mindRelation (((seedRun D).globalData ω).state 200) 1 j)) ∧
      (∀ ω ∈ E,
        (∀ t ∈ Icc (0 : ℝ) 224, ((seedRun D).globalData ω).pulse t = 0) ∧
        (∀ t ∈ Icc (200 : ℝ) 224, ∀ j,
          53 / 100000 ≤ mindRelation (((seedRun D).globalData ω).state t) 1 j) ∧
        (∀ i, mindActivity (((seedRun D).globalData ω).state 218) i < 1 / 20000) ∧
        1 / 16000 ≤ mindActivity (((seedRun D).globalData ω).state 224) 1) := by
  classical
  set b : ℝ := 1 / 10 ^ 7 with hbdef
  have hb0 : (0 : ℝ) ≤ b := by norm_num [hbdef]
  obtain ⟨hp0, hp⟩ := P.seed_price
  -- the past grid
  let A := pastShiftedGrid D.noise.brownian 200 ε seedDrive b
  have hA : MeasurableSet[D.filtration 200] A :=
    pastShiftedGrid_measurable P.sources 200 ε seedDrive b
  have hAm : MeasurableSet A := (D.filtration.le 200) _ hA
  have hTA : {ω | ∀ j, ∀ t ≤ (200 : ℝ≥0),
      |D.noise.brownian j t ω - seedControl ε j (t : ℝ)| < 1 / 10 ^ 7 / ε j} ⊆ A := by
    intro ω hω
    apply strictTube_pastShiftedGrid
    intro j t ht
    have h := hω j t ht
    rw [← seedControl_scaled P.ε_pos j]
    rw [show ε j * D.noise.brownian j t ω - ε j * seedControl ε j t =
      ε j * (D.noise.brownian j t ω - seedControl ε j t) by ring, abs_mul,
      abs_of_pos (P.ε_pos j)]
    have := mul_lt_mul_of_pos_left h (P.ε_pos j)
    rwa [mul_div_cancel₀ _ (P.ε_pos j).ne'] at this
  have hpA : rawSeedPrice ε ≤ D.μ.real A := hp.trans (measureReal_mono hTA)
  -- the future increments
  let Fut := {ω | ∀ j, ∀ t ≤ (24 : ℝ≥0),
    |ε j * (D.noise.brownian j (200 + t) ω - D.noise.brownian j 200 ω)| ≤ b}
  have hfut := A881AcquiredRoutes.future_query_noise P.sources 200 24 (by norm_num) ε
    (fun _ ↦ b) P.ε_pos (fun _ ↦ by norm_num [hbdef]) A hA
  let path : Ω → Fin 8 → ℝ≥0 → ℝ := fun ω j t ↦
    ε j * (D.noise.brownian j (200 + t) ω - D.noise.brownian j 200 ω)
  have hpath : Measurable path := by
    apply Measurable.of_eval; intro j
    apply Measurable.of_eval; intro t
    exact ((P.sources.measurable j _).sub (P.sources.measurable j _)).const_mul _
  let FG := path ⁻¹' rationalTube (J := Fin 8) 24 1 b
  have hFGm : MeasurableSet FG := (measurableSet_rationalTube 24 1 b).preimage hpath
  have hFutFG : Fut ⊆ FG := by
    intro ω hω j q hq0 hqH
    have hle : Real.toNNReal (q : ℝ) ≤ (24 : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr (by simpa using hqH)
    simpa [path] using hω j _ hle
  -- the common full-measure event
  let Q : Ω → Prop := fun ω ↦ (seedRun D).Good ω ∧
    (∀ j t, continuousSource P.sources j t ω = D.noise.brownian j t ω) ∧
    (ω ∈ A → ∀ j, ∀ t ≤ (200 : ℝ≥0), |ε j * D.noise.brownian j t ω - seedDrive j (t : ℝ)| ≤ b)
  have hQ : ∀ᵐ ω ∂D.μ, Q ω := by
    filter_upwards [physicalBrownian_good_ae (seedRun D), common_source_version P.sources,
      pastShiftedGrid_allTime_ae P.sources 200 ε seedDrive (fun j ↦ by
        unfold seedDrive; split_ifs <;> fun_prop) b] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let M := (toMeasurable D.μ {ω | ¬ Q ω})ᶜ
  have hMm : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have hMc : D.μ Mᶜ = 0 := by
    simp only [M, compl_compl, measure_toMeasurable]
    exact ae_iff.mp hQ
  have hMQ (ω : Ω) (h : ω ∈ M) : Q ω := by
    by_contra hn
    exact h (subset_toMeasurable D.μ {ω | ¬ Q ω} hn)
  have hconull (X : Set Ω) : D.μ.real X ≤ D.μ.real (X ∩ M) := by
    have hsub : X ⊆ (X ∩ M) ∪ Mᶜ := by
      intro ω hω
      by_cases h : ω ∈ M
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    have h1 := measureReal_mono hsub (μ := D.μ)
    have h2 := measureReal_union_le (μ := D.μ) (X ∩ M) Mᶜ
    have h3 : D.μ.real Mᶜ = 0 := by simp [Measure.real, hMc]
    linarith
  refine ⟨P.seed_complete_run, hp0, P.read_failure_lt, A ∩ M, A ∩ FG ∩ M, hAm.inter hMm,
    (hAm.inter hFGm).inter hMm, fun ω h ↦ ⟨h.1.1, h.2⟩, hpA.trans (hconull A), ?_, ?_, ?_⟩
  · -- the separate price p(1-q)
    have h1 : D.μ.real A * (1 - seedReadFailure ε) ≤ D.μ.real (A ∩ Fut) := hfut
    have h2 : D.μ.real (A ∩ Fut) ≤ D.μ.real (A ∩ FG) :=
      measureReal_mono (inter_subset_inter_right _ hFutFG)
    have hq : 0 ≤ 1 - seedReadFailure ε := by linarith [P.read_failure_lt]
    calc
      _ ≤ D.μ.real A * (1 - seedReadFailure ε) := mul_le_mul_of_nonneg_right hpA hq
      _ ≤ _ := h1.trans (h2.trans (hconull _))
  · -- on the seed event: crossing and writing
    intro ω hω
    obtain ⟨hg, -, hpast⟩ := hMQ ω hω.2
    have hpast' := hpast hω.1
    have S := P.seed_setup hg
    have hn := P.seed_past_noise hg hb0 hpast'
    have hb : b ≤ 2 / 10 ^ 7 := by norm_num [hbdef]
    have hH : (200 : ℝ) ∈ Icc (200 : ℝ) 224 := ⟨le_rfl, by norm_num⟩
    refine ⟨fun t ↦ seedRun_driver hg t, S.start, S.input, fun t ht ↦ (S.at hn hb hH ht).2.2.1,
      fun t ht ↦ ⟨S.thought_seeded hn hb hH ht, S.thought_target_small hn hb hH
        ⟨by linarith [ht.1], ht.2⟩⟩, fun j ↦ S.thought_links hn hb hH j ⟨le_rfl, le_rfl⟩⟩
  · -- on the later event: clearing and recruitment
    intro ω hω
    obtain ⟨hg, hcont, hpast⟩ := hMQ ω hω.2
    have hpast' := hpast hω.1.1
    have hfg : ∀ j, ∀ t ≤ (24 : ℝ≥0),
        |ε j * (D.noise.brownian j (200 + t) ω - D.noise.brownian j 200 ω)| ≤ b := by
      have hc (j : Fin 8) : Continuous (path ω j) := by
        have h := continuousSource_continuous P.sources j ω
        have e : path ω j = fun t ↦ ε j * (continuousSource P.sources j (200 + t) ω -
            continuousSource P.sources j 200 ω) := by
          funext t; simp only [path, hcont]
        rw [e]
        exact continuous_const.mul ((h.comp (continuous_const.add continuous_id)).sub
          continuous_const)
      have := rationalTube_allTime hc hω.1.2
      intro j t ht
      simpa [path] using this j t ht
    have S := P.seed_setup hg
    have hn := P.seed_full_noise hg hb0 hpast' hfg
    have hb : 2 * b ≤ 2 / 10 ^ 7 := by norm_num [hbdef]
    have hH : (224 : ℝ) ∈ Icc (200 : ℝ) 224 := ⟨by norm_num, le_rfl⟩
    refine ⟨fun t ht ↦ (S.at hn hb hH ht).2.2.1, fun t ht j ↦ S.thought_links hn hb hH j ht,
      fun i ↦ ?_, S.recruited hn hb⟩
    have := S.cleared hn hb i
    linarith

end
end MindFormal.A910SearchReturns
