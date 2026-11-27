/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Spaces of laws over a Polish space are Polish and standard Borel. A Cauchy sequence of laws in
the Lévy–Prokhorov distance is tight, so by Prokhorov's theorem it has a convergent subsequence and
the distance is complete. The weak topology is the one induced by countably many integrals of
thickened indicators of finite unions of rational balls, which gives a countable base and makes
every weakly open set measurable for the usual measurable structure on laws; conversely the mass of
each Borel set is a Borel function of the law. Together: the space of laws is Polish and its usual
measurable structure is the Borel one of the weak topology. -/

namespace MindFormal.A961NativeCoding
noncomputable section
open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

section Complete

variable {Ω : Type*} [MetricSpace Ω] [CompleteSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

/-- The radius used at level `k` of the tightness construction. -/
def tightRadius (ε : ℝ) (k : ℕ) : ℝ := ε * (1 / 2) ^ (k + 2)

theorem tightRadius_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 < tightRadius ε k := by
  unfold tightRadius; positivity

theorem tsum_two_tightRadius {ε : ℝ} (hε : 0 < ε) :
    ∑' k, ENNReal.ofReal (2 * tightRadius ε k) = ENNReal.ofReal ε := by
  have hsum : HasSum (fun k : ℕ ↦ 2 * tightRadius ε k) ε := by
    have h := (hasSum_geometric_two).mul_left (ε / 2)
    convert h using 1
    · funext k; unfold tightRadius; rw [pow_succ, pow_succ]; ring
    · ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by have := tightRadius_pos hε k; positivity)
    hsum.summable, hsum.tsum_eq]

/-- At one level: a compact set whose `δ`-thickening carries mass at least `1 - 2δ` under every law
of a Lévy–Prokhorov Cauchy sequence. -/
theorem exists_compact_thickening {P : ℕ → ProbabilityMeasure Ω}
    (hP : CauchySeq fun n ↦ LevyProkhorov.ofMeasure (P n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Set Ω, IsCompact C ∧
      ∀ n, (P n : Measure Ω) (thickening δ C)ᶜ ≤ ENNReal.ofReal (2 * δ) := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hP δ hδ
  have hone : ∀ m, ∃ K : Set Ω, IsCompact K ∧ (P m : Measure Ω) Kᶜ ≤ ENNReal.ofReal δ := by
    intro m
    have ht : IsTightMeasureSet {(P m : Measure Ω)} := isTightMeasureSet_singleton
    obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    exact ⟨K, hK, hKm _ rfl⟩
  choose K hK hKm using hone
  refine ⟨⋃ m ∈ Iic N, K m, (finite_Iic N).isCompact_biUnion fun m _ ↦ hK m, fun n ↦ ?_⟩
  set C := ⋃ m ∈ Iic N, K m
  have hCc : IsClosed C := ((finite_Iic N).isCompact_biUnion fun m _ ↦ hK m).isClosed
  have hsmall : ∀ m ≤ N, (P m : Measure Ω) Cᶜ ≤ ENNReal.ofReal δ := fun m hm ↦
    (measure_mono (compl_subset_compl.mpr (subset_biUnion_of_mem (u := K) (mem_Iic.mpr hm)))).trans
      (hKm m)
  have hδ2 : ENNReal.ofReal δ ≤ ENNReal.ofReal (2 * δ) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_or_gt N n with hn | hn
  · have hd : edist (LevyProkhorov.ofMeasure (P N)) (LevyProkhorov.ofMeasure (P n)) <
        ENNReal.ofReal δ := by
      rw [edist_lt_ofReal, dist_comm]; exact hN n hn
    have hle := left_measure_le_of_levyProkhorovEDist_lt (μ := (P N : Measure Ω))
      (ν := (P n : Measure Ω)) hd hCc.measurableSet
    rw [ENNReal.toReal_ofReal hδ.le] at hle
    have hopen : MeasurableSet (thickening δ C) := isOpen_thickening.measurableSet
    rw [prob_compl_eq_one_sub hopen, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = (P N : Measure Ω) C + (P N : Measure Ω) Cᶜ := by
          rw [measure_add_measure_compl hCc.measurableSet, measure_univ]
      _ ≤ ((P n : Measure Ω) (thickening δ C) + ENNReal.ofReal δ) + ENNReal.ofReal δ :=
          add_le_add hle (hsmall N le_rfl)
      _ = ENNReal.ofReal (2 * δ) + (P n : Measure Ω) (thickening δ C) := by
          rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le]; ring
  · exact (measure_mono (compl_subset_compl.mpr (self_subset_thickening hδ C))).trans
      ((hsmall n hn.le).trans hδ2)

/-- **A Lévy–Prokhorov Cauchy sequence of laws on a complete separable metric space is tight.** -/
theorem tight_of_cauchySeq {P : ℕ → ProbabilityMeasure Ω}
    (hP : CauchySeq fun n ↦ LevyProkhorov.ofMeasure (P n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set Ω, IsCompact K ∧ ∀ n, (P n : Measure Ω) Kᶜ ≤ ENNReal.ofReal ε := by
  have hlev : ∀ k, ∃ C : Set Ω, IsCompact C ∧ ∀ n,
      (P n : Measure Ω) (thickening (tightRadius ε k) C)ᶜ ≤
        ENNReal.ofReal (2 * tightRadius ε k) :=
    fun k ↦ exists_compact_thickening hP (tightRadius_pos hε k)
  choose C hC hCm using hlev
  set T := ⋂ k, thickening (tightRadius ε k) (C k)
  have htb : TotallyBounded T := by
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨k, hk⟩ : ∃ k, 2 * tightRadius ε k < r := by
      have h0 : Tendsto (fun k ↦ 2 * tightRadius ε k) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).comp (tendsto_add_atTop_nat 2)
        simpa [tightRadius, Function.comp_def, mul_assoc] using
          (this.const_mul ε).const_mul 2
      exact (h0.eventually (gt_mem_nhds hr)).exists
    obtain ⟨t, -, ht, hcov⟩ := (hC k).finite_cover_balls (tightRadius_pos hε k)
    refine ⟨t, ht, fun y hy ↦ ?_⟩
    have hyk : y ∈ thickening (tightRadius ε k) (C k) := mem_iInter.mp hy k
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hyk
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    rw [mem_ball] at hzx ⊢
    calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < tightRadius ε k + tightRadius ε k := add_lt_add hyz hzx
      _ = 2 * tightRadius ε k := by ring
      _ < r := hk
  refine ⟨closure T, htb.closure.isCompact_of_isClosed isClosed_closure, fun n ↦ ?_⟩
  calc (P n : Measure Ω) (closure T)ᶜ ≤ (P n : Measure Ω) Tᶜ :=
        measure_mono (compl_subset_compl.mpr subset_closure)
    _ = (P n : Measure Ω) (⋃ k, (thickening (tightRadius ε k) (C k))ᶜ) := by
        rw [compl_iInter]
    _ ≤ ∑' k, (P n : Measure Ω) (thickening (tightRadius ε k) (C k))ᶜ := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (2 * tightRadius ε k) := ENNReal.tsum_le_tsum fun k ↦ hCm k n
    _ = ENNReal.ofReal ε := tsum_two_tightRadius hε

/-- **The Lévy–Prokhorov distance on laws over a complete separable metric space is complete.** -/
instance completeSpace_levyProkhorov :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure Ω)) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  set P : ℕ → ProbabilityMeasure Ω := fun n ↦ (u n).toMeasure
  have hu' : CauchySeq fun n ↦ LevyProkhorov.ofMeasure (P n) := hu
  have htight : IsTightMeasureSet {x | ∃ μ ∈ range P, (μ : Measure Ω) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    obtain ⟨K, hK, hKm⟩ := tight_of_cauchySeq hu' (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    simpa [ENNReal.ofReal_toReal hεt] using hKm n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := P) fun n ↦ subset_closure (mem_range_self n)
  refine ⟨LevyProkhorov.ofMeasure a, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto a).comp hlim

end Complete

section Code

variable (X : Type*) [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- A countable dense set of centres. -/
def centres : Set X := (exists_countable_dense X).choose

theorem centres_countable : (centres X).Countable := (exists_countable_dense X).choose_spec.1

theorem centres_dense : Dense (centres X) := (exists_countable_dense X).choose_spec.2

/-- A rational ball: a centre and the radius `1/(j+1)`. -/
abbrev BallIndex := ↥(centres X) × ℕ

instance : Countable (BallIndex X) := by
  have := (centres_countable X).to_subtype; infer_instance

/-- The ball named by an index. -/
def ballOf (p : BallIndex X) : Set X := ball (p.1 : X) (1 / (p.2 + 1))

/-- A test: a finite union of rational balls and a thickening level. -/
abbrev TestIndex := Finset (BallIndex X) × ℕ

/-- The finite union of balls named by a finite set of indices. -/
def unionOf (T : Finset (BallIndex X)) : Set X := ⋃ p ∈ T, ballOf X p

theorem isOpen_unionOf (T : Finset (BallIndex X)) : IsOpen (unionOf X T) :=
  isOpen_biUnion fun _ _ ↦ isOpen_ball

theorem level_pos (m : ℕ) : (0 : ℝ) < 1 / (m + 1) := by positivity

/-- The test function: the thickened indicator of the complement of a finite union of balls. -/
def testFun (k : TestIndex X) : X →ᵇ ℝ≥0 :=
  thickenedIndicator (level_pos k.2) (unionOf X k.1)ᶜ

/-- **The law's code**: its integrals of the countably many test functions. -/
def lawCode (P : ProbabilityMeasure X) : TestIndex X → ℝ≥0∞ :=
  fun k ↦ ∫⁻ x, (testFun X k x : ℝ≥0∞) ∂(P : Measure X)

theorem continuous_lawCode : Continuous (lawCode X) :=
  continuous_pi fun k ↦
    ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (testFun X k)

theorem measurable_lawCode : Measurable (lawCode X) :=
  measurable_pi_iff.mpr fun k ↦ (Measure.measurable_lintegral
    (measurable_coe_nnreal_ennreal.comp (testFun X k).continuous.measurable)).comp
    measurable_subtype_coe

/-- The rational balls contain arbitrarily small neighbourhoods of every point. -/
theorem balls_small (u : Set X) (hu : IsOpen u) (x : X) (hx : x ∈ u) :
    ∃ s ∈ range (ballOf X), s ∈ 𝓝 x ∧ s ⊆ u := by
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.mp hu x hx
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : (0 : ℝ) < 1 / (j + 1) := level_pos j
  obtain ⟨c, hc, hcx⟩ := (centres_dense X).exists_dist_lt x hr
  refine ⟨ballOf X (⟨c, hc⟩, j), ⟨_, rfl⟩, isOpen_ball.mem_nhds ?_, fun y hy ↦ hεu ?_⟩
  · change x ∈ ball c (1 / (j + 1))
    exact hcx
  · have hy' : dist y c < 1 / (j + 1) := hy
    rw [mem_ball]
    calc dist y x ≤ dist y c + dist c x := dist_triangle y c x
      _ < 1 / (j + 1) + 1 / (j + 1) := add_lt_add hy' (by rwa [dist_comm])
      _ < ε / 2 + ε / 2 := add_lt_add hj hj
      _ = ε := by ring

/-- From inside, an open set's mass is approached by finite unions of rational balls. -/
theorem exists_union_lt (P : ProbabilityMeasure X) {G : Set X} (hG : IsOpen G) {r : ℝ≥0}
    (hr : r < P G) : ∃ T : Finset (BallIndex X), r < P (unionOf X T) ∧ unionOf X T ⊆ G := by
  classical
  obtain ⟨T, hTS, hTr, hTG⟩ :=
    P.exists_lt_measure_biUnion_of_isOpen (balls_small X) hG hr
  have hsub : (T : Set (Set X)) ⊆ ballOf X '' univ := fun t ht ↦ by
    obtain ⟨p, hp⟩ := hTS t ht; exact ⟨p, mem_univ _, hp⟩
  obtain ⟨T', -, hT'⟩ := Finset.subset_set_image_iff.mp hsub
  have heq : (⋃ t ∈ T, t) = unionOf X T' := by
    rw [← hT', Finset.set_biUnion_finset_image]; rfl
  exact ⟨T', heq ▸ hTr, heq ▸ hTG⟩

/-- **The countable code induces the weak topology on laws.** -/
theorem isInducing_lawCode : IsInducing (lawCode X) := by
  classical
  rw [isInducing_iff_nhds]
  intro P
  refine le_antisymm ((continuous_lawCode X).tendsto P).le_comap ?_
  set L := Filter.comap (lawCode X) (𝓝 (lawCode X P))
  have hL : ∀ k, Tendsto (fun Q ↦ lawCode X Q k) L (𝓝 (lawCode X P k)) := fun k ↦
    ((continuous_apply k).tendsto (lawCode X P)).comp (tendsto_comap (f := lawCode X))
  change Tendsto (fun Q : ProbabilityMeasure X ↦ Q) L (𝓝 P)
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  obtain ⟨T, hTr, hTG⟩ := exists_union_lt X P hG hr'
  set U := unionOf X T
  have hUc : IsClosed Uᶜ := (isOpen_unionOf X T).isClosed_compl
  have hUm : MeasurableSet U := (isOpen_unionOf X T).measurableSet
  have hlim : Tendsto (fun m : ℕ ↦ lawCode X P (T, m)) atTop (𝓝 ((P : Measure X) Uᶜ)) :=
    tendsto_lintegral_thickenedIndicator_of_isClosed (P : Measure X) hUc level_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlt : (P : Measure X) Uᶜ < 1 - (r' : ℝ≥0∞) := by
    rw [prob_compl_eq_one_sub hUm]
    have h1 : (r' : ℝ≥0∞) < (P : Measure X) U := by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact_mod_cast hTr
    have h1' : (r' : ℝ≥0∞) ≤ 1 := h1.le.trans prob_le_one
    exact ENNReal.sub_lt_of_sub_lt prob_le_one (Or.inl ENNReal.one_ne_top)
      (by rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top h1'])
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  have _ : L.NeBot := comap_neBot fun t ht ↦ ⟨P, mem_of_mem_nhds ht⟩
  have hev : ∀ᶠ Q in L, lawCode X Q (T, m) < 1 - (r' : ℝ≥0∞) :=
    (hL (T, m)).eventually (gt_mem_nhds hm)
  refine lt_of_lt_of_le hrr' (Filter.le_liminf_of_le
    (isCoboundedUnder_ge_of_le L (x := 1) fun Q ↦ ProbabilityMeasure.apply_le_one Q G) ?_)
  filter_upwards [hev] with Q hQ
  have hcomp : (Q : Measure X) Uᶜ ≤ lawCode X Q (T, m) := by
    rw [← lintegral_indicator_one hUc.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Uᶜ
    · simp only [indicator_of_mem hx, Pi.one_apply, testFun]
      rw [thickenedIndicator_one _ _ hx]; simp
    · simp [indicator_of_notMem hx]
  have hU : (r' : ℝ≥0∞) < (Q : Measure X) U := by
    have h2 : (Q : Measure X) Uᶜ < 1 - (r' : ℝ≥0∞) := lt_of_le_of_lt hcomp hQ
    rw [prob_compl_eq_one_sub hUm] at h2
    have h3 : (Q : Measure X) U ≤ 1 := prob_le_one
    by_contra hcon
    exact (not_lt.mpr (tsub_le_tsub_left (not_lt.mp hcon) 1)) h2
  have hG' : (r' : ℝ≥0∞) ≤ (Q : Measure X) G := hU.le.trans (measure_mono hTG)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hG'
  exact_mod_cast hG'

theorem secondCountable_probabilityMeasure : SecondCountableTopology (ProbabilityMeasure X) :=
  (isInducing_lawCode X).secondCountableTopology

/-- Every weakly open set of laws is measurable for the usual measurable structure on laws. -/
theorem opensMeasurable_probabilityMeasure : OpensMeasurableSpace (ProbabilityMeasure X) := by
  refine ⟨?_⟩
  rw [borel, MeasurableSpace.generateFrom_le_iff]
  intro G hG
  obtain ⟨V, hV, rfl⟩ := (isInducing_lawCode X).isOpen_iff.mp hG
  exact measurable_lawCode X hV.measurableSet

/-- The mass of each measurable set is a Borel function of the law (weak topology). -/
theorem borel_measurable_apply {A : Set X} (hA : MeasurableSet A) :
    Measurable[borel (ProbabilityMeasure X)] fun P : ProbabilityMeasure X ↦ (P : Measure X) A := by
  let _ : MeasurableSpace (ProbabilityMeasure X) := borel _
  have _ : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom {s | IsClosed s} :=
    by rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  induction A, hA using MeasurableSpace.induction_on_inter hgen isPiSystem_isClosed with
  | empty => simp
  | basic F hF =>
    refine measurable_of_tendsto_metrizable (f := fun m (P : ProbabilityMeasure X) ↦
      ∫⁻ x, (thickenedIndicator (level_pos m) F x : ℝ≥0∞) ∂(P : Measure X))
      (fun m ↦ (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction _).measurable)
      (tendsto_pi_nhds.mpr fun P ↦ ?_)
    exact tendsto_lintegral_thickenedIndicator_of_isClosed (P : Measure X) hF level_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
  | compl t htm ih =>
    simp_rw [prob_compl_eq_one_sub htm]
    exact measurable_const.sub ih
  | iUnion f hdisj hfm ih =>
    simp_rw [measure_iUnion hdisj hfm]
    exact Measurable.tsum ih

/-- **The usual measurable structure on laws is the Borel one of the weak topology.** -/
theorem borelSpace_probabilityMeasure : BorelSpace (ProbabilityMeasure X) := by
  have _ := opensMeasurable_probabilityMeasure X
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  have h : Measurable[borel (ProbabilityMeasure X)] ((↑) : ProbabilityMeasure X → Measure X) :=
    Measure.measurable_of_measurable_coe (mβ := borel (ProbabilityMeasure X)) _
      fun A hA ↦ borel_measurable_apply X hA
  exact h.comap_le

end Code

section Polish

variable (X : Type*) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Laws over a Polish space form a Polish space** in the topology of convergence in
distribution. -/
instance polishSpace_probabilityMeasure : PolishSpace (ProbabilityMeasure X) := by
  let _ := upgradeIsCompletelyMetrizable X
  have _ : SecondCountableTopology (ProbabilityMeasure X) := secondCountable_probabilityMeasure X
  have _ : IsCompletelyMetrizableSpace (ProbabilityMeasure X) :=
    (LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)).isClosedEmbedding
      |>.IsCompletelyMetrizableSpace
  exact {}

/-- Over a Polish space the usual measurable structure on laws is the Borel one. -/
instance borelSpace_probabilityMeasure_polish : BorelSpace (ProbabilityMeasure X) := by
  let _ := upgradeIsCompletelyMetrizable X
  exact borelSpace_probabilityMeasure X

/-- **Laws over a Polish space form a standard Borel space.** -/
instance standardBorel_probabilityMeasure : StandardBorelSpace (ProbabilityMeasure X) :=
  inferInstance

end Polish

section Instruments

/-- **The countable command instrument** over a record space: one law of the record for each
command and load in a countable index set. -/
abbrev CountableInstrument (I V : Type*) [MeasurableSpace V] := I → ProbabilityMeasure V

/-- One load's factor of **the randomized command instrument**: the joint laws of command and record
whose command marginal is the fixed command law. -/
def JointFactor {Cmd V : Type*} [MeasurableSpace Cmd] [MeasurableSpace V]
    (cmd : ProbabilityMeasure Cmd) : Set (ProbabilityMeasure (Cmd × V)) :=
  {Q | Q.map Prod.fst = cmd}

/-- **The randomized command instrument**: for each load in a countable set, a joint law of command
and record with the fixed command marginal. -/
abbrev JointInstrument (L : Type*) {Cmd V : Type*} [MeasurableSpace Cmd] [MeasurableSpace V]
    (cmd : ProbabilityMeasure Cmd) :=
  L → JointFactor (V := V) cmd

variable {Cmd V : Type*} [TopologicalSpace Cmd] [PolishSpace Cmd] [MeasurableSpace Cmd]
  [BorelSpace Cmd] [TopologicalSpace V] [PolishSpace V] [MeasurableSpace V] [BorelSpace V]

theorem isClosed_jointFactor (cmd : ProbabilityMeasure Cmd) :
    IsClosed (JointFactor (V := V) cmd) :=
  isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const

instance polishSpace_jointFactor (cmd : ProbabilityMeasure Cmd) :
    PolishSpace (JointFactor (V := V) cmd) :=
  (isClosed_jointFactor cmd).polishSpace

/-- **Both command instruments are Polish** over a Polish record space. -/
theorem polish_instruments (I L : Type*) [Countable I] [Countable L]
    (cmd : ProbabilityMeasure Cmd) :
    PolishSpace (CountableInstrument I V) ∧ PolishSpace (JointInstrument L (V := V) cmd) :=
  ⟨inferInstance, inferInstance⟩

end Instruments

end
end MindFormal.A961NativeCoding
