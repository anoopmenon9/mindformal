import MindFormal.Tools.A735HeldSurvival.Canonical
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, the independent held reflected comparison. Each offered option is
held at its own target, amplitude and requirement and driven by its own
original Brownian source, from rest and reflected at zero. The first-winner
and deferral probabilities are RT1.6's displayed integrals of the canonical
survival functions and densities, with null ties and normalization. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open MindFormal.A699Shared DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

/-- The held passage time is a measurable function of its own source path:
measurable for every sigma algebra making the source measurable. -/
theorem heldTime_measurable_of {Ω : Type*} [MeasurableSpace Ω] (W : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω) (ν : ℝ≥0)
    (T ς c : ℝ) : Measurable (heldTime ν T ς (fun _ ↦ W) hc c) := by
  let ℱ' := Filtration.natural W (fun t ↦ (hm t).stronglyMeasurable)
  have ha : StronglyAdapted ℱ' W := Filtration.stronglyAdapted_natural _
  have hX : StronglyAdapted ℱ' (heldGlobal ν T ς (fun _ ↦ W) hc) :=
    globalScalar_adapted ℱ' ν T 0 (fun s ω ↦ ς * W s ω) (fun ω ↦ (hc ω).const_mul ς)
      (fun t ↦ stronglyMeasurable_const.mul (ha t))
  have hτ := (isStoppingTime_levelHit hX (heldGlobal_continuous hc ν T ς) c).measurable'
  exact NNReal.continuous_coe.measurable.comp (hτ.untopD 0)

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [Fintype ι] [DecidableEq ι] {B : ι → ℝ≥0 → Ω → ℝ}

/-- Option `i`'s own continuous original source. -/
def optionSource (hB : BrownianFiltration μ ℱ B) (i : ι) : Unit → ℝ≥0 → Ω → ℝ :=
  fun _ ↦ continuousSource hB i

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
theorem optionSource_continuous (hB : BrownianFiltration μ ℱ B) (i : ι) (ω : Ω) :
    Continuous fun t ↦ optionSource hB i () t ω := continuousSource_continuous hB i ω

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
theorem optionGround (hB : BrownianFiltration μ ℱ B) (i : ι) :
    BrownianFiltration μ (Filtration.natural (continuousSource hB i)
      (fun t ↦ (continuousSource_measurable hB i t).stronglyMeasurable)) (optionSource hB i) :=
  BrownianFiltration.singleton_natural (continuousSource_brownian hB i)
    (continuousSource_measurable hB i)

/-- RT1.6's actual first hit of option `i`; `⊤` is no arrival. -/
def raceHit (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T ς b : ι → ℝ) (i : ι) :
    Ω → ℝ≥0∞ :=
  heldHit ν (T i) (ς i) (optionSource hB i) (optionSource_continuous hB i) (b i)

/-- RT1.6's real passage time of option `i`. -/
def raceTime (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T ς b : ι → ℝ) (i : ι) : Ω → ℝ :=
  heldTime ν (T i) (ς i) (optionSource hB i) (optionSource_continuous hB i) (b i)

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
theorem raceTime_measurable (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T ς b : ι → ℝ)
    (i : ι) : Measurable (raceTime hB ν T ς b i) :=
  heldTime_measurable_of _ (continuousSource_measurable hB i) _ ν _ _ _

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
/-- The options' passage times are independent. -/
theorem raceTime_independent [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    (T ς b : ι → ℝ) :
    iIndepFun (raceTime hB ν T ς b) μ := by
  have hi : iIndepFun (fun j ω t ↦ continuousSource hB j t ω) μ := by
    apply hB.joint_independent.congr
    intro j
    filter_upwards [common_source_version hB] with ω hω
    exact funext fun t ↦ (hω j t).symm
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le hi.iIndep
  intro j
  apply Measurable.comap_le
  have hW : ∀ t, Measurable[MeasurableSpace.comap (fun ω t ↦ continuousSource hB j t ω)
      inferInstance] (continuousSource hB j t) := fun t ↦
    (measurable_pi_apply t).comp (comap_measurable (fun ω (s : ℝ≥0) ↦ continuousSource hB j s ω))
  exact @heldTime_measurable_of Ω (MeasurableSpace.comap
    (fun ω t ↦ continuousSource hB j t ω) inferInstance) _ hW
    (continuousSource_continuous hB j) ν (T j) (ς j) (b j)

omit [Fintype ι] [DecidableEq ι] in
theorem raceTime_ac (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ) {ς b : ι → ℝ}
    (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (i : ι) :
    μ.map (raceTime hB ν T ς b i) ≪ volume :=
  held_hit_ac (optionGround hB i) (optionSource_continuous hB i) ν (T i) (hς i) (hb i)

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
theorem raceTime_nonneg (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T ς b : ι → ℝ) (i : ι)
    (ω : Ω) : 0 ≤ raceTime hB ν T ς b i ω := NNReal.coe_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem raceTime_survival (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (i : ι) (t : ℝ) :
    μ.real {ω | t < raceTime hB ν T ς b i ω} = heldS ν (T i) (ς i) (b i) t :=
  heldSurvival_canonical (optionGround hB i) (optionSource_continuous hB i) ν (T i)
    (hς i).ne' (hb i) t

omit [Fintype ι] [DecidableEq ι] in
theorem raceTime_density (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (i : ι) :
    lawDensity μ (raceTime hB ν T ς b i) = heldF ν (T i) (ς i) (b i) :=
  heldDensity_canonical (optionGround hB i) (optionSource_continuous hB i) ν (T i)
    (hς i).ne' (hb i)

omit [Fintype ι] [DecidableEq ι] in
theorem raceHit_finite [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) :
    ∀ᵐ ω ∂μ, ∀ j, raceHit hB ν T ς b j ω = (raceTime hB ν T ς b j ω).toNNReal := by
  rw [ae_all_iff]
  intro j
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (held_passage_law (optionGround hB j) (optionSource_continuous hB j) ν (T j)
      (hς j).ne' (hb j)).1] with ω hω
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (show raceHit hB ν T ς b j ω ≠ ⊤ from hω)
  have : raceTime hB ν T ς b j ω = r := by
    unfold raceTime heldTime
    change (((raceHit hB ν T ς b j ω).untopD 0 : ℝ≥0) : ℝ) = r
    rw [← hr]
    rfl
  rw [this, Real.toNNReal_coe, ← hr]
  rfl

/-- The actual first-arrival event of option `i` by the deadline, with the
priority convention `strict` for each rival: arrival strictly before (`true`)
or not after (`false`). No arrival is `⊤`. -/
def raceFirst (hit : ι → Ω → ℝ≥0∞) (i : ι) (H : ℝ≥0) (strict : ι → Bool) : Set Ω :=
  {ω | hit i ω ≤ H ∧ ∀ j, j ≠ i →
    (if strict j then hit i ω < hit j ω else hit i ω ≤ hit j ω)}

/-- No arrival by the deadline. -/
def raceNone (hit : ι → Ω → ℝ≥0∞) (H : ℝ≥0) : Set Ω := {ω | ∀ j, (H : ℝ≥0∞) < hit j ω}

omit [Fintype ι] [DecidableEq ι] in
theorem race_ties_null [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) :
    ∀ i j, i ≠ j → μ {ω | raceTime hB ν T ς b i ω = raceTime hB ν T ς b j ω} = 0 := by
  intro i j hij
  apply tie_null _ (raceTime_measurable hB ν T ς b) (raceTime_independent hB ν T ς b) hij
  intro t
  have h := raceTime_ac hB ν T hς hb j (Real.volume_singleton (a := t))
  rwa [Measure.map_apply (raceTime_measurable hB ν T ς b j) (measurableSet_singleton t)] at h

/-- RT1.6's first-winner probability, for every priority convention:
`P(i first by H) = ∫₀ᴴ fᵢ(t) ∏_{j≠i} Sⱼ(t) dt`. -/
theorem held_first_mass (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (i : ι) (H : ℝ≥0)
    (strict : ι → Bool) :
    μ.real (raceFirst (raceHit hB ν T ς b) i H strict) =
      ∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i) t *
        ∏ j ∈ Finset.univ.erase i, heldS ν (T j) (ς j) (b j) t := by
  have hties := race_ties_null hB ν T hς hb
  have hfin := raceHit_finite hB ν T hς hb
  have hnt : ∀ᵐ ω ∂μ, ∀ j, j ≠ i → raceTime hB ν T ς b i ω ≠ raceTime hB ν T ς b j ω := by
    rw [ae_all_iff]
    intro j
    by_cases hij : j = i
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hties i j (Ne.symm hij))] with ω hω _
      exact hω
  have he : raceFirst (raceHit hB ν T ς b) i H strict =ᵐ[μ]
      firstBy (raceTime hB ν T ς b) i H := by
    filter_upwards [hfin, hnt] with ω hω hn
    apply propext
    have hcoe (j : ι) : ((raceTime hB ν T ς b j ω).toNNReal : ℝ≥0∞) ≤ (H : ℝ≥0∞) ↔
        raceTime hB ν T ς b j ω ≤ H := by
      rw [ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    have hlt (j : ι) : ((raceTime hB ν T ς b i ω).toNNReal : ℝ≥0∞) <
        (raceTime hB ν T ς b j ω).toNNReal ↔ raceTime hB ν T ς b i ω < raceTime hB ν T ς b j ω := by
      rw [ENNReal.coe_lt_coe, Real.toNNReal_lt_toNNReal_iff_of_nonneg
        (raceTime_nonneg hB ν T ς b i ω)]
    have hle (j : ι) : ((raceTime hB ν T ς b i ω).toNNReal : ℝ≥0∞) ≤
        (raceTime hB ν T ς b j ω).toNNReal ↔
          raceTime hB ν T ς b i ω ≤ raceTime hB ν T ς b j ω := by
      rw [ENNReal.coe_le_coe, Real.toNNReal_le_toNNReal_iff (raceTime_nonneg hB ν T ς b j ω)]
    simp only [raceFirst, firstBy, mem_ofPred_eq, hω]
    rw [hcoe i]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj ↦ ?_⟩
      have := h2 j hj
      cases hs : strict j
      · rw [hs] at this
        simp only [Bool.false_eq_true, ite_false] at this
        exact lt_of_le_of_ne ((hle j).mp this) (hn j hj)
      · rw [hs] at this
        simp only [ite_true] at this
        exact (hlt j).mp this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj ↦ ?_⟩
      cases hs : strict j
      · simp only [Bool.false_eq_true, ite_false]
        exact (hle j).mpr (h2 j hj).le
      · simp only [ite_true]
        exact (hlt j).mpr (h2 j hj)
  rw [measureReal_congr he, firstBy_density _ (raceTime_measurable hB ν T ς b)
    (raceTime_independent hB ν T ς b) (raceTime_ac hB ν T hς hb)
    (raceTime_nonneg hB ν T ς b) i H.coe_nonneg, raceTime_density hB ν T hς hb i]
  congr 1
  funext t
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j t

omit [DecidableEq ι] in
/-- RT1.6's deferral probability: `P(no arrival by H) = ∏ⱼ Sⱼ(H)`. -/
theorem held_none_mass (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (H : ℝ≥0) :
    μ.real (raceNone (raceHit hB ν T ς b) H) = ∏ j, heldS ν (T j) (ς j) (b j) H := by
  have he : raceNone (raceHit hB ν T ς b) H =ᵐ[μ] noneBy (raceTime hB ν T ς b) H := by
    filter_upwards [raceHit_finite hB ν T hς hb] with ω hω
    apply propext
    simp only [raceNone, noneBy, mem_ofPred_eq, hω]
    exact forall_congr' fun j ↦ by
      rw [ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]
  rw [measureReal_congr he, noneBy_mass _ (raceTime_independent hB ν T ς b) H]
  exact Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j H

omit [DecidableEq ι] in
/-- Normalization: the winners and the deferral exhaust the mass. -/
theorem held_race_normalization [Nonempty ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0)
    (T : ι → ℝ) {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (H : ℝ≥0) :
    (∑ i, μ.real (raceFirst (raceHit hB ν T ς b) i H fun _ ↦ true)) +
      μ.real (raceNone (raceHit hB ν T ς b) H) = 1 := by
  classical
  have h := race_normalization (raceTime hB ν T ς b) (raceTime_measurable hB ν T ς b)
    (race_ties_null hB ν T hς hb) H
  rw [← h]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [held_first_mass hB ν T hς hb i H, firstBy_density _ (raceTime_measurable hB ν T ς b)
      (raceTime_independent hB ν T ς b) (raceTime_ac hB ν T hς hb)
      (raceTime_nonneg hB ν T ς b) i H.coe_nonneg, raceTime_density hB ν T hς hb i]
    congr 1
    funext t
    congr 1
    exact (Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j t).symm
  · rw [held_none_mass hB ν T hς hb H, noneBy_mass _ (raceTime_independent hB ν T ς b) H]
    exact (Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j H).symm

/-- The actual first arrival of option `i` among the offered menu `S` by the
deadline; `strict j` sets the convention against rival `j`: arrival strictly
before (`true`) or not after (`false`). No arrival is `⊤`. -/
def menuFirst (hit : ι → Ω → ℝ≥0∞) (S : Finset ι) (i : ι) (H : ℝ≥0) (strict : ι → Bool) :
    Set Ω :=
  {ω | hit i ω ≤ H ∧ ∀ j ∈ S, j ≠ i →
    (if strict j then hit i ω < hit j ω else hit i ω ≤ hit j ω)}

/-- No offered option arrives by the deadline. -/
def menuNone (hit : ι → Ω → ℝ≥0∞) (S : Finset ι) (H : ℝ≥0) : Set Ω :=
  {ω | ∀ j ∈ S, (H : ℝ≥0∞) < hit j ω}

omit [Fintype ι] in
theorem menuFirst_ae [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (S : Finset ι) (i : ι) (H : ℝ≥0)
    (strict : ι → Bool) :
    menuFirst (raceHit hB ν T ς b) S i H strict =ᵐ[μ]
      {ω | raceTime hB ν T ς b i ω ≤ H ∧ ∀ j ∈ S.erase i,
        raceTime hB ν T ς b i ω < raceTime hB ν T ς b j ω} := by
  have hties := race_ties_null hB ν T hς hb
  have hnt : ∀ᵐ ω ∂μ, ∀ j, j ≠ i → raceTime hB ν T ς b i ω ≠ raceTime hB ν T ς b j ω := by
    rw [ae_all_iff]
    intro j
    by_cases hij : j = i
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hties i j (Ne.symm hij))] with ω hω _
      exact hω
  filter_upwards [raceHit_finite hB ν T hς hb, hnt] with ω hω hn
  apply propext
  have hcoe : ((raceTime hB ν T ς b i ω).toNNReal : ℝ≥0∞) ≤ (H : ℝ≥0∞) ↔
      raceTime hB ν T ς b i ω ≤ H := by
    rw [ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe]
  have hlt (j : ι) : ((raceTime hB ν T ς b i ω).toNNReal : ℝ≥0∞) <
      (raceTime hB ν T ς b j ω).toNNReal ↔
        raceTime hB ν T ς b i ω < raceTime hB ν T ς b j ω := by
    rw [ENNReal.coe_lt_coe, Real.toNNReal_lt_toNNReal_iff_of_nonneg
      (raceTime_nonneg hB ν T ς b i ω)]
  have hle (j : ι) : ((raceTime hB ν T ς b i ω).toNNReal : ℝ≥0∞) ≤
      (raceTime hB ν T ς b j ω).toNNReal ↔
        raceTime hB ν T ς b i ω ≤ raceTime hB ν T ς b j ω := by
    rw [ENNReal.coe_le_coe, Real.toNNReal_le_toNNReal_iff (raceTime_nonneg hB ν T ς b j ω)]
  simp only [menuFirst, mem_ofPred_eq, hω, Finset.mem_erase]
  rw [hcoe]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j ⟨hj, hjS⟩ ↦ ?_⟩
    have := h2 j hjS hj
    cases hs : strict j
    · rw [hs] at this
      simp only [Bool.false_eq_true, ite_false] at this
      exact lt_of_le_of_ne ((hle j).mp this) (hn j hj)
    · rw [hs] at this
      simp only [ite_true] at this
      exact (hlt j).mp this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j hjS hj ↦ ?_⟩
    cases hs : strict j
    · simp only [Bool.false_eq_true, ite_false]
      exact (hle j).mpr (h2 j ⟨hj, hjS⟩).le
    · simp only [ite_true]
      exact (hlt j).mpr (h2 j ⟨hj, hjS⟩)

omit [Fintype ι] in
/-- RT1.6 for a menu: `P(i first among S by H) = ∫₀ᴴ fᵢ ∏_{j ∈ S, j ≠ i} Sⱼ dt`, for
every priority convention. -/
theorem held_menu_first [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (S : Finset ι) (i : ι) (H : ℝ≥0)
    (strict : ι → Bool) :
    μ.real (menuFirst (raceHit hB ν T ς b) S i H strict) =
      ∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i) t *
        ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j) t := by
  rw [measureReal_congr (menuFirst_ae hB ν T hς hb S i H strict),
    firstAmong_density _ (raceTime_measurable hB ν T ς b) (raceTime_independent hB ν T ς b)
      (raceTime_ac hB ν T hς hb) (raceTime_nonneg hB ν T ς b) i _ (Finset.notMem_erase i S)
      H.coe_nonneg, raceTime_density hB ν T hς hb i]
  congr 1
  funext t
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j t

omit [Fintype ι] [DecidableEq ι] in
/-- RT1.6 for a menu: `P(no offered arrival by H) = ∏_{j ∈ S} Sⱼ(H)`. -/
theorem held_menu_none [Countable ι] (hB : BrownianFiltration μ ℱ B) (ν : ℝ≥0) (T : ι → ℝ)
    {ς b : ι → ℝ} (hς : ∀ i, 0 < ς i) (hb : ∀ i, 0 < b i) (S : Finset ι) (H : ℝ≥0) :
    μ.real (menuNone (raceHit hB ν T ς b) S H) = ∏ j ∈ S, heldS ν (T j) (ς j) (b j) H := by
  have he : menuNone (raceHit hB ν T ς b) S H =ᵐ[μ]
      {ω | ∀ j ∈ S, (H : ℝ) < raceTime hB ν T ς b j ω} := by
    filter_upwards [raceHit_finite hB ν T hς hb] with ω hω
    apply propext
    simp only [menuNone, mem_ofPred_eq, hω]
    exact forall₂_congr fun j _ ↦ by rw [ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]
  rw [measureReal_congr he, noneAmong_mass _ (raceTime_independent hB ν T ς b) S H]
  exact Finset.prod_congr rfl fun j _ ↦ raceTime_survival hB ν T hς hb j H

end
end MindFormal.A735HeldSurvival
