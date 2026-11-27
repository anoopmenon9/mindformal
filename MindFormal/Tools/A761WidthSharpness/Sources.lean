import MindFormal.Tools.DeterministicBrownianShift.TubePrice
import MindFormal.Tools.BrownianTubeSupport
import Mathlib.Probability.Distributions.Gaussian.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Source-level facts of a finite original Brownian ground, read through the sources'
continuous versions. The sources' compact paths are independent; the race of two distinct
sources at a time `t > 0` has the law of a fixed standard pair after scaling by `√t`, so
`P(c < B_a(t) - B_b(t))` is `F(c/√t)` with `F` decreasing, `F(0) = 1/2` and `F` continuous
at `0`; a source's path is bounded, and starts at zero, outside events of vanishing
probability. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open MindFormal.DeterministicBrownianShift.Joint MindFormal.BrownianTube
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- A compact path read of a continuous process carries no more information than its
whole path. -/
theorem horizonPath_comap_le {Ω : Type*} (D : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ D t ω) (H : ℝ≥0) :
    MeasurableSpace.comap (horizonPath D hc H) inferInstance ≤
      MeasurableSpace.comap (fun ω t ↦ D t ω) inferInstance := by
  let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t ↦ D t ω) inferInstance
  refine Measurable.comap_le (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_)
  change Measurable fun a ↦ D (t : ℝ≥0) a
  exact (measurable_pi_apply (t : ℝ≥0)).comp (comap_measurable (fun ω t ↦ D t ω))

omit [IsProbabilityMeasure μ] in
theorem sourcePaths_apply (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (ω : Ω) (j : J)
    (t : Icc (0 : ℝ≥0) H) : sourcePaths hB H ω j t = continuousSource hB j t ω := rfl

omit [IsProbabilityMeasure μ] in
/-- The sources' compact continuous paths are independent. -/
theorem sourcePaths_iIndep (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    iIndepFun (fun j ω ↦ sourcePaths hB H ω j) μ := by
  have hi : iIndepFun (fun j ω ↦ fun t ↦ continuousSource hB j t ω) μ := by
    apply hB.joint_independent.congr
    intro j
    filter_upwards [(hB.brownian j).mk_ae_forall_eq] with ω hω
    exact funext fun t ↦ (hω t).symm
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le hi.iIndep fun j ↦
    horizonPath_comap_le _ (continuousSource_continuous hB j) H

omit [IsProbabilityMeasure μ] in
theorem sourcePath_measurable (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (j : J) :
    Measurable fun ω ↦ sourcePaths hB H ω j :=
  (measurable_pi_apply j).comp (sourcePaths_measurable hB H)

omit [IsProbabilityMeasure μ] in
/-- One source's path is independent of two other sources' paths. -/
theorem source_indep_pair (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {a b c : J} (hab : a ≠ b) (hac : a ≠ c) :
    IndepFun (fun ω ↦ sourcePaths hB H ω a)
      (fun ω ↦ (sourcePaths hB H ω b, sourcePaths hB H ω c)) μ := by
  classical
  have hd : Disjoint ({a} : Finset J) {b, c} := by
    simp [Finset.disjoint_singleton_left, hab, hac]
  have h := (sourcePaths_iIndep hB H).indepFun_finset {a} {b, c} hd
    (fun j ↦ sourcePath_measurable hB H j)
  let φ : ((i : ({a} : Finset J)) → C(Icc (0 : ℝ≥0) H, ℝ)) → C(Icc (0 : ℝ≥0) H, ℝ) :=
    fun f ↦ f ⟨a, Finset.mem_singleton_self a⟩
  let ψ : ((i : ({b, c} : Finset J)) → C(Icc (0 : ℝ≥0) H, ℝ)) →
      C(Icc (0 : ℝ≥0) H, ℝ) × C(Icc (0 : ℝ≥0) H, ℝ) :=
    fun f ↦ (f ⟨b, by simp⟩, f ⟨c, by simp⟩)
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact h.comp hφ hψ

/-- The standard pair `N(0,1) ⊗ N(0,1)`. -/
def pairLaw : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

/-- `F(r)`: the standard pair's chance that the first exceeds the second by more than `r`. -/
def raceF (r : ℝ) : ℝ := pairLaw.real {p : ℝ × ℝ | r < p.1 - p.2}

theorem raceF_measurableSet (r : ℝ) : MeasurableSet {p : ℝ × ℝ | r < p.1 - p.2} :=
  measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)

theorem raceF_antitone : Antitone raceF := by
  intro r s hrs
  exact measureReal_mono fun p hp ↦ lt_of_le_of_lt hrs hp

theorem pairLaw_diag : pairLaw {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  unfold pairLaw
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp only [preimage_ofPred_eq]
  have h (x : ℝ) : (gaussianReal 0 1) {y : ℝ | x = y} = 0 := by
    rw [show {y : ℝ | x = y} = {x} by ext y; simp [eq_comm]]
    exact measure_singleton x
  simp only [h, MeasureTheory.lintegral_zero]

theorem pairLaw_swap : pairLaw.map Prod.swap = pairLaw := by
  unfold pairLaw
  exact Measure.prod_swap

/-- `F(0) = 1/2`: the two standard sources are exchangeable and never tie. -/
theorem raceF_zero : raceF 0 = 1 / 2 := by
  have hpos : MeasurableSet {p : ℝ × ℝ | 0 < p.1 - p.2} := raceF_measurableSet 0
  have hneg : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 < 0} :=
    measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const
  have hsym : pairLaw.real {p : ℝ × ℝ | p.1 - p.2 < 0} = raceF 0 := by
    unfold raceF
    conv_rhs => rw [← pairLaw_swap]
    rw [map_measureReal_apply measurable_swap hpos]
    congr 1
    ext p
    simp only [mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap]
    constructor <;> intro h <;> linarith
  have hdiag : pairLaw.real {p : ℝ × ℝ | p.1 - p.2 = 0} = 0 := by
    rw [measureReal_def, show {p : ℝ × ℝ | p.1 - p.2 = 0} = {p | p.1 = p.2} by
      ext p; simp [sub_eq_zero], pairLaw_diag, ENNReal.toReal_zero]
  have hz : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 = 0} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd) measurable_const
  have hd1 : Disjoint {p : ℝ × ℝ | 0 < p.1 - p.2} {p | p.1 - p.2 < 0} := by
    rw [Set.disjoint_left]; intro p h1 h2
    simp only [mem_ofPred_eq] at h1 h2; linarith
  have hd2 : Disjoint ({p : ℝ × ℝ | 0 < p.1 - p.2} ∪ {p | p.1 - p.2 < 0})
      {p | p.1 - p.2 = 0} := by
    rw [Set.disjoint_left]; intro p h1 h2
    simp only [mem_union, mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> linarith
  have hu1 := measureReal_union (μ := pairLaw) hd1 hneg
  have hu2 := measureReal_union (μ := pairLaw) hd2 hz
  have huniv : {p : ℝ × ℝ | 0 < p.1 - p.2} ∪ {p | p.1 - p.2 < 0} ∪ {p | p.1 - p.2 = 0} =
      univ := by
    ext p; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases lt_trichotomy (p.1 - p.2) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  rw [huniv, probReal_univ] at hu2
  change pairLaw.real {p : ℝ × ℝ | 0 < p.1 - p.2} = 1 / 2
  have h0 : raceF 0 = pairLaw.real {p : ℝ × ℝ | 0 < p.1 - p.2} := rfl
  linarith

/-- `F` is continuous at `0`: for every `η > 0` some `κ > 0` keeps `F` within `η` of `1/2`
on `[-κ, κ]`. -/
theorem raceF_near_zero {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ r, |r| ≤ κ → |raceF r - 1 / 2| ≤ η := by
  -- from the right: F(1/(n+1)) increases to F(0)
  have hR : Tendsto (fun n : ℕ ↦ raceF (1 / ((n : ℝ) + 1))) atTop (𝓝 (raceF 0)) := by
    have hmono : Monotone fun n : ℕ ↦ {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) < p.1 - p.2} := by
      intro k l hkl p hp
      simp only [mem_ofPred_eq] at hp ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
      linarith
    have hU : (⋃ n : ℕ, {p : ℝ × ℝ | 1 / ((n : ℝ) + 1) < p.1 - p.2}) =
        {p : ℝ × ℝ | 0 < p.1 - p.2} := by
      ext p
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; exact lt_trans (by positivity) hn
      · intro hp
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
        exact ⟨n, hn⟩
    have h := tendsto_measure_iUnion_atTop (μ := pairLaw) hmono
    rw [hU] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  -- from the left: F(-1/(n+1)) decreases to P(0 ≤ X - Y) = F(0)
  have hL : Tendsto (fun n : ℕ ↦ raceF (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (raceF 0)) := by
    have hanti : Antitone fun n : ℕ ↦ {p : ℝ × ℝ | -(1 / ((n : ℝ) + 1)) < p.1 - p.2} := by
      intro k l hkl p hp
      simp only [mem_ofPred_eq] at hp ⊢
      have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
      linarith
    have hI : (⋂ n : ℕ, {p : ℝ × ℝ | -(1 / ((n : ℝ) + 1)) < p.1 - p.2}) =
        {p : ℝ × ℝ | 0 ≤ p.1 - p.2} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        by_contra hn
        push Not at hn
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (neg_pos.mpr hn)
        have := h n
        linarith
      · intro hp n
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have h := tendsto_measure_iInter_atTop (μ := pairLaw)
      (fun n ↦ (raceF_measurableSet _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hI] at h
    have hfin := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    have heq : pairLaw.real {p : ℝ × ℝ | 0 ≤ p.1 - p.2} = raceF 0 := by
      have hsplit : {p : ℝ × ℝ | 0 ≤ p.1 - p.2} =
          {p : ℝ × ℝ | 0 < p.1 - p.2} ∪ {p | p.1 = p.2} := by
        ext p; simp only [mem_ofPred_eq, mem_union]
        constructor
        · intro h; rcases h.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h) <;> [exact h.le; simp [h]]
      have hle : pairLaw ({p : ℝ × ℝ | 0 < p.1 - p.2} ∪ {p | p.1 = p.2}) =
          pairLaw {p : ℝ × ℝ | 0 < p.1 - p.2} :=
        le_antisymm ((measure_union_le _ _).trans (by rw [pairLaw_diag, add_zero]))
          (measure_mono subset_union_left)
      rw [hsplit, measureReal_def, hle]
      rfl
    rw [← heq]
    exact hfin
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hR) η hη
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hL) η hη
  set N := max N1 N2
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun r hr ↦ ?_⟩
  have h1 := hN1 N (le_max_left _ _)
  have h2 := hN2 N (le_max_right _ _)
  rw [Real.dist_eq] at h1 h2
  rw [raceF_zero] at h1 h2
  have hlo : raceF (1 / ((N : ℝ) + 1)) ≤ raceF r := raceF_antitone (abs_le.mp hr).2
  have hhi : raceF r ≤ raceF (-(1 / ((N : ℝ) + 1))) := raceF_antitone (abs_le.mp hr).1
  rw [abs_le]
  constructor
  · linarith [(abs_lt.mp h1).1]
  · linarith [(abs_lt.mp h2).2]

/-- The race of two distinct sources at `t > 0` is the standard pair scaled by `√t`. -/
theorem source_race (hB : BrownianFiltration μ ℱ B) {a b : J} (hab : a ≠ b)
    {t : ℝ≥0} (ht : 0 < t) (c : ℝ) :
    μ.real {ω | c < continuousSource hB a t ω - continuousSource hB b t ω} =
      raceF (c / Real.sqrt t) := by
  set k : ℝ := 1 / Real.sqrt t with hk
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  have hkpos : 0 < k := by positivity
  set X := fun ω ↦ k * continuousSource hB a t ω
  set Y := fun ω ↦ k * continuousSource hB b t ω
  have hXm : Measurable X := (continuousSource_measurable hB a t).const_mul k
  have hYm : Measurable Y := (continuousSource_measurable hB b t).const_mul k
  have hlaw (j : J) : μ.map (fun ω ↦ k * continuousSource hB j t ω) = gaussianReal 0 1 := by
    have h := ((hB.brownian j).toIsPreBrownianReal.isBrownianReal_mk.hasLaw_eval t).map_eq
    have hm : AEMeasurable (continuousSource hB j t) μ :=
      (continuousSource_measurable hB j t).aemeasurable
    rw [show (fun ω ↦ k * continuousSource hB j t ω) =
        (fun x ↦ k * x) ∘ continuousSource hB j t from rfl,
      ← Measure.map_map (measurable_const_mul k) (continuousSource_measurable hB j t)]
    change (μ.map ((hB.brownian j).toIsPreBrownianReal.mk (B j) t)).map (k * ·) = _
    rw [h, gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
      rw [hk, div_pow, one_pow, Real.sq_sqrt t.coe_nonneg]
      field_simp
  -- independence of the two values
  have hind : IndepFun X Y μ := by
    have h := (sourcePaths_iIndep hB t).indepFun hab
    have hev : Measurable fun w : C(Icc (0 : ℝ≥0) t, ℝ) ↦ k * w ⟨t, bot_le, le_rfl⟩ :=
      (ContinuousMap.measurable_eval _).const_mul k
    exact h.comp hev hev
  have hjoint : μ.map (fun ω ↦ (X ω, Y ω)) = pairLaw := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).mp hind]
    unfold pairLaw
    rw [hlaw a, hlaw b]
  have hset : {ω | c < continuousSource hB a t ω - continuousSource hB b t ω} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | c / Real.sqrt t < p.1 - p.2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, X, Y]
    rw [show k * continuousSource hB a t ω - k * continuousSource hB b t ω =
      k * (continuousSource hB a t ω - continuousSource hB b t ω) by ring,
      show c / Real.sqrt t = k * c by rw [hk]; ring]
    exact (mul_lt_mul_iff_of_pos_left hkpos).symm
  rw [hset, ← map_measureReal_apply (hXm.prodMk hYm) (raceF_measurableSet _), hjoint]
  rfl

end
end MindFormal.A761WidthSharpness
