import MindFormal.Tools.DeterministicBrownianShift.SmallLoading
import MindFormal.Tools.BrownianRestart
set_option linter.style.header false

/-! One joint finite-horizon source event following a deterministic
entry time. The event is independent of the entering information, not
of a future winner. Native held-state inclusions remain a separate step. -/
namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- The closed tube on a countable grid of all rational times in the
finite horizon. On continuous paths it is the complete closed tube. -/
def rationalTube (H : ℝ≥0) (e b : ℝ) : Set (J → ℝ≥0 → ℝ) :=
  {f | ∀ j, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ H →
    |e * f j (Real.toNNReal (q : ℝ))| ≤ b}

theorem measurableSet_rationalTube (H : ℝ≥0) (e b : ℝ) :
    MeasurableSet (rationalTube (J := J) H e b) := by
  let := Fintype.ofFinite J
  simp only [rationalTube, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro q
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (by fun_prop) measurable_const

omit [Finite J] in
/-- Grid bounds imply bounds at every time, including the right endpoint.
The proof approaches a positive time by rationals from the left. -/
theorem rationalTube_allTime {H : ℝ≥0} {e b : ℝ} {f : J → ℝ≥0 → ℝ}
    (hc : ∀ j, Continuous (f j)) (hgrid : f ∈ rationalTube H e b) :
    ∀ j, ∀ t ≤ H, |e * f j t| ≤ b := by
  intro j t ht
  by_cases ht0 : t = 0
  · subst t
    simpa using hgrid j 0 (by simp) (by simp)
  by_contra hbad
  have hlt : b < |e * f j t| := lt_of_not_ge hbad
  have hcont : Continuous (fun z : ℝ ↦ |e * f j (Real.toNNReal z)|) :=
    (continuous_const.mul ((hc j).comp continuous_real_toNNReal)).abs
  have hopen : IsOpen {z : ℝ | b < |e * f j (Real.toNNReal z)|} :=
    isOpen_lt continuous_const hcont
  have hmem : (t : ℝ) ∈ {z : ℝ | b < |e * f j (Real.toNNReal z)|} := by
    simpa using hlt
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hopen (t : ℝ) hmem
  have htpos : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht0)
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn
    (show max 0 ((t : ℝ) - d) < (t : ℝ) by exact max_lt htpos (by linarith))
  have hq0 : 0 ≤ (q : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hqlo).le
  have hqd : dist (q : ℝ) t < d := by
    rw [Real.dist_eq, abs_of_nonpos (sub_neg.mpr hqhi).le]
    have := lt_of_le_of_lt (le_max_right 0 ((t : ℝ) - d)) hqlo
    linarith
  have hqbad := hball hqd
  exact (not_lt_of_ge (hgrid j q hq0 (hqhi.le.trans (by exact_mod_cast ht)))) hqbad

theorem future_rationalTube_measure (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) (e b : ℝ) :
    μ ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) =
      μ ((fun ω j t ↦ B j t ω) ⁻¹' rationalTube H e b) := by
  let := Fintype.ofFinite J
  have hm := measurableSet_rationalTube (J := J) H e b
  rw [← Measure.map_apply (hB.measurable_future s) hm,
    ← Measure.map_apply (Measurable.of_eval fun j ↦
      Measurable.of_eval fun t ↦ hB.measurable j t) hm,
    hB.map_future s, hB.map_paths]

omit [IsProbabilityMeasure μ] in
/-- The complete future-grid event is independent of every measurable
entering event. This is the existing joint Brownian restart contract. -/
theorem future_rationalTube_inter (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) (e b : ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    μ (A ∩ ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b)) =
      μ A * μ ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) := by
  have hm : MeasurableSet[MeasurableSpace.comap (BrownianFiltration.future B s)
      inferInstance] ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) :=
    ⟨rationalTube H e b, measurableSet_rationalTube H e b, rfl⟩
  exact ((hB.future_indep s).symm.indepSet_of_measurableSet hA hm).measure_inter_eq_mul

/-- A common future event with chance arbitrarily near one, uniformly
over every deterministic entering time and every smaller positive loading. -/
theorem future_rationalTube_small_loading (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ s : ℝ≥0,
      1 - ε ≤ μ.real ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) := by
  obtain ⟨e₀, he₀, hsmall⟩ := common_small_loading hB H hε hb
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax s
  rw [measureReal_def, future_rationalTube_measure hB s H e b]
  apply (hsmall e he hemax).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω j q hq0 hqH
  apply (hω j (Real.toNNReal (q : ℝ)) ?_).le
  exact_mod_cast (Real.toNNReal_le_iff_le_coe).mpr hqH

omit [IsProbabilityMeasure μ] in
/-- A single common null set identifies the grid event with the bound
at every future time and every source. No time-dependent exceptional
sets are intersected over an uncountable collection. -/
theorem future_rationalTube_allTime_ae (hB : BrownianFiltration μ ℱ B)
    (s H : ℝ≥0) (e b : ℝ) :
    ∀ᵐ ω ∂μ, (BrownianFiltration.future B s ω ∈ rationalTube H e b ↔
      ∀ j, ∀ t ≤ H, |e * (B j (s + t) ω - B j s ω)| ≤ b) := by
  filter_upwards [common_source_version hB] with ω hv
  let f : J → ℝ≥0 → ℝ := fun j t ↦
    continuousSource hB j (s + t) ω - continuousSource hB j s ω
  have heq : BrownianFiltration.future B s ω = f := by
    funext j t
    simp only [BrownianFiltration.future, f, hv]
  have hc : ∀ j, Continuous (f j) := by
    intro j
    exact ((continuousSource_continuous hB j ω).comp
      (continuous_const.add continuous_id)).sub continuous_const
  constructor
  · intro hg
    rw [heq] at hg
    intro j t ht
    have h := rationalTube_allTime hc hg j t ht
    simpa only [f, hv] using h
  · intro ha j q hq0 hqH
    exact ha j (Real.toNNReal (q : ℝ))
      ((Real.toNNReal_le_iff_le_coe).mpr hqH)

/-- Joint lower probability after any measurable entering event, for
one common bound on all future original innovations. This multiplies
entry mass by a single joint source chance, never marginal held hits. -/
theorem future_common_event (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ (s : ℝ≥0) (A : Set Ω), MeasurableSet[ℱ s] A →
      (1 - ε) * μ.real A ≤ μ.real
        (A ∩ {ω | ∀ j, ∀ t ≤ H, |e * (B j (s + t) ω - B j s ω)| ≤ b}) := by
  obtain ⟨e₀, he₀, hsmall⟩ := future_rationalTube_small_loading hB H hε hb
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax s A hA
  have hcongr : A ∩ ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) =ᵐ[μ]
      A ∩ {ω | ∀ j, ∀ t ≤ H, |e * (B j (s + t) ω - B j s ω)| ≤ b} := by
    filter_upwards [future_rationalTube_allTime_ae hB s H e b] with ω hω
    exact propext (and_congr_right (fun _ ↦ hω))
  have hi : μ.real (A ∩ ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b)) =
      μ.real A * μ.real ((BrownianFiltration.future B s) ⁻¹' rationalTube H e b) := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (future_rationalTube_inter hB s H e b hA)
  rw [← measureReal_congr hcongr, hi]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hsmall e he hemax s)
    (measureReal_nonneg : 0 ≤ μ.real A)

end
end MindFormal.DeterministicBrownianShift.Joint
