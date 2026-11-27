import MindFormal.Tools.GroupsWorld.RowStopping
import MindFormal.Tools.GroupsWorld.EnergyDensity
import MindFormal.Tools.ItoExponential
set_option linter.style.header false

namespace MindFormal.CountableScopeRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open ItoFiltration GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Restriction retains the original filtration and original source paths. -/
theorem brownian_restrict (hB : BrownianFiltration μ ℱ B) (s : Finset J) :
    BrownianFiltration μ ℱ (fun j : s ↦ B j) := by
  refine ⟨fun j ↦ hB.brownian j, fun j ↦ hB.adapted j,
    hB.joint_independent.precomp Subtype.val_injective, fun t ↦ ?_⟩
  apply indep_of_indep_of_le_right (hB.future_independent t)
  let F : (J × ℝ≥0 → ℝ) → (s × ℝ≥0 → ℝ) := fun x p ↦ x (p.1, p.2)
  have hm : Measurable F := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
  change MeasurableSpace.comap
    (F ∘ (fun ω p ↦ B p.1 (t + p.2) ω - B p.1 t ω)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

/-- The complete original-source bracket, with no coordinate independence claim. -/
def sourceEnergy (H : ℝ≥0) (f : OriginalRow ℱ μ H J) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ t in Ioc 0 H, ∑' j, ‖f j (t, ω)‖ₑ ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure

omit [IsProbabilityMeasure μ] in
theorem finite_energy_le (H : ℝ≥0) (f : OriginalRow ℱ μ H J)
    (s : Finset J) (ω : Ω) :
    sqIntegral H (fun z (j : s) ↦ f j z) ω ≤ sourceEnergy H f ω := by
  apply lintegral_mono
  intro t
  have hs := Finset.sum_attach s (fun j : J ↦ ‖f j (t, ω)‖ₑ ^ 2)
  exact hs.le.trans (ENNReal.sum_le_tsum s)

/-- Finite partial sums obey a uniform price against the *full* source energy. -/
theorem finite_exp_bound (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) (s : Finset J) (a : ℝ) {V : ℝ}
    (hV : 0 ≤ V) {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : |σ| = 1) :
    μ {ω | (∃ t ≤ H, a ≤ σ * finiteIntegral B H f s t ω) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V}
      ≤ ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V / 2)) := by
  classical
  have hi := itoVecCont_exp_bound (brownian_restrict hB s)
    (fun j : s ↦ f j) le_rfl hσ hl a hV
  apply (measure_mono (t := {ω | (∃ t ≤ H,
    a ≤ σ * itoVecCont (fun j : s ↦ B j) H (fun j ↦ f j) t ω) ∧
      sqIntegral H (fun z (j : s) ↦ f j z) ω ≤ ENNReal.ofReal V}) ?_).trans hi
  rintro ω ⟨⟨t, ht, ha⟩, hQ⟩
  refine ⟨⟨t, ht, ?_⟩, (finite_energy_le H f s ω).trans hQ⟩
  have hs := Finset.sum_attach s (fun j : J ↦ itoCont B j H (f j) t ω)
  exact ha.trans_eq (congrArg (σ * ·) hs.symm)

/-- Exponential crossing bound for the continuous completion of the original
source sums. Finite approximations are used only in the proof of this exact
infinite-source assertion. The zero-energy case is included. -/
theorem row_exp_bound (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) (a : ℝ) {V : ℝ} (hV : 0 ≤ V)
    {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : |σ| = 1) :
    μ {ω | (∃ t ≤ H, a ≤ σ * rowCont hB H f t ω) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V}
      ≤ ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V / 2)) := by
  let E := {ω | (∃ t ≤ H, a ≤ σ * rowCont hB H f t ω) ∧
    sourceEnergy H f ω ≤ ENNReal.ofReal V}
  have key : ∀ ε : ℝ, 0 < ε → μ E ≤
      ENNReal.ofReal (Real.exp (-l * (a - ε) + l ^ 2 * V / 2)) := by
    intro ε hε
    let A : ℕ → Set Ω := fun n ↦ {ω | (∃ t ≤ H,
      a - ε ≤ σ * rowApprox hB H f n t ω) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V}
    have hA : ∀ n, μ (A n) ≤
        ENNReal.ofReal (Real.exp (-l * (a - ε) + l ^ 2 * V / 2)) :=
      fun n ↦ finite_exp_bound hB H f (fastSources hB H f n) (a - ε) hV hl hσ
    have hev : E ≤ᵐ[μ] ⋃ N : ℕ, ⋂ n ≥ N, A n := by
      filter_upwards [rowApprox_ae_uniform hB H f] with ω hω hE
      obtain ⟨⟨t, ht, hat⟩, hQ⟩ := hE
      have hv : Tendsto (fun n ↦ σ * rowApprox hB H f n t ω) atTop
          (𝓝 (σ * rowCont hB H f t ω)) := by
        simpa only [rowCont, min_eq_left ht] using
          (hω.1.tendsto_at ht).const_mul σ
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hv.eventually (lt_mem_nhds (show a - ε < σ * rowCont hB H f t ω by linarith)))
      exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn ↦ ⟨⟨t, ht, (hN n hn).le⟩, hQ⟩⟩
    have hm : Monotone fun N : ℕ ↦ ⋂ n ≥ N, A n := fun N M hNM ↦
      biInter_subset_biInter_left fun n hn ↦ hNM.trans hn
    calc μ E ≤ μ (⋃ N : ℕ, ⋂ n ≥ N, A n) := measure_mono_ae hev
      _ = ⨆ N : ℕ, μ (⋂ n ≥ N, A n) := hm.directed_le.measure_iUnion
      _ ≤ _ := iSup_le fun N ↦ (measure_mono (biInter_subset_of_mem (le_refl N))).trans (hA N)
  have hr : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (Real.exp (-l * (a - 1 / ((n : ℝ) + 1)) + l ^ 2 * V / 2))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-l * a + l ^ 2 * V / 2)))) := by
    apply ENNReal.tendsto_ofReal
    apply Real.continuous_exp.continuousAt.tendsto.comp
    simpa using (((tendsto_const_nhds (x := a)).sub hr).const_mul (-l)).add_const
      (l ^ 2 * V / 2)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ key _ (by positivity))

theorem row_exp_bound_abs (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) {a V : ℝ} (ha : 0 < a) (hV : 0 < V) :
    μ {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V}
      ≤ ENNReal.ofReal (2 * Real.exp (-a ^ 2 / (2 * V))) := by
  have hl : 0 < a / V := div_pos ha hV
  have he : -(a / V) * a + (a / V) ^ 2 * V / 2 = -a ^ 2 / (2 * V) := by
    field_simp
    ring
  have h1 := row_exp_bound hB H f a hV.le hl (σ := 1) (by simp)
  have h2 := row_exp_bound hB H f a hV.le hl (σ := -1) (by simp)
  rw [he] at h1 h2
  have hs : {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V} ⊆
      {ω | (∃ t ≤ H, a ≤ 1 * rowCont hB H f t ω) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} ∪
      {ω | (∃ t ≤ H, a ≤ -1 * rowCont hB H f t ω) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} := by
    rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
    rcases le_or_gt 0 (rowCont hB H f t ω) with h | h
    · exact Or.inl ⟨⟨t, ht, by simpa only [one_mul, abs_of_nonneg h] using hat⟩, hQ⟩
    · exact Or.inr ⟨⟨t, ht, by simpa only [neg_one_mul, abs_of_neg h] using hat⟩, hQ⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact add_le_add h1 h2

/-- A zero bracket permits no nonzero excursion, including a zero allowance. -/
theorem row_zero_energy (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) :
    μ {ω | (∃ t ≤ H, 0 < |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0} = 0 := by
  have small : ∀ a : ℝ, 0 < a →
      μ {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0} = 0 := by
    intro a ha
    let E := {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0}
    have hle : ∀ n : ℕ, μ E ≤ ENNReal.ofReal (2 * Real.exp (-((n : ℝ) + 1) * a)) := by
      intro n
      have h1 := row_exp_bound hB H f a (V := 0) le_rfl
        (l := (n : ℝ) + 1) (by positivity) (σ := 1) (by simp)
      have h2 := row_exp_bound hB H f a (V := 0) le_rfl
        (l := (n : ℝ) + 1) (by positivity) (σ := -1) (by simp)
      have hs : E ⊆ {ω | (∃ t ≤ H, a ≤ 1 * rowCont hB H f t ω) ∧
          sourceEnergy H f ω ≤ ENNReal.ofReal 0} ∪
          {ω | (∃ t ≤ H, a ≤ -1 * rowCont hB H f t ω) ∧
          sourceEnergy H f ω ≤ ENNReal.ofReal 0} := by
        rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
        rcases le_or_gt 0 (rowCont hB H f t ω) with h | h
        · exact Or.inl ⟨⟨t, ht, by simpa only [one_mul, abs_of_nonneg h] using hat⟩,
            by simp [hQ]⟩
        · exact Or.inr ⟨⟨t, ht, by simpa only [neg_one_mul, abs_of_neg h] using hat⟩,
            by simp [hQ]⟩
      have hp := (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
      have hp' : μ E ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * a)) +
          ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * a)) := by
        simpa only [mul_zero, zero_div, add_zero] using hp
      simpa only [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← two_mul] using hp'
    have hv : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) * a) atTop atBot := by
      have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
          tendsto_natCast_atTop_atTop
      convert tendsto_neg_atTop_atBot.comp (hn.atTop_mul_const ha) using 1
      funext n
      simp only [Function.comp_apply, neg_mul]
    have hz := ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp hv).const_mul 2)
    simp only [mul_zero, ENNReal.ofReal_zero] at hz
    exact le_antisymm (ge_of_tendsto hz (Eventually.of_forall hle)) bot_le
  have hs : {ω | (∃ t ≤ H, 0 < |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0} ⊆
      ⋃ n : ℕ, {ω | (∃ t ≤ H, 1 / ((n : ℝ) + 1) ≤ |rowCont hB H f t ω|) ∧
        sourceEnergy H f ω = 0} := by
    rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
    have hv := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hat)
    obtain ⟨n, hn⟩ := hv.exists
    exact mem_iUnion.mpr ⟨n, ⟨⟨t, ht, hn.le⟩, hQ⟩⟩
  exact measure_mono_null hs (measure_iUnion_null fun n ↦ small _ (by positivity))

/-- The original-row excursion price, with its exact zero-bracket endpoint. -/
def rowPrice (a V : ℝ) : ℝ := if V = 0 then 0 else 2 * Real.exp (-a ^ 2 / (2 * V))

theorem row_bracket_tail (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) {a V : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a)
    (hpos : V ≠ 0 → 0 < a) :
    μ.real {ω | (∃ t ≤ H, a < |rowCont hB H f t ω|) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V} ≤ rowPrice a V := by
  by_cases h0 : V = 0
  · have hs : {ω | (∃ t ≤ H, a < |rowCont hB H f t ω|) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} ⊆
        {ω | (∃ t ≤ H, 0 < |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0} := by
      rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
      exact ⟨⟨t, ht, ha.trans_lt hat⟩, by simpa [h0] using hQ⟩
    have hz := measure_mono_null hs (row_zero_energy hB H f)
    change (μ _).toReal ≤ rowPrice a V
    rw [hz]
    simp [rowPrice, h0]
  · have hs : {ω | (∃ t ≤ H, a < |rowCont hB H f t ω|) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} ⊆
        {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} := by
      rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
      exact ⟨⟨t, ht, hat.le⟩, hQ⟩
    have hp := (measure_mono hs).trans (row_exp_bound_abs hB H f (hpos h0)
      (lt_of_le_of_ne hV (Ne.symm h0)))
    simpa only [rowPrice, ite_eq_right h0, measureReal_def,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-a ^ 2 / (2 * V)))] using
      ENNReal.toReal_mono (by finiteness) hp

/-- The closed-crossing version for a positive allowance, including zero energy. -/
theorem row_bracket_tail_le (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) {a V : ℝ} (hV : 0 ≤ V) (ha : 0 < a) :
    μ.real {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧
      sourceEnergy H f ω ≤ ENNReal.ofReal V} ≤ rowPrice a V := by
  by_cases h0 : V = 0
  · have hs : {ω | (∃ t ≤ H, a ≤ |rowCont hB H f t ω|) ∧
        sourceEnergy H f ω ≤ ENNReal.ofReal V} ⊆
        {ω | (∃ t ≤ H, 0 < |rowCont hB H f t ω|) ∧ sourceEnergy H f ω = 0} := by
      rintro ω ⟨⟨t, ht, hat⟩, hQ⟩
      exact ⟨⟨t, ht, ha.trans_le hat⟩, by simpa [h0] using hQ⟩
    have hz := measure_mono_null hs (row_zero_energy hB H f)
    change (μ _).toReal ≤ rowPrice a V
    rw [hz]
    simp [rowPrice, h0]
  · have hp := row_exp_bound_abs hB H f ha (lt_of_le_of_ne hV (Ne.symm h0))
    simpa only [rowPrice, ite_eq_right h0, measureReal_def,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp (-a ^ 2 / (2 * V)))] using
      ENNReal.toReal_mono (by finiteness) hp

end
end MindFormal.CountableScopeRepair
