import MindFormal.Tools.A617Settling.ClippedApprox
import MindFormal.Tools.GroupsWorld.EnergyStability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Convergence of actual joint energies and their uniform finite-grid price. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype J] in
def finiteRow [Finite J] (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    OriginalRow ℱ μ T J :=
  ⟨f, @Memℓp.all J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
    (fun _ ↦ inferInstance) inferInstance f⟩

omit [IsProbabilityMeasure μ] in
theorem finiteRow_eq_sum (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    finiteRow T f = ∑ j, @lp.single J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T))
      (fun _ ↦ inferInstance) (Classical.decEq J) 2 j (f j) := by
  let : ∀ _ : J, AddCommMonoid (Lp ℝ 2 (predMeasure ℱ μ T)) := fun _ ↦ inferInstance
  apply Subtype.ext
  simpa only [finiteRow, lp.coeFn_sum, lp.coeFn_single] using
    (Finset.univ_sum_single f).symm

omit [IsProbabilityMeasure μ] in
theorem finiteRow_norm_le (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖finiteRow T f‖ ≤ ∑ j, ‖f j‖ := by
  rw [finiteRow_eq_sum]
  exact (norm_sum_le _ _).trans_eq (by
    congr 1
    ext j
    exact @lp.norm_single J (fun _ : J ↦ Lp ℝ 2 (predMeasure ℱ μ T)) 2
      (fun _ ↦ inferInstance) (Classical.decEq J)
      (by norm_num : (0 : ℝ≥0∞) < 2) j (f j))

omit [Fintype J] [IsProbabilityMeasure μ] in
theorem finiteRow_tendsto [Finite J] (T : ℝ≥0)
    (f : ℕ → J → Lp ℝ 2 (predMeasure ℱ μ T)) (g : J → Lp ℝ 2 (predMeasure ℱ μ T))
    (hf : ∀ j, Tendsto (fun n ↦ f n j) atTop (𝓝 (g j))) :
    Tendsto (fun n ↦ finiteRow T (f n)) atTop (𝓝 (finiteRow T g)) := by
  let := Fintype.ofFinite J
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he n : finiteRow T (f n) - finiteRow T g = finiteRow T (fun j ↦ f n j - g j) := by
    apply Subtype.ext
    rfl
  simp_rw [he]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ finiteRow_norm_le T _)
  simpa only [sub_self, norm_zero, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ ↦ ((hf j).sub
      (show Tendsto (fun _ : ℕ ↦ g j) atTop (𝓝 (g j)) from tendsto_const_nhds)).norm)

omit [Fintype J] in
theorem rowEnergy_tendsto [Countable J] {T : ℝ≥0} (f : ℕ → OriginalRow ℱ μ T J)
    (g : OriginalRow ℱ μ T J) (hf : Tendsto f atTop (𝓝 g)) (t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ rowEnergyPath (f n) t) atTop (rowEnergyPath g t) := by
  have ht : Tendsto (fun n ↦ ∫ ω, |rowEnergyPath (f n) t ω - rowEnergyPath g t ω| ∂μ)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ rowEnergyPath_L1_stability (f n) g t)
    have hc : Tendsto (fun _ : ℕ ↦ g) atTop (𝓝 g) := tendsto_const_nhds
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hf.sub hc).norm.mul (hf.add hc).norm)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he n : eLpNorm (rowEnergyPath (f n) t - rowEnergyPath g t) 1 μ =
      ENNReal.ofReal (∫ ω, |rowEnergyPath (f n) t ω - rowEnergyPath g t ω| ∂μ) := by
    have hi := (rowEnergyPath_integrable (f n) t).sub (rowEnergyPath_integrable g t)
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rfl
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

theorem gridBracket_nonneg (V : J → SimpleProcess ℝ ℱ) (T : ℝ≥0)
    (D : Finset ℝ≥0) (n : ℕ) (ω : Ω) :
    0 ≤ BrownianFiltration.gridBracket (bandTime V T D) (bandValue V T D) n ω := by
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (sub_nonneg.mpr (by exact_mod_cast gridOf.mono (bandGrid_nonempty V T D) (Nat.le_succ k)))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem finiteSimple_energy (T : ℝ≥0) (V : J → bdd ℱ T) (D : Finset ℝ≥0) :
    rowEnergyPath (finiteRow T (fun j ↦ emb μ T (V j))) T =ᵐ[μ]
      BrownianFiltration.gridBracket (bandTime (fun j ↦ (V j).val) T D)
        (bandValue (fun j ↦ (V j).val) T D) ((bandGrid (fun j ↦ (V j).val) T D).card - 1) := by
  let β : ℝ≥0 × Ω → ℝ := fun z ↦ ∑ j, (V j).val z.1 z.2 ^ 2
  have hβ : Measurable[ℱ.predictable] β := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact Finset.measurable_sum _ fun j _ ↦ ((V j).val.isStronglyPredictable.measurable).pow_const 2
  have he : rowEnergyDensity (finiteRow T (fun j ↦ emb μ T (V j))) =ᵐ[predMeasure ℱ μ T] β := by
    filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_emb T (V j)] with z hz
    rw [rowEnergyDensity_eq, tsum_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2) (hz j)
  have hd := driftPath_congr_pred T (rowEnergyDensity_measurable _) hβ he
  filter_upwards [hd] with ω hω
  change driftPath _ T T ω = _
  rw [hω]
  change (∫ s in Ioc 0 (min T T), β (s,ω) ∂MathFin.ItoIntegralL2.timeMeasure) = _
  rw [min_self, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    ((hβ.mono ℱ.predictable_le_prod le_rfl).comp measurable_prodMk_right).aestronglyMeasurable]
  have hsq := lintegral_simple_sq (fun j ↦ (V j).val) T D
    (k := (bandGrid (fun j ↦ (V j).val) T D).card - 1) le_rfl ω
  rw [bandTime_last] at hsq
  have hp (s : ℝ≥0) : ENNReal.ofReal (β (s,ω)) = ∑ j, ‖(V j).val s ω‖ₑ ^ 2 := by
    change ENNReal.ofReal (∑ j, (V j).val s ω ^ 2) = _
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  change (∫⁻ s in Ioc 0 T, ENNReal.ofReal (β (s,ω))
    ∂MathFin.ItoIntegralL2.timeMeasure).toReal = _
  simp_rw [hp]
  rw [hsq, ENNReal.toReal_ofReal (gridBracket_nonneg _ _ _ _ _)]

theorem gridBracket_bound (V : J → SimpleProcess ℝ ℱ) (T : ℝ≥0) (D : Finset ℝ≥0)
    {K : ℝ} (hK : 0 ≤ K) (hV : ∀ j t ω, |V j t ω| ≤ K) (ω : Ω) :
    BrownianFiltration.gridBracket (bandTime V T D) (bandValue V T D)
      ((bandGrid V T D).card - 1) ω ≤ (T : ℝ) * (Fintype.card J : ℝ) * K ^ 2 := by
  let g := bandTime V T D
  let N := (bandGrid V T D).card - 1
  have hm : Monotone g := gridOf.mono (bandGrid_nonempty V T D)
  have hb (k : ℕ) (hk : k < N) : ∑ j, bandValue V T D k ω j ^ 2 ≤
      (Fintype.card J : ℝ) * K ^ 2 := by
    calc
      _ ≤ ∑ _j : J, K ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have ht : g (k + 1) ∈ Ioc (g k) (g (k + 1)) :=
          ⟨gridOf.lt_succ (bandGrid_nonempty V T D) hk, le_rfl⟩
        have hh := hV j (g (k + 1)) ω
        rw [simple_eq_bandValue V T D hk ht ω j] at hh
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr hh
      _ = _ := by simp
  change (∑ k ∈ Finset.range N, ((g (k+1) : ℝ) - g k) * ∑ j, bandValue V T D k ω j ^ 2) ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range N, ((g (k+1) : ℝ) - g k) * ((Fintype.card J : ℝ) * K ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hb k (Finset.mem_range.mp hk))
        (sub_nonneg.mpr (by exact_mod_cast hm (Nat.le_succ k)))
    _ = ((g N : ℝ) - g 0) * ((Fintype.card J : ℝ) * K ^ 2) := by
      rw [← Finset.sum_mul]
      congr 1
      exact Finset.sum_range_sub (fun k ↦ (g k : ℝ)) N
    _ = _ := by simp only [g, N, bandTime_last, bandTime_zero, NNReal.coe_zero, sub_zero]; ring

end
end MindFormal.A617Settling
