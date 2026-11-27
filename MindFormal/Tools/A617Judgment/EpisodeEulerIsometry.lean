import MindFormal.Tools.A617Judgment.EpisodeEuler
set_option linter.style.header false

/-! The finite marked-clock isometry and its explicit uniform coefficient
bound. Disjoint singleton marks pay their total intensity once. -/
namespace MindFormal.A617Judgment.Episodes.Euler
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open scoped NNReal ENNReal BigOperators

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure M} [IsFiniteMeasure ν]

omit [Fintype M] [MeasurableSingletonClass M] in
theorem intensity_bin {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n)
    (m : M) (i : Fin n) :
    (referenceIntensity ν
      (Ioc (partition H n i.castSucc) (partition H n i.succ) ×ˢ {m})).toReal =
      H/n*(ν {m}).toReal := by
  have hi : Ioc (partition H n i.castSucc) (partition H n i.succ) ⊆ Ici (0 : ℝ) :=
    fun t ht ↦ (partition_nonneg hH hn i.castSucc).trans ht.1.le
  have hw : partition H n i.succ-partition H n i.castSucc = H/n := by
    simp only [partition,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  unfold referenceIntensity
  rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hi,Real.volume_Ioc,hw,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hH.le (Nat.cast_nonneg n))]

theorem integral_isometry (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    (ψ : M → Ω → ℝ → ℝ) (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (integral N ℱ ψ b hb ha hH hn H ω) ^ 2 ∂P =
      ∑ m, ∑ i : Fin n, H/n*(ν {m}).toReal *
        ∫ ω, (ψ m ω (partition H n i.castSucc)) ^ 2 ∂P := by
  classical
  let e := (Fintype.equivFin M).symm
  have hh := stepIntegral_multimark_isometry N ℱ hℱ hH
    (partition H n) (partition_zero H n) (partition_last H hn).le (partition_strict hH hn)
    (fun k ↦ {e k}) (fun _ ↦ measurableSet_singleton _)
    (fun _ ↦ measure_ne_top ν _)
    (fun k l hkl ↦ Set.disjoint_singleton.2 (e.injective.ne hkl))
    (fun i k ω ↦ ψ (e k) ω (partition H n i.castSucc))
    (fun i k ↦ ⟨b,fun ω ↦ hb (e k) ω _⟩)
    (fun i k ↦ (ha (e k) _).mono (ℱ.le _) le_rfl)
    (fun i k ↦ (ha (e k) _).stronglyMeasurable)
  calc
    _ = ∫ ω, (∑ k : Fin (Fintype.card M), ∑ i : Fin n,
        ψ (e k) ω (partition H n i.castSucc) *
          N.compensated (Ioc (partition H n i.castSucc)
            (partition H n i.succ) ×ˢ {e k}) ω) ^ 2 ∂P := by
      apply MeasureTheory.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      dsimp only
      rw [integral_full N ℱ ψ b hb ha hH hn]
      congr 1
      exact (e.sum_comp (fun m ↦ ∑ i : Fin n,
        ψ m ω (partition H n i.castSucc) *
          N.compensated (Ioc (partition H n i.castSucc) (partition H n i.succ) ×ˢ {m}) ω)).symm
    _ = ∑ k : Fin (Fintype.card M), ∑ i : Fin n,
        (referenceIntensity ν (Ioc (partition H n i.castSucc)
          (partition H n i.succ) ×ˢ {e k})).toReal *
          ∫ ω, (ψ (e k) ω (partition H n i.castSucc)) ^ 2 ∂P := hh
    _ = _ := by
      simp_rw [intensity_bin hH hn]
      exact e.sum_comp (fun m ↦ ∑ i : Fin n, H/n*(ν {m}).toReal *
        ∫ ω, (ψ m ω (partition H n i.castSucc)) ^ 2 ∂P)

theorem integral_second_moment_le (N : PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    (ψ : M → Ω → ℝ → ℝ) (b : ℝ) (hb : ∀ m ω t, |ψ m ω t| ≤ b)
    (ha : ∀ m t, Measurable[ℱ t] (fun ω ↦ ψ m ω t))
    {H : ℝ} (hH : 0 < H) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (integral N ℱ ψ b hb ha hH hn H ω) ^ 2 ∂P ≤
      H*(ν univ).toReal*b ^ 2 := by
  have hc : ∀ m t, ∫ ω, (ψ m ω t) ^ 2 ∂P ≤ b ^ 2 := by
    intro m t
    have hh := integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun ω : Ω ↦ sq_nonneg (ψ m ω t)))
      (integrable_const (b ^ 2) : Integrable (fun _ : Ω ↦ b ^ 2) P)
      (Filter.Eventually.of_forall (fun ω ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (ψ m ω t)) (hb m ω t) 2))
    simpa [Measure.real] using hh
  rw [integral_isometry N ℱ hℱ ψ b hb ha hH hn]
  calc
    _ ≤ ∑ m, ∑ _ : Fin n, H/n*(ν {m}).toReal*b ^ 2 := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hc m _) (by positivity)
    _ = H*(ν univ).toReal*b ^ 2 := by
      have hs : ∑ m : M, (ν {m}).toReal = (ν univ).toReal := by
        rw [← ENNReal.toReal_sum (fun m _ ↦ measure_ne_top ν {m})]
        simp
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp_rw [show ∀ m : M, (n : ℝ)*(H/n*(ν {m}).toReal*b ^ 2) =
        H*(ν {m}).toReal*b ^ 2 from fun m ↦ by field_simp]
      rw [← Finset.sum_mul,← Finset.mul_sum,hs]

end
end MindFormal.A617Judgment.Episodes.Euler
