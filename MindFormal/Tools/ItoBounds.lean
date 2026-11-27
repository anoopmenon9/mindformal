import MindFormal.Tools.ItoMartingale
import MindFormal.Tools.MartingaleMaximal
set_option linter.style.header false

/-!
The stray bound and the moment bound on the multi-source integral of `ItoFiltration`. Let the
squares of the integrand's entries sum to at most `σ̄²`. The continuous version `M` of the vector
integral `Σₖ ∫₀^{t∧T} fₖ dBᵏ` exceeds `c > 0` in absolute value by time `H` with chance at most
`H σ̄²/c²`, and over finitely many coordinates with chance at most the sum of theirs; with these
as its `stray` and `failure`, the vector integral is a `NoiseDriver` whose failure is a function of
the horizon, the levels and the bounds `σ̄` alone. For `X = X₀ + ∫₀ᵗ b ds + M` with `|b| ≤ b̄`,
`E[(sup_{t≤H} |X_t|)²] ≤ 3 (E[X₀²] + (b̄H)² + 4 H σ̄²)`. Both rest on the stopped isometry and the
martingale property (`ItoMartingale`) and on the maximal inequalities for a martingale with almost
surely continuous paths (`MartingaleMaximal`).
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-! ### The second moment at the horizon -/

/-- The continuous version of the vector integral is square-integrable at `H`, with second moment
at most `H σ̄²` when the squares of the integrand's entries sum to at most `σ̄²`. -/
theorem itoVecCont_second_moment [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) (H : ℝ≥0) :
    MemLp (itoVecCont B T f H) 2 μ ∧ ∫ ω, itoVecCont B T f H ω ^ 2 ∂μ ≤ H * σ ^ 2 := by
  have hL : itoVecCont B T f H =ᵐ[μ] ⇑(∑ j, itoAt hB j T (min H T) (f j)) :=
    ((itoVecCont_spec hB T f).2.2.2 H).trans (Lp.coeFn_fun_finsetSum _ _).symm
  refine ⟨(Lp.memLp _).ae_eq hL.symm, ?_⟩
  have hnorm : ∫ ω, itoVecCont B T f H ω ^ 2 ∂μ = ‖∑ j, itoAt hB j T (min H T) (f j)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hL] with ω hω
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hnorm, itoVecAt_norm_sq]
  refine (sum_norm_cut_sq_le T (min H T) f hf).trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ?_) (sq_nonneg σ))
  exact_mod_cast min_le_left H T

/-! ### The stray bound -/

/-- **The stray bound, one coordinate.** When the squares of the integrand's entries sum to at most
`σ̄²`, the continuous version of the vector integral exceeds `c > 0` in absolute value at some time
of `[0,H]` with chance at most `H σ̄²/c²`. -/
theorem itoVecCont_stray [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) (H : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ t ≤ H, c < |itoVecCont B T f t ω|} ≤ H * σ ^ 2 / c ^ 2 := by
  obtain ⟨hL2, hmom⟩ := itoVecCont_second_moment hB T f hf H
  exact (martingale_stray (itoVecCont_martingale hB T f) (itoVecCont_spec hB T f).1 H hL2
    hc).trans (div_le_div_of_nonneg_right hmom (sq_nonneg c))

/-- The stray bound with a closed threshold: the continuous version of the vector integral reaches
`c > 0` in absolute value at some time of `[0,H]` with chance at most `H σ̄²/c²`. -/
theorem itoVecCont_stray_closed [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) (H : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ t ≤ H, c ≤ |itoVecCont B T f t ω|} ≤ H * σ ^ 2 / c ^ 2 := by
  have hg : ContinuousAt (fun x : ℝ ↦ (H : ℝ) * σ ^ 2 / x ^ 2) c :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hc.ne')
  apply ge_of_tendsto (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio c)))
  filter_upwards [Ioo_mem_nhdsLT hc] with x hx
  have hsub : {ω | ∃ t ≤ H, c ≤ |itoVecCont B T f t ω|}
      ⊆ {ω | ∃ t ≤ H, x < |itoVecCont B T f t ω|} := by
    rintro ω ⟨t, ht, h⟩
    exact ⟨t, ht, hx.2.trans_le h⟩
  exact (measureReal_mono hsub).trans (itoVecCont_stray hB T f hf H hx.1)

/-- **The stray bound, finitely many coordinates**, in the form of the noise interface's `stray`:
when the squares of coordinate `i`'s entries sum to at most `σ̄ᵢ²`, some coordinate exceeds its
level `cᵢ > 0` at some time of `[0,H]` with chance at most `Σᵢ H σ̄ᵢ²/cᵢ²`. -/
theorem itoVecCont_stray_coords {I : Type*} [Fintype I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T))
    {σ : I → ℝ} (hf : ∀ i, ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f i k z) ^ 2 ≤ σ i ^ 2) (H : ℝ≥0)
    {c : I → ℝ} (hc : ∀ i, 0 < c i) :
    μ.real {ω | ¬ ∀ t, t ≤ H → ∀ i, |itoVecCont B T (f i) t ω| ≤ c i}
      ≤ ∑ i, H * σ i ^ 2 / c i ^ 2 := by
  have hsub : {ω | ¬ ∀ t, t ≤ H → ∀ i, |itoVecCont B T (f i) t ω| ≤ c i}
      ⊆ ⋃ i, {ω | ∃ t ≤ H, c i < |itoVecCont B T (f i) t ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨t, ht, i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, t, ht, hi⟩
  exact (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ ↦ itoVecCont_stray hB T (f i) (hf i) H (hc i)))

/-- **The vector integral as a noise driver.** Coordinate `i` of the path is the continuous version
of `Σₖ ∫₀^{t∧T} f i k dBᵏ`, the squares of whose entries sum to at most `σ̄ᵢ²`. Its paths are
continuous almost surely, zero at time `0` and adapted; for any allowance positive at positive
levels, its failure is `Σᵢ H σ̄ᵢ² / allow(a)ᵢ²`, a function of the horizon `H`, the levels `a` and
the bounds `σ̄` alone. -/
def itoDriver {I : Type*} [Fintype I] [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T))
    (σ : I → ℝ) (hf : ∀ i, ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f i k z) ^ 2 ≤ σ i ^ 2)
    (allow : (J → ℝ) → I → ℝ) (hallow : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i) :
    NoiseDriver μ ℱ I J where
  path t ω i := itoVecCont B T (f i) t ω
  continuous := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (itoVecCont_spec hB T (f i)).1] with ω hω
    exact continuous_pi hω
  zero := Eventually.of_forall fun ω ↦ funext fun i ↦ (itoVecCont_spec hB T (f i)).2.1 ω
  adapted i := (itoVecCont_spec hB T (f i)).2.2.1
  allow := allow
  failure H a := ∑ i, H * σ i ^ 2 / allow a i ^ 2
  stray H a ha := itoVecCont_stray_coords hB T f hf H (hallow a ha)

/-! ### The moment bound -/

/-- `(a + b + c)² ≤ 3 (a² + b² + c²)` in `ℝ≥0∞`. -/
theorem add_three_sq_le (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  lift c to ℝ≥0 using hc
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((a : ℝ) - c)]

/-- For a square-integrable `Y`, `∫⁻ ‖Y‖ₑ² = E[Y²]`. -/
theorem lintegral_enorm_sq {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hY.integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **The moment bound.** Let `X t = X₀ + ∫₀ᵗ b ds + M t` almost surely for every `t ≤ H`, where
`M` is the continuous version of the vector integral, the squares of whose entries sum to at most
`σ̄²`, `X₀` is square-integrable and `|b| ≤ b̄`. Then
`E[(sup_{t≤H} |X_t|)²] ≤ 3 (E[X₀²] + (b̄H)² + 4 H σ̄²)`. -/
theorem moment_bound [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) {X₀ : Ω → ℝ} (hX₀ : MemLp X₀ 2 μ)
    {b : ℝ → Ω → ℝ} {bb : ℝ} (hb : ∀ s ω, |b s ω| ≤ bb) {X : ℝ≥0 → Ω → ℝ} (H : ℝ≥0)
    (hX : ∀ᵐ ω ∂μ, ∀ t ≤ H, X t ω = X₀ ω + (∫ s in (0 : ℝ)..t, b s ω) + itoVecCont B T f t ω) :
    ∫⁻ ω, (⨆ t ≤ H, ‖X t ω‖ₑ) ^ 2 ∂μ
      ≤ ENNReal.ofReal (3 * (∫ ω, X₀ ω ^ 2 ∂μ + (bb * H) ^ 2 + 4 * (H * σ ^ 2))) := by
  obtain ⟨ω₀, -⟩ := hX.exists
  have hbb : 0 ≤ bb := (abs_nonneg _).trans (hb 0 ω₀)
  have hbH : 0 ≤ bb * H := mul_nonneg hbb (NNReal.coe_nonneg H)
  obtain ⟨hL2, hmom⟩ := itoVecCont_second_moment hB T f hf H
  have hpt : ∀ᵐ ω ∂μ, (⨆ t ≤ H, ‖X t ω‖ₑ) ^ 2
      ≤ 3 * (‖X₀ ω‖ₑ ^ 2 + ENNReal.ofReal (bb * H) ^ 2
        + (⨆ t ≤ H, ‖itoVecCont B T f t ω‖ₑ) ^ 2) := by
    filter_upwards [hX] with ω hω
    refine le_trans (pow_le_pow_left₀ zero_le (iSup₂_le fun t ht ↦ ?_) 2) (add_three_sq_le _ _ _)
    rw [hω t ht]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add le_rfl ?_))
      (le_iSup₂ (f := fun t (_ : t ≤ H) ↦ ‖itoVecCont B T f t ω‖ₑ) t ht))
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((intervalIntegral.norm_integral_le_of_norm_le_const
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact hb s ω).trans ?_)
    rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hbb
  have hX₀m : AEMeasurable (fun ω ↦ ‖X₀ ω‖ₑ ^ 2) μ :=
    (hX₀.aestronglyMeasurable.enorm.pow_const 2)
  calc ∫⁻ ω, (⨆ t ≤ H, ‖X t ω‖ₑ) ^ 2 ∂μ
      ≤ ∫⁻ ω, 3 * (‖X₀ ω‖ₑ ^ 2 + ENNReal.ofReal (bb * H) ^ 2
          + (⨆ t ≤ H, ‖itoVecCont B T f t ω‖ₑ) ^ 2) ∂μ := lintegral_mono_ae hpt
    _ = 3 * (∫⁻ ω, ‖X₀ ω‖ₑ ^ 2 ∂μ + ENNReal.ofReal (bb * H) ^ 2
          + ∫⁻ ω, (⨆ t ≤ H, ‖itoVecCont B T f t ω‖ₑ) ^ 2 ∂μ) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (hX₀m.add_const _),
          lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 3 * (ENNReal.ofReal (∫ ω, X₀ ω ^ 2 ∂μ) + ENNReal.ofReal ((bb * H) ^ 2)
          + 4 * ENNReal.ofReal (H * σ ^ 2)) := by
        rw [lintegral_enorm_sq hX₀, ENNReal.ofReal_pow hbH]
        gcongr
        refine (martingale_sup_sq (itoVecCont_martingale hB T f) (itoVecCont_spec hB T f).1
          H).trans ?_
        rw [lintegral_enorm_sq hL2]
        gcongr
    _ = ENNReal.ofReal (3 * (∫ ω, X₀ ω ^ 2 ∂μ + (bb * H) ^ 2 + 4 * (H * σ ^ 2))) := by
        have h0 : 0 ≤ ∫ ω, X₀ ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
        have h1 : 0 ≤ 4 * (H * σ ^ 2) := by positivity
        have e : ENNReal.ofReal (3 * (∫ ω, X₀ ω ^ 2 ∂μ + (bb * H) ^ 2 + 4 * (H * σ ^ 2)))
            = 3 * (ENNReal.ofReal (∫ ω, X₀ ω ^ 2 ∂μ) + ENNReal.ofReal ((bb * H) ^ 2)
              + 4 * ENNReal.ofReal (H * σ ^ 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
            ENNReal.ofReal_add (add_nonneg h0 (sq_nonneg _)) h1,
            ENNReal.ofReal_add h0 (sq_nonneg _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
        exact e.symm

/-! ### The test: an integrand reading two sources and the start -/

/-- **The test.** On one filtration carrying two different sources `j₁ ≠ j₂`, take a start `x₀`
known at time `0` with `|x₀| ≤ K`, measurable `σ` with `|σ| ≤ C`, any `β` with `|β| ≤ D`, and the
integrand `φ(t, ω) = 1_{(a,b]}(t) · σ(B^{j₁}_a(ω), B^{j₂}_a(ω), x₀(ω))`, which reads both sources
and the start. Integrated against every source, the continuous version `M` of `Σₖ ∫₀^{t∧T} φ dBᵏ`
exceeds `c > 0` in absolute value by time `H` with chance at most `H |J| C²/c²`; and
`X t = x₀ + ∫₀ᵗ β(B^{j₁}_a, B^{j₂}_a, x₀) ds + M t`, whose drift reads the same, has
`E[(sup_{t≤H} |X_t|)²] ≤ 3 (K² + (DH)² + 4 H |J| C²)`. -/
theorem bounds_two_sources_and_start [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {j₁ j₂ : J} (h12 : j₁ ≠ j₂) {x₀ : Ω → ℝ}
    (hx₀ : Measurable[ℱ 0] x₀) {K : ℝ} (hK : ∀ ω, |x₀ ω| ≤ K) {σ β : ℝ × ℝ × ℝ → ℝ}
    (hσ : Measurable σ) {C D : ℝ} (hC : ∀ x, |σ x| ≤ C) (hD : ∀ x, |β x| ≤ D) {a b T : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) :
    ∃ φ : Lp ℝ 2 (predMeasure ℱ μ T),
      (φ : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ T]
        (fun z ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1
          * σ (B j₁ a z.2, B j₂ a z.2, x₀ z.2)) ∧
      (∀ (H : ℝ≥0) {c : ℝ}, 0 < c →
        μ.real {ω | ∃ t ≤ H, c < |itoVecCont B T (fun _ ↦ φ) t ω|}
          ≤ H * (Fintype.card J * C ^ 2) / c ^ 2) ∧
      (∀ H : ℝ≥0, ∫⁻ ω, (⨆ t ≤ H, ‖x₀ ω + (∫ _ in (0 : ℝ)..t, β (B j₁ a ω, B j₂ a ω, x₀ ω))
          + itoVecCont B T (fun _ ↦ φ) t ω‖ₑ) ^ 2 ∂μ
        ≤ ENNReal.ofReal (3 * (K ^ 2 + (D * H) ^ 2 + 4 * (H * (Fintype.card J * C ^ 2))))) := by
  obtain ⟨φ, hφ, -, -⟩ := two_sources_and_start hB h12 hx₀ hσ hC (μ := μ) hab hbT
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set S := Real.sqrt (Fintype.card J) * C
  have hS : S ^ 2 = Fintype.card J * C ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ _k : J, (φ z) ^ 2 ≤ S ^ 2 := by
    filter_upwards [hφ] with z hz
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hS]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hz, ← sq_abs, ← sq_abs C, abs_of_nonneg hC0]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul]
    calc |(Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1| * |σ (B j₁ a z.2, B j₂ a z.2, x₀ z.2)|
        ≤ 1 * C := by
          gcongr
          · by_cases h : z.1 ∈ Set.Ioc a b <;> simp [h]
          · exact hC _
      _ = C := one_mul C
  have hx₀2 : MemLp x₀ 2 μ :=
    MemLp.of_bound (hx₀.mono (ℱ.le 0) le_rfl).aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK ω)
  refine ⟨φ, hφ, fun H c hc ↦ ?_, fun H ↦ ?_⟩
  · rw [← hS]
    exact itoVecCont_stray hB T (fun _ ↦ φ) hf H hc
  · have hm := moment_bound hB T (fun _ ↦ φ) hf hx₀2
      (b := fun _ ω ↦ β (B j₁ a ω, B j₂ a ω, x₀ ω)) (fun _ ω ↦ hD _) H
      (ae_of_all _ fun ω t _ ↦ rfl)
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    have hK2 : ∫ ω, x₀ ω ^ 2 ∂μ ≤ K ^ 2 := by
      calc ∫ ω, x₀ ω ^ 2 ∂μ ≤ ∫ _, K ^ 2 ∂μ :=
            integral_mono hx₀2.integrable_sq (integrable_const _) fun ω ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK ω) 2
        _ = K ^ 2 := by simp
    rw [hS]
    linarith
end ItoFiltration
end
end MindFormal
