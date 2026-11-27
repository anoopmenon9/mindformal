import MindFormal.Tools.BrownianMaximal
import BrownianMotion.StochasticIntegral.DoobLp
set_option linter.style.header false

/-!
Two maximal inequalities for a real martingale on `ℝ≥0` whose paths are continuous almost surely,
on a probability space. The chance that it exceeds `c > 0` in absolute value by time `H` is at
most `E[M_H²]/c²` (the weak inequality on `|M|`, then `|x| ≤ x²/(2c) + c/2`); and
`E[(sup_{t≤H} |M_t|)²] ≤ 4 E[M_H²]` (Doob's `L²` inequality). Both are taken on finite grids (the
first from `maximal_ineq_finset`, the second from `integral_iSup_le_norm_rpow_le` with the grid
listed as a sequence), carried to the rational grid of `[0,H]` by continuity of measure, and to
all of `[0,H]` by continuity of the paths, so the paths need be continuous only almost surely and
the filtration need not be complete.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {M : ℝ≥0 → Ω → ℝ}

/-! ### The weak inequality -/

/-- On a finite grid of `[0,H]` containing `H`, the chance that a martingale square-integrable at
`H` reaches `c > 0` in absolute value is at most `E[M_H²]/c²`. -/
theorem martingale_finset_stray [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ) {H : ℝ≥0}
    (hL2 : MemLp (M H) 2 μ) {G : Finset ℝ≥0} (hG : ∀ t ∈ G, t ≤ H) (hHG : H ∈ G) {c : ℝ}
    (hc : 0 < c) :
    μ.real {ω | c ≤ G.sup' ⟨H, hHG⟩ fun t ↦ ‖M t ω‖} ≤ (∫ ω, M H ω ^ 2 ∂μ) / c ^ 2 := by
  set S := {ω | c ≤ G.sup' ⟨H, hHG⟩ fun t ↦ ‖M t ω‖}
  set E := ∫ ω, M H ω ^ 2 ∂μ
  have hmax : c * μ.real S ≤ ∫ ω in S, ‖M H ω‖ ∂μ :=
    maximal_ineq_finset hM.submartingale_norm (fun _ _ ↦ norm_nonneg _) ⟨c, hc.le⟩ hG hHG
  have hint2 : Integrable (fun ω ↦ M H ω ^ 2) μ := hL2.integrable_sq
  have hamgm : ∫ ω in S, ‖M H ω‖ ∂μ ≤ ∫ ω in S, (M H ω ^ 2 / (2 * c) + c / 2) ∂μ := by
    refine integral_mono (hM.integrable H).norm.integrableOn
      ((hint2.div_const _).add (integrable_const _)).integrableOn fun ω ↦ ?_
    have hx := sq_nonneg (|M H ω| - c)
    have hsq : |M H ω| ^ 2 = M H ω ^ 2 := sq_abs _
    rw [Real.norm_eq_abs, div_add_div _ _ (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    nlinarith
  have hsplit : ∫ ω in S, (M H ω ^ 2 / (2 * c) + c / 2) ∂μ
      = (∫ ω in S, M H ω ^ 2 ∂μ) / (2 * c) + c / 2 * μ.real S := by
    rw [integral_add (hint2.div_const _).integrableOn (integrable_const _), integral_div,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real S)]
  have hS2 : (∫ ω in S, M H ω ^ 2 ∂μ) / (2 * c) ≤ E / (2 * c) :=
    div_le_div_of_nonneg_right (setIntegral_le_integral hint2 (ae_of_all _ fun ω ↦ sq_nonneg _))
      (by positivity)
  have h3 : c / 2 * μ.real S ≤ E / (2 * c) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * c)
  have e1 : 2 * c * (c / 2 * μ.real S) = μ.real S * c ^ 2 := by ring
  have e2 : 2 * c * (E / (2 * c)) = E := by field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- On the rational grid of `[0,H]`, the chance that a martingale square-integrable at `H` exceeds
`c > 0` in absolute value is at most `E[M_H²]/c²`. -/
theorem martingale_grid_stray [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ) (H : ℝ≥0)
    (hL2 : MemLp (M H) 2 μ) {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ q : ℚ, c < |M (rationalGridTime H q) ω|} ≤ (∫ ω, M H ω ^ 2 ∂μ) / c ^ 2 := by
  classical
  have hE : 0 ≤ (∫ ω, M H ω ^ 2 ∂μ) / c ^ 2 :=
    div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg c)
  let E := fun s : Finset ℚ ↦ {ω | ∃ q ∈ s, c < |M (rationalGridTime H q) ω|}
  have hd : Directed (· ⊆ ·) E := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨q, hq, h⟩
      exact ⟨q, Finset.mem_union_left t hq, h⟩
    · rintro ω ⟨q, hq, h⟩
      exact ⟨q, Finset.mem_union_right s hq, h⟩
  have hu : {ω | ∃ q : ℚ, c < |M (rationalGridTime H q) ω|} = ⋃ s, E s := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨{q}, q, Finset.mem_singleton_self q, hq⟩
    · rintro ⟨s, q, _, hq⟩
      exact ⟨q, hq⟩
  have hfin : ∀ s, μ (E s) ≤ ENNReal.ofReal ((∫ ω, M H ω ^ 2 ∂μ) / c ^ 2) := by
    intro s
    set G := insert H (s.image (rationalGridTime H))
    have hGn : ∀ i ∈ G, i ≤ H := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
        exact min_le_right _ _
    have hHG : H ∈ G := Finset.mem_insert_self _ _
    have hsub : E s ⊆ {ω | c ≤ G.sup' ⟨H, hHG⟩ fun i ↦ ‖M i ω‖} := by
      rintro ω ⟨q, hq, hlt⟩
      refine hlt.le.trans ?_
      rw [← Real.norm_eq_abs]
      exact Finset.le_sup' (fun i ↦ ‖M i ω‖)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
    have hreal := (measureReal_mono hsub).trans (martingale_finset_stray hM hL2 hGn hHG hc)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E s))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hb : μ {ω | ∃ q : ℚ, c < |M (rationalGridTime H q) ω|}
      ≤ ENNReal.ofReal ((∫ ω, M H ω ^ 2 ∂μ) / c ^ 2) := by
    rw [hu, hd.measure_iUnion]
    exact iSup_le hfin
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rwa [ENNReal.toReal_ofReal hE] at hr

/-- **The weak inequality for a martingale with almost surely continuous paths**: the chance that
it exceeds `c > 0` in absolute value at some time of `[0,H]` is at most `E[M_H²]/c²`. -/
theorem martingale_stray [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ M t ω) (H : ℝ≥0) (hL2 : MemLp (M H) 2 μ) {c : ℝ}
    (hc : 0 < c) :
    μ.real {ω | ∃ t ≤ H, c < |M t ω|} ≤ (∫ ω, M H ω ^ 2 ∂μ) / c ^ 2 := by
  have hsub : {ω | ∃ t ≤ H, c < |M t ω|} ≤ᵐ[μ]
      {ω | ∃ q : ℚ, c < |M (rationalGridTime H q) ω|} := by
    filter_upwards [hcont] with ω hω
    rintro ⟨t, ht, hct⟩
    exact (continuous_crossing_rational_grid hω.abs H c).mp ⟨t, ht, hct⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (martingale_grid_stray hM H hL2 hc)

/-! ### Doob's `L²` inequality -/

/-- On a finite set of rational grid times of `[0,H]`, the squared running maximum of a martingale
has mean at most `4 E[M_H²]`. -/
theorem martingale_finset_sup_sq [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ) (H : ℝ≥0)
    (s : Finset ℚ) :
    ∫⁻ ω, (⨆ q ∈ s, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2 ∂μ ≤ 4 * ∫⁻ ω, ‖M H ω‖ₑ ^ 2 ∂μ := by
  classical
  set G := insert H (s.image (rationalGridTime H))
  have hGn : ∀ i ∈ G, i ≤ H := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
      exact min_le_right _ _
  let toι : ℕ → ℝ≥0 := fun k ↦ if hk : k < G.card then G.orderEmbOfFin rfl ⟨k, hk⟩ else H
  have toι_mono : Monotone toι := fun k l hkl ↦ by
    simp only [toι]
    split_ifs with hk hl hl
    exacts [(G.orderEmbOfFin rfl).monotone hkl, hGn _ (Finset.orderEmbOfFin_mem ..), by omega,
      le_refl _]
  have hlast : toι G.card = H := by simp [toι]
  have hcov : ∀ i ∈ G, ∃ k ≤ G.card, toι k = i := by
    intro i hi
    set k := (G.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hk : (k : ℕ) < G.card := k.isLt
    refine ⟨k, hk.le, ?_⟩
    simp only [toι, hk, ↓reduceDIte]
    change ((G.orderIsoOfFin rfl) ⟨(k : ℕ), hk⟩ : ℝ≥0) = i
    exact congrArg Subtype.val ((G.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
  have hD := integral_iSup_le_norm_rpow_le (hM.indexComap toι_mono) G.card
    (fun ω ↦ continuous_of_discreteTopology.isRightContinuous) (by norm_num : (1 : ℝ) < 2)
  have h4 : ENNReal.ofReal (((2 : ℝ) / (2 - 1)) ^ (2 : ℝ)) = 4 := by
    rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num [Real.rpow_two]]
    exact ENNReal.ofReal_ofNat 4
  simp only [Function.comp_apply, hlast, h4, ENNReal.rpow_two] at hD
  refine le_trans (lintegral_mono fun ω ↦ ?_) hD
  refine pow_le_pow_left₀ zero_le (iSup₂_le fun q hq ↦ ?_) 2
  obtain ⟨k, hk, hki⟩ := hcov (rationalGridTime H q)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
  rw [← hki]
  exact le_iSup₂ (f := fun k (_ : k ≤ G.card) ↦ ‖M (toι k) ω‖ₑ) k hk

/-- On the rational grid of `[0,H]`, the squared running maximum of a martingale has mean at most
`4 E[M_H²]`. -/
theorem martingale_grid_sup_sq [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ) (H : ℝ≥0) :
    ∫⁻ ω, (⨆ q : ℚ, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2 ∂μ ≤ 4 * ∫⁻ ω, ‖M H ω‖ₑ ^ 2 ∂μ := by
  classical
  have hg : ∀ q : ℚ, Measurable fun ω ↦ ‖M (rationalGridTime H q) ω‖ₑ := fun q ↦
    ((hM.stronglyAdapted _).mono (ℱ.le _)).measurable.enorm
  have hFm : ∀ s : Finset ℚ,
      Measurable fun ω ↦ (⨆ q ∈ s, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2 := fun s ↦
    (Measurable.iSup fun q ↦ Measurable.iSup_Prop _ (hg q)).pow_const 2
  have hmono : Monotone fun (s : Finset ℚ) ω ↦ (⨆ q ∈ s, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2 :=
    fun s t hst ω ↦ pow_le_pow_left₀ zero_le (biSup_mono fun q hq ↦ hst hq) 2
  have hsup : ∀ ω, (⨆ q : ℚ, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2
      = ⨆ s : Finset ℚ, (⨆ q ∈ s, ‖M (rationalGridTime H q) ω‖ₑ) ^ 2 := by
    intro ω
    rw [iSup_eq_iSup_finset, Monotone.map_iSup_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x ^ 2)
      (ENNReal.continuous_pow 2).continuousAt (fun a b h ↦ pow_le_pow_left₀ zero_le h 2)
      (by simp)]
  simp_rw [hsup]
  rw [lintegral_iSup_directed_of_measurable hFm hmono.directed_le]
  exact iSup_le fun s ↦ martingale_finset_sup_sq hM H s

/-- For a continuous real path, the size at any time of `[0,H]` is at most the supremum over the
rational grid of `[0,H]`. -/
theorem enorm_le_iSup_grid {f : ℝ≥0 → ℝ} (hf : Continuous f) {H t : ℝ≥0} (ht : t ≤ H) :
    ‖f t‖ₑ ≤ ⨆ q : ℚ, ‖f (rationalGridTime H q)‖ₑ := by
  refine le_of_forall_lt fun r hr ↦ ?_
  rw [Real.enorm_eq_ofReal_abs] at hr
  have hrt : r ≠ ∞ := ne_top_of_lt hr
  obtain ⟨q, hq⟩ := (continuous_crossing_rational_grid hf.abs H r.toReal).mp
    ⟨t, ht, ENNReal.toReal_lt_of_lt_ofReal hr⟩
  refine lt_of_lt_of_le ?_ (le_iSup (fun q : ℚ ↦ ‖f (rationalGridTime H q)‖ₑ) q)
  rw [Real.enorm_eq_ofReal_abs]
  exact (ENNReal.lt_ofReal_iff_toReal_lt hrt).mpr hq

/-- **Doob's `L²` inequality for a martingale with almost surely continuous paths**: the squared
running maximum over `[0,H]` has mean at most `4 E[M_H²]`. -/
theorem martingale_sup_sq [IsProbabilityMeasure μ] (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ M t ω) (H : ℝ≥0) :
    ∫⁻ ω, (⨆ t ≤ H, ‖M t ω‖ₑ) ^ 2 ∂μ ≤ 4 * ∫⁻ ω, ‖M H ω‖ₑ ^ 2 ∂μ := by
  refine le_trans (lintegral_mono_ae ?_) (martingale_grid_sup_sq hM H)
  filter_upwards [hcont] with ω hω
  refine pow_le_pow_left₀ zero_le ?_ 2
  exact iSup₂_le fun t ht ↦ enorm_le_iSup_grid hω ht

end
end MindFormal
