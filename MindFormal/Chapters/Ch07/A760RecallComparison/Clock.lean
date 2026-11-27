import MindFormal.Chapters.Ch07.A760RecallComparison.Spread
import MindFormal.Chapters.Ch06.A753ReadRepairs.NormPassage
import MindFormal.Tools.A753ReadRepairs.ClockGrid
import MindFormal.Tools.A699Shared.RowVectorConditional
import MindFormal.Tools.A699Shared.OrthonormalRows
import MindFormal.Tools.A617Settling.FreeActivity
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G14 at a deterministic activity-noise norm `χ(t)`, 11.11's exact Gaussian-integral passage
formula at the probe. The weighted native row has the deterministic bracket `𝒱`, so the probe
driver's transform has increments after `p` whose law is the same given every event known at `p`:
it is independent of the onset information. On every sample it is a Brownian motion read on the
probe's own clock `𝒱ₚ(z) = ∫₀^z e^{2νw}χ(p + w)² dw`. Freezing the entering activity and the target
curve known at `p` makes the comparison's conditional survival the limit of SE5's dyadic Gaussian
integrals with variances `𝒱ₚ(z_ℓ) - 𝒱ₚ(z_{ℓ-1})`. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open ItoFiltration
open MindFormal.A699Shared MindFormal.A739PassageEvaluation MindFormal.A753ReadRepairs
open MindFormal.ReflectedOU (lift)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Two cuts of the weighted row have the deterministic cross bracket at every time `r` of the
horizon. -/
theorem eRow_cut_cross_at (a : A) (i : Fin (N a)) {ν : ℝ} (hν : 0 ≤ ν) {χ : ℝ → ℝ}
    (hχ : Measurable χ) (hn : DeterministicNorm E a i χ) {T : ℝ≥0} (s t r : ℝ≥0) (hr : r ≤ T) :
    rowCovPath (cutRow T s (eRow E a i hν T)) (cutRow T t (eRow E a i hν T)) r =ᵐ[μ]
      fun _ ↦ normClock ν χ (min (min s t) r : ℝ≥0) := by
  let f := eRow E a i hν T
  have hd := driftPath_congr_pred T (rowCovDensity_measurable (cutRow T s f) (cutRow T t f))
    (rowEnergyDensity_measurable (cutRow T (min s t) f)) (cut_cross_density f s t)
  have hfst : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp predictable_fst
  have hdens : Measurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ Real.exp (2 * ν * p.1) * χ p.1 ^ 2) :=
    (Real.measurable_exp.comp (measurable_const.mul hfst)).mul ((hχ.comp hfst).pow_const 2)
  have he := driftPath_congr_pred T (rowEnergyDensity_measurable f) hdens
    (eRow_energy E a i hν hχ hn T)
  filter_upwards [hd, rowEnergyPath_cut f (min s t), he] with ω hdω hcω heω
  change driftPath _ T r ω = _
  rw [hdω r, ← rowEnergyPath, cutRow, hcω r, rowEnergyPath, heω, driftPath]
  have hm : min (min r (min s t)) T = min (min s t) r := by
    rw [min_comm r, min_eq_left ((min_le_right _ _).trans hr)]
  rw [hm]
  exact StieltjesParts.setIntegral_timeMeasure_eq_interval
    (fun x ↦ Real.exp (2 * ν * x) * χ x ^ 2) (zero_le : (0 : ℝ≥0) ≤ _)

/-- At finitely many probe times the probe driver's transform is independent of everything known
at the onset: its increments have deterministic brackets at both ends. -/
theorem probeLift_finite_indep (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (p ℓ : ℝ≥0) (F : Finset (HorizonTime (ℓ : ℝ))) :
    Indep (MeasurableSpace.comap (fun ω (t : F) ↦
      lift ℓ.coe_nonneg (nativeRate E a) (probeDriver E a i p ℓ ω) t) inferInstance) (ℱ p) μ := by
  set ν : ℝ := (nativeRate E a : ℝ)
  have hν : 0 ≤ ν := (nativeRate E a).coe_nonneg
  set T : ℝ≥0 := p + ℓ with hT
  let f := eRow E a i hν T
  let u : F → ℝ≥0 := fun t ↦ p + ((t : HorizonTime (ℓ : ℝ)) : ℝ).toNNReal
  have hpT : p ≤ T := le_add_of_nonneg_right zero_le
  have hu (t : F) : p ≤ u t := le_add_of_nonneg_right zero_le
  have huT (t : F) : u t ≤ T :=
    add_le_add le_rfl (Real.toNNReal_le_iff_le_coe.mpr (t : HorizonTime (ℓ : ℝ)).2.2)
  let g : F → OriginalRow ℱ μ T J := fun t ↦ cutRow T (u t) f
  let Vv : Ω → F → ℝ := fun ω t ↦ rowCont hB T (g t) T ω - rowCont hB T (g t) p ω
  have hK : 0 ≤ Real.exp (ν * T) * actBound E a := by positivity
  have hfK : ∀ t j, ∀ᵐ z ∂predMeasure ℱ μ T, |g t j z| ≤ Real.exp (ν * T) * actBound E a :=
    fun t j ↦ cutRow_bound f hK (eRow_bound E a i hν T) (u t) j
  have hC : ∀ t t', rowCovPath (g t) (g t') T =ᵐ[μ]
      fun _ ↦ normClock ν χ (min (u t) (u t') : ℝ≥0) := by
    intro t t'
    have h := eRow_cut_cross_at E a i hν hχ hn (u t) (u t') T le_rfl
    rwa [min_eq_left (min_le_of_left_le (huT t))] at h
  have hD : ∀ t t', rowCovPath (g t) (g t') p =ᵐ[μ] fun _ ↦ normClock ν χ (p : ℝ) := by
    intro t t'
    have h := eRow_cut_cross_at E a i hν hχ hn (u t) (u t') p hpT
    rwa [min_eq_right (le_min (hu t) (hu t'))] at h
  have hVind : Indep (MeasurableSpace.comap Vv inferInstance) (ℱ p) μ := by
    rw [Indep_iff]
    rintro _ A ⟨S, hS, rfl⟩ hA
    by_cases hA0 : μ A = 0
    · rw [hA0, mul_zero]
      exact measure_mono_null inter_subset_right hA0
    · have hid := row_vector_increment_conditional hB hpT g _ hK hfK _ _ hC hD hA hA0
      have hmem := hid.measure_mem_eq hS
      rw [cond_apply (ℱ.le p A hA)] at hmem
      rw [inter_comm, mul_comm]
      calc μ (A ∩ Vv ⁻¹' S) = μ A * ((μ A)⁻¹ * μ (A ∩ Vv ⁻¹' S)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hA0 (measure_ne_top _ _), one_mul]
        _ = μ A * μ (Vv ⁻¹' S) := by rw [hmem]
  -- the probe transform at the times of `F` is the scaled increment vector
  let φ : (F → ℝ) → F → ℝ := fun v t ↦ Real.exp (-ν * p) * v t
  have hφ : Measurable φ := by fun_prop
  have hY : (fun ω (t : F) ↦ lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω) t) =ᵐ[μ] φ ∘ Vv := by
    have h1 := probeLift_eq E a i p ℓ hν
    have h2 : ∀ᵐ ω ∂μ, ∀ t : F, itoVecCont B T (eRowFun E a i hν T) (u t) ω =
        rowCont hB T f (u t) ω :=
      ae_all_iff.mpr fun t ↦ itoVecCont_rowCont hB T (eRowFun E a i hν T) (u t)
    have h3 : ∀ᵐ ω ∂μ, itoVecCont B T (eRowFun E a i hν T) p ω = rowCont hB T f p ω :=
      itoVecCont_rowCont hB T (eRowFun E a i hν T) p
    have h4 : ∀ᵐ ω ∂μ, ∀ t : F, rowCont hB T (g t) T ω = rowCont hB T f (min T (u t)) ω :=
      ae_all_iff.mpr fun t ↦ rowCont_cutRow hB T (u t) f T
    have h5 : ∀ᵐ ω ∂μ, ∀ t : F, rowCont hB T (g t) p ω = rowCont hB T f (min p (u t)) ω :=
      ae_all_iff.mpr fun t ↦ rowCont_cutRow hB T (u t) f p
    filter_upwards [h1, h2, h3, h4, h5] with ω e1 e2 e3 e4 e5
    funext t
    simp only [Function.comp_apply, φ, Vv]
    rw [e1, e2, e3, e4, e5, min_eq_right (huT t), min_eq_left (hu t)]
  have hi : @IndepFun Ω Ω (F → ℝ) mΩ (ℱ p) inferInstance id Vv μ := by
    change Indep (MeasurableSpace.comap id (ℱ p)) (MeasurableSpace.comap Vv _) μ
    rw [MeasurableSpace.comap_id]
    exact hVind.symm
  have hi' := (hi.comp measurable_id hφ).congr EventuallyEq.rfl hY.symm
  change Indep (MeasurableSpace.comap id (ℱ p)) (MeasurableSpace.comap _ _) μ at hi'
  rw [MeasurableSpace.comap_id] at hi'
  exact hi'.symm

/-- The whole probe transform is independent of everything known at the onset. -/
theorem probeLift_indep (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (p ℓ : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω ↦ lift ℓ.coe_nonneg (nativeRate E a)
      (probeDriver E a i p ℓ ω)) inferInstance) (ℱ p) μ := by
  set Lp := fun ω ↦ lift ℓ.coe_nonneg (nativeRate E a) (probeDriver E a i p ℓ ω) with hLpdef
  have hLm : Measurable Lp :=
    (lift_measurable ℓ.coe_nonneg _).comp (probeDriver_measurable E a i p ℓ)
  let X : (F : Finset (HorizonTime (ℓ : ℝ))) → Ω → F → ℝ := fun F ω t ↦ Lp ω t
  let m : Finset (HorizonTime (ℓ : ℝ)) → MeasurableSpace Ω :=
    fun F ↦ MeasurableSpace.comap (X F) inferInstance
  have hXm (F : Finset (HorizonTime (ℓ : ℝ))) : Measurable (X F) :=
    measurable_pi_iff.mpr fun t ↦ (continuous_eval_const _).measurable.comp hLm
  have hdir : Directed (· ≤ ·) m := by
    intro F F'
    refine ⟨F ∪ F', ?_, ?_⟩
    · let r : (↥(F ∪ F') → ℝ) → F → ℝ := fun v t ↦ v ⟨t, Finset.mem_union_left _ t.2⟩
      have hr : Measurable r := by fun_prop
      have : X F = r ∘ X (F ∪ F') := rfl
      change MeasurableSpace.comap (X F) _ ≤ _
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hr.comap_le
    · let r : (↥(F ∪ F') → ℝ) → F' → ℝ := fun v t ↦ v ⟨t, Finset.mem_union_right _ t.2⟩
      have hr : Measurable r := by fun_prop
      have : X F' = r ∘ X (F ∪ F') := rfl
      change MeasurableSpace.comap (X F') _ ≤ _
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hr.comap_le
  have hind : Indep (⨆ F, m F) (ℱ p) μ :=
    indep_iSup_of_directed_le (fun F ↦ probeLift_finite_indep E a i hχ hn p ℓ F)
      (fun F ↦ (hXm F).comap_le) (ℱ.le p) hdir
  apply indep_of_indep_of_le_left hind
  let ev : C(HorizonTime (ℓ : ℝ), ℝ) → HorizonTime (ℓ : ℝ) → ℝ := fun f t ↦ f t
  have he : (inferInstance : MeasurableSpace C(HorizonTime (ℓ : ℝ), ℝ)) =
      MeasurableSpace.comap ev inferInstance := by
    change borel C(HorizonTime (ℓ : ℝ), ℝ) = MeasurableSpace.comap ev
      (⨆ t : HorizonTime (ℓ : ℝ), (borel ℝ).comap (fun f : HorizonTime (ℓ : ℝ) → ℝ ↦ f t))
    simp only [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    rfl
  rw [he, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun ω t ↦ Lp ω t)
    (⨆ t : HorizonTime (ℓ : ℝ), (borel ℝ).comap (fun f : HorizonTime (ℓ : ℝ) → ℝ ↦ f t)) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  refine le_trans ?_ (le_iSup m {t})
  rw [MeasurableSpace.comap_comp]
  let r : (↥({t} : Finset (HorizonTime (ℓ : ℝ))) → ℝ) → ℝ :=
    fun v ↦ v ⟨t, Finset.mem_singleton_self t⟩
  have hr : Measurable r := measurable_pi_apply _
  have : ((fun f : HorizonTime (ℓ : ℝ) → ℝ ↦ f t) ∘ fun ω t ↦ Lp ω t) = r ∘ X {t} := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hr.comap_le

/-- The noise clock splits at the onset: `𝒱(p + s) = 𝒱(p) + e^{2νp}𝒱ₚ(s)`. -/
theorem normClock_shift {ν : ℝ} {χ : ℝ → ℝ} {C : ℝ} (hχ : Measurable χ)
    (hC : ∀ t : ℝ, 0 ≤ t → χ t ^ 2 ≤ C) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    normClock ν χ (p + s) =
      normClock ν χ p + Real.exp (2 * ν * p) * normClock ν (fun w ↦ χ (p + w)) s := by
  have h := normClock_sub (ν := ν) hχ hC hp (le_add_of_nonneg_right hs)
  have hsh : ∫ w in p..(p + s), Real.exp (2 * ν * w) * χ w ^ 2 =
      Real.exp (2 * ν * p) * normClock ν (fun w ↦ χ (p + w)) s := by
    unfold normClock
    rw [← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_add_left
      (fun w ↦ Real.exp (2 * ν * w) * χ w ^ 2) p (a := 0) (b := s)
    rw [add_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro w _
    simp only
    rw [show 2 * ν * (p + w) = 2 * ν * p + 2 * ν * w by ring, Real.exp_add]
    ring
  linarith

/-- The probe's Brownian motion on its own clock:
`B(v) = e^{-νp}(Z(𝒱(p) + e^{2νp}v) - Z(𝒱(p)))`, `Z` the content's clock reading. -/
def onsetBM (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) : ℝ≥0 → Ω → ℝ :=
  fun v ω ↦ (Real.sqrt ((Real.exp (2 * (nativeRate E a : ℝ) * p)).toNNReal : ℝ))⁻¹ *
    (clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow (p + ℓ) j0
        ((normClock (nativeRate E a) χ p).toNNReal +
          (Real.exp (2 * (nativeRate E a : ℝ) * p)).toNNReal * v) ω -
      clockBM0 E a i (nativeRate E a).coe_nonneg hχ hn hlow (p + ℓ) j0
        (normClock (nativeRate E a) χ p).toNNReal ω)

theorem onsetBM_isBrownian (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) : IsBrownianReal (onsetBM E a i hχ hn hlow p ℓ j0) μ := by
  have hZ := clockBM0_isBrownian E a i (nativeRate E a).coe_nonneg hχ hn hlow (p + ℓ) j0
  have hc : (Real.exp (2 * (nativeRate E a : ℝ) * p)).toNNReal ≠ 0 := by
    simpa using Real.exp_pos _
  exact (hZ.shift _).smul hc

theorem onsetBM_continuous (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) (ω : Ω) : Continuous fun v ↦ onsetBM E a i hχ hn hlow p ℓ j0 v ω := by
  have hZ := clockBM0_continuous E a i (nativeRate E a).coe_nonneg hχ hn hlow (p + ℓ) j0 ω
  unfold onsetBM
  fun_prop

theorem onsetBM_measurable (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) (v : ℝ≥0) : Measurable (onsetBM E a i hχ hn hlow p ℓ j0 v) :=
  measurable_const.mul ((clockBM0_measurable E a i _ hχ hn hlow (p + ℓ) j0 _).sub
    (clockBM0_measurable E a i _ hχ hn hlow (p + ℓ) j0 _))

theorem onsetBM_zero (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) (ω : Ω) : onsetBM E a i hχ hn hlow p ℓ j0 0 ω = 0 := by
  simp [onsetBM]

/-- On almost every sample the probe driver's transform is the onset Brownian motion read on the
probe's clock. -/
theorem probeLift_clock (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (j0 : J) :
    ∀ᵐ ω ∂μ, ∀ s : HorizonTime (ℓ : ℝ),
      lift ℓ.coe_nonneg (nativeRate E a) (probeDriver E a i p ℓ ω) s =
        onsetBM E a i hχ hn hlow p ℓ j0
          (normClock (nativeRate E a) (fun w ↦ χ (p + w)) s).toNNReal ω := by
  set ν : ℝ := (nativeRate E a : ℝ)
  have hC := detNorm_sq_le E a i hn
  filter_upwards [clockBM0_clock E a i (nativeRate E a).coe_nonneg hχ hn hlow (p + ℓ) j0]
    with ω hω s
  rw [lift_window p.coe_nonneg ℓ.coe_nonneg (p + ℓ).coe_nonneg (by simp) ν
    (nativeDriver E a (.inr (.inl i)) (p + ℓ) ω) (probeDriver E a i p ℓ ω)
    (probeDriver_window E a i p ℓ ω) s, ← hω, ← hω]
  have hsp : ((A617Settling.windowTime p ℓ p.coe_nonneg (by simp) s :
      HorizonTime ((p + ℓ : ℝ≥0) : ℝ)) : ℝ) = p + s := rfl
  have hpp : (((⟨p, p.coe_nonneg, by simp⟩ : HorizonTime ((p + ℓ : ℝ≥0) : ℝ))) : ℝ) = p := rfl
  rw [hsp, hpp, normClock_shift hχ hC p.coe_nonneg s.2.1]
  have hV0 : 0 ≤ normClock ν χ p := normClock_nonneg hχ hC p.coe_nonneg
  have hVp : 0 ≤ normClock ν (fun w ↦ χ (p + w)) s :=
    normClock_nonneg (hχ.comp (measurable_const.add measurable_id))
      (fun t ht ↦ hC (p + t) (by positivity)) s.2.1
  have hsum : (normClock ν χ p + Real.exp (2 * ν * p) * normClock ν (fun w ↦ χ (p + w)) s).toNNReal
      = (normClock ν χ p).toNNReal + (Real.exp (2 * ν * p)).toNNReal *
        (normClock ν (fun w ↦ χ (p + w)) s).toNNReal := by
    rw [Real.toNNReal_add hV0 (by positivity), Real.toNNReal_mul (Real.exp_pos _).le]
  rw [hsum]
  have hsq : Real.sqrt ((Real.exp (2 * ν * p)).toNNReal : ℝ) = Real.exp (ν * p) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
    ring_nf
  simp only [onsetBM]
  rw [hsq, ← Real.exp_neg, neg_mul]

omit [Fintype J] in
/-- The weighted target part of the comparison's integrating-factor driver is known at the onset. -/
theorem measurable_weightedTarget (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    Measurable[ℱ p] (fun ω ↦ A617Judgment.weightedTarget ℓ.coe_nonneg (nativeRate E a)
      (activity E.observed a p ω i) (c ω) (hc ω)) := by
  refine @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (ℱ p) _ |>.mpr fun t ↦ ?_
  set ν : ℝ := (nativeRate E a : ℝ)
  have hm' : StronglyMeasurable[(ℱ p).prod (borel ℝ)]
      (Function.uncurry fun ω s ↦ Real.exp (ν * s) * c ω s) := by
    have he : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (fun q : Ω × ℝ ↦ Real.exp (ν * q.2)) :=
      (Real.measurable_exp.comp (measurable_const.mul
        (@measurable_snd Ω ℝ (ℱ p) (borel ℝ)))).stronglyMeasurable
    exact he.mul hm
  have h := @StronglyMeasurable.integral_prod_right Ω ℝ ℝ (ℱ p) (borel ℝ)
    (volume.restrict (Ioc 0 (t : ℝ))) _ _ _ _ hm'
  have he : (fun ω ↦ A617Judgment.weightedTarget ℓ.coe_nonneg (nativeRate E a)
      (activity E.observed a p ω i) (c ω) (hc ω) t) = fun ω ↦ activity E.observed a p ω i +
        ν * ∫ s, Real.exp (ν * s) * c ω s ∂(volume.restrict (Ioc 0 (t : ℝ))) := by
    funext ω
    rw [A617Judgment.weightedTarget_eq, intervalIntegral.integral_of_le t.2.1]
  rw [he]
  exact (activity_measurable_at E a i p).add (measurable_const.mul h.measurable)

/-- The lifted activity `e^{-νt}Γ(f)(t)` as a continuous path. -/
def liftedPath {H : ℝ} (ν : ℝ) (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨liftedActivity ν f, liftedActivity_continuous ν f⟩

theorem continuous_liftedPath {H : ℝ} (ν : ℝ) : Continuous (liftedPath (H := H) ν) := by
  let e : C(HorizonTime H, ℝ) := ⟨fun t ↦ Real.exp (-ν * t), by fun_prop⟩
  have : liftedPath (H := H) ν = fun f ↦ e * floorReflection f := by
    funext f
    ext t
    rfl
  rw [this]
  exact continuous_const.mul (A617Settling.floorReflection_continuous H)

/-- The hit indicator of the lifted comparison, as a function of its driver's two parts. -/
def liftedHit (ℓ : ℝ≥0) (ν α : ℝ) :
    C(HorizonTime (ℓ : ℝ), ℝ) × C(HorizonTime (ℓ : ℝ), ℝ) → ℝ :=
  {q | ∃ t, α ≤ liftedActivity ν (q.1 + q.2) t}.indicator fun _ ↦ 1

theorem liftedHit_measurable (ℓ : ℝ≥0) (ν α : ℝ) : Measurable (liftedHit ℓ ν α) := by
  apply Measurable.indicator measurable_const
  have hc : Measurable (fun q : C(HorizonTime (ℓ : ℝ), ℝ) × C(HorizonTime (ℓ : ℝ), ℝ) ↦
      liftedPath ν (q.1 + q.2)) :=
    ((continuous_liftedPath ν).comp (continuous_fst.add continuous_snd)).measurable
  have h := (compactFirstHit_measurable ℓ.coe_nonneg α).comp hc
    (measurableSet_Iic : MeasurableSet (Iic (ℓ : ℝ≥0∞)))
  convert h using 1
  ext q
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic]
  exact (compactFirstHit_horizon_iff ℓ α (liftedPath ν (q.1 + q.2))).symm

/-- 11.11 SE5 at the probe, at a deterministic activity-noise norm: given everything known at the
onset, the comparison's survival from the actual entering activity below the level is the limit of
the printed dyadic Gaussian integrals with variances `𝒱ₚ(z_ℓ) - 𝒱ₚ(z_{ℓ-1})`,
`𝒱ₚ(z) = ∫₀^z e^{2νw}χ(p + w)² dw`, for any nonnegative target curve known at the onset. -/
theorem condProb_comparison_clock (a : A) (i : Fin (N a)) {χ : ℝ → ℝ} (hχ : Measurable χ)
    (hn : DeterministicNorm E a i χ) (hlow : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ χ t)
    (p ℓ : ℝ≥0) (hℓ : 0 < ℓ) (α : ℝ) (c : Ω → ℝ → ℝ)
    (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c))
    (hcn : ∀ ω, ∀ s ∈ Icc (0 : ℝ) ℓ, 0 ≤ c ω s) :
    ∀ᵐ ω ∂μ, activity E.observed a p ω i < α →
      Tendsto (fun m ↦ clockGridSurvival (nativeRate E a) (activity E.observed a p ω i) α
        (normClock (nativeRate E a) (fun w ↦ χ (p + w))) (c ω) ℓ m) atTop
        (𝓝 (1 - condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω)) := by
  obtain ⟨j0⟩ := source_nonempty E a i hn hlow
  set ν : ℝ := (nativeRate E a : ℝ) with hνdef
  have hν : 0 ≤ ν := (nativeRate E a).coe_nonneg
  have hC := detNorm_sq_le E a i hn
  have hχp : Measurable (fun w ↦ χ (p + w)) := hχ.comp (measurable_const.add measurable_id)
  have hCp : ∀ t : ℝ, 0 ≤ t → (fun w ↦ χ (p + w)) t ^ 2 ≤
      Fintype.card J * (actBound E a : ℝ) ^ 2 := fun t ht ↦ hC (p + t) (by positivity)
  have hlowp : ∀ T : ℝ, ∃ c > 0, ∀ t ∈ Icc 0 T, c ≤ (fun w ↦ χ (p + w)) t := by
    intro T
    obtain ⟨c0, hc0, hl⟩ := hlow (p + T)
    exact ⟨c0, hc0, fun t ht ↦ hl (p + t) ⟨by linarith [ht.1, p.coe_nonneg], by linarith [ht.2]⟩⟩
  let Kp := normClockData hν hχp hCp hlowp ℓ
  let Bp := onsetBM E a i hχ hn hlow p ℓ j0
  have hBp := onsetBM_isBrownian E a i hχ hn hlow p ℓ j0 (μ := μ)
  have hBpm := onsetBM_measurable E a i hχ hn hlow p ℓ j0
  have hBpc := onsetBM_continuous E a i hχ hn hlow p ℓ j0
  have hBp0 := onsetBM_zero E a i hχ hn hlow p ℓ j0
  set Lp := fun ω ↦ lift ℓ.coe_nonneg ν (probeDriver E a i p ℓ ω) with hLpdef
  have hLm : Measurable Lp :=
    (lift_measurable ℓ.coe_nonneg _).comp (probeDriver_measurable E a i p ℓ)
  have hLind := probeLift_indep E a i hχ hn p ℓ (μ := μ)
  let X := fun ω ↦ A617Judgment.weightedTarget ℓ.coe_nonneg (nativeRate E a)
    (activity E.observed a p ω i) (c ω) (hc ω)
  have hX : Measurable[ℱ p] X := measurable_weightedTarget E a i p ℓ c hc hm
  let g := liftedHit ℓ ν α
  have hg : StronglyMeasurable g := (liftedHit_measurable ℓ ν α).stronglyMeasurable
  have hx0 : ∀ᵐ ω ∂μ, 0 ≤ activity E.observed a p ω i := by
    filter_upwards [E.observed.physical] with ω hω
    exact (hω a p).1 i
  have hint : Integrable (fun ω ↦ g (X ω, Lp ω)) μ := by
    refine Integrable.of_bound (hg.comp_measurable
      ((hX.mono (ℱ.le p) le_rfl).prodMk hLm)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    simp only [g, liftedHit, indicator]
    split_ifs <;> simp
  have hind : (comparisonHit E a i p ℓ α c hc).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ]
      fun ω ↦ g (X ω, Lp ω) := by
    filter_upwards [hx0] with ω hx
    have heq : ∀ t, probeComparison E a i p ℓ (c ω) (hc ω) ω t =
        liftedActivity ν (X ω + Lp ω) t := fun t ↦
      movingScalar_reflected ℓ.coe_nonneg (nativeRate E a) (c ω) (hc ω) hx
        (probeDriver E a i p ℓ ω) (probeDriver_zero E a i p ℓ ω) t
    have hiff : ω ∈ comparisonHit E a i p ℓ α c hc ↔
        (X ω, Lp ω) ∈ {q : C(HorizonTime (ℓ : ℝ), ℝ) × C(HorizonTime (ℓ : ℝ), ℝ) |
          ∃ t, α ≤ liftedActivity ν (q.1 + q.2) t} := by
      simp only [comparisonHit, mem_ofPred_eq, heq]
    by_cases h : ω ∈ comparisonHit E a i p ℓ α c hc
    · rw [indicator_of_mem h]
      exact (indicator_of_mem (hiff.mp h) (fun _ ↦ (1 : ℝ))).symm
    · rw [indicator_of_notMem h]
      exact (indicator_of_notMem (fun h' ↦ h (hiff.mpr h')) (fun _ ↦ (1 : ℝ))).symm
  have hfreeze := MathFin.condExp_comp_prodMk_of_indep (ℱ.le p) hX hLm.aemeasurable hLind hg hint
  have hrep := probeLift_clock E a i hχ hn hlow p ℓ j0 (μ := μ)
  filter_upwards [condExp_congr_ae (m := ℱ p) hind, hfreeze, hx0] with ω h1 h2 hx hxα
  have hlim := clock_grid_formula hℓ (nativeRate E a) (hc ω) (hcn ω) hx Kp hBp hBpm hBpc hBp0 hxα
  have hval : condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω =
      μ.real {ω' | ∃ t, α ≤ liftedActivity (nativeRate E a)
        (clockG (nativeRate E a) (c ω) (hc ω) (activity E.observed a p ω i) Kp Bp hBpc ω') t} := by
    change μ[_ | ℱ p] ω = _
    rw [h1, h2, integral_map (f := fun y ↦ g (X ω, y)) hLm.aemeasurable
      (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    let S : Set Ω := {ω' | ∃ t, α ≤ liftedActivity ν (X ω + Lp ω') t}
    have hS : MeasurableSet S := by
      have hc' : Measurable (fun ω' ↦ liftedPath ν (X ω + Lp ω')) :=
        (continuous_liftedPath ν).measurable.comp (measurable_const.add hLm)
      have h := (compactFirstHit_measurable ℓ.coe_nonneg α).comp hc'
        (measurableSet_Iic : MeasurableSet (Iic (ℓ : ℝ≥0∞)))
      convert h using 1
      ext ω'
      simp only [S, mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_Iic]
      exact (compactFirstHit_horizon_iff ℓ α (liftedPath ν (X ω + Lp ω'))).symm
    have hfun : (fun ω' ↦ g (X ω, Lp ω')) = S.indicator 1 := rfl
    rw [hfun, integral_indicator_one hS]
    apply measureReal_congr
    filter_upwards [hrep] with ω' hω'
    have hcg : X ω + Lp ω' = clockG (nativeRate E a) (c ω) (hc ω) (activity E.observed a p ω i)
        Kp Bp hBpc ω' := by
      ext t
      change X ω t + Lp ω' t = X ω t + Bp (Kp.map t) ω'
      rw [hω' t]
      rfl
    change (∃ t, α ≤ liftedActivity ν (X ω + Lp ω') t) = (∃ t, α ≤ liftedActivity ν
      (clockG (nativeRate E a) (c ω) (hc ω) (activity E.observed a p ω i) Kp Bp hBpc ω') t)
    rw [hcg]
  rw [hval]
  exact hlim

omit [Fintype J] in
/-- For an initially aware target the comparison's conditional passage probability is one. -/
theorem condProb_comparison_aware (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ)
    (c : Ω → ℝ → ℝ) (hc : ∀ ω, IntervalIntegrable (c ω) volume 0 ℓ)
    (hm : StronglyMeasurable[(ℱ p).prod (borel ℝ)] (Function.uncurry c)) :
    ∀ᵐ ω ∂μ, α ≤ activity E.observed a p ω i →
      condProb (ℱ p) μ (comparisonHit E a i p ℓ α c hc) ω = 1 := by
  have hx0 : ∀ᵐ ω ∂μ, 0 ≤ activity E.observed a p ω i := by
    filter_upwards [E.observed.physical] with ω hω
    exact (hω a p).1 i
  have hxm := activity_measurable_at E a i p (ℱ := ℱ) (μ := μ)
  have hB : MeasurableSet[ℱ p] {ω | α ≤ activity E.observed a p ω i ∧
      0 ≤ activity E.observed a p ω i} :=
    (measurableSet_le measurable_const hxm).inter (measurableSet_le measurable_const hxm)
  have hH := comparisonHit_measurable E a i p ℓ α c hc hm
  have hon := condProb_mono_on (μ := μ) (ℱ.le p) hB MeasurableSet.univ hH (fun ω hω _ ↦
    ⟨⟨0, le_rfl, ℓ.coe_nonneg⟩, by
      rw [probeComparison, movingScalar_initial ℓ.coe_nonneg _ _ _ hω.2]
      exact hω.1⟩)
  have hu : condProb (ℱ p) μ univ = fun _ ↦ 1 := by
    simp only [condProb, indicator_univ]
    exact condExp_const (ℱ.le p) 1
  filter_upwards [hon, hx0, condProb_le_one (μ := μ) (ℱ.le p) hH] with ω h1 h2 h3 hα
  have := h1 ⟨hα, h2⟩
  rw [hu] at this
  exact le_antisymm h3 this

end
end MindFormal.A760RecallComparison
