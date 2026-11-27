import MindFormal.Run.A907OutputSupport.Word
import MindFormal.Tools.A907OutputSupport.LocalizedMass
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

/-! The probabilistic core of native output support. Condition on a time-zero
event of the start and the environment; steer the member's values by the
relation-free control on the value drivers alone, stopped at its state and
input stops; tilt by the bounded likelihood. On the tilted driver's tube the
word follows whenever the stop is beyond the horizon. Exits before the horizon
are caused at an action time by the world's fixed-history continuation, and the
consistent tilts lose no mass on that cause. Some level keeps positive mass. -/

namespace MindFormal.A907OutputSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Filter ItoFiltration
open A897NativeProbability A617Settling DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Matrix Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} {𝓔 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Fintype A]
  [Fintype J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The time-zero cell event of a word in windows, with silence after it. -/
def wordCell (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) {m : ℕ} (word : Fin m → Fin (N a)) (L U : Fin m → ℝ) : Set Ω :=
  {ω | (∀ k : Fin m, ∃ t ∈ Ioo (L k) (U k),
      (E.observed.records H ω a false).val.val k = (t, Sum.inl (word k))) ∧
    ∀ k, m ≤ k → (E.observed.records H ω a false).val.val k = emptyActionSlot (Fin (N a))}

set_option maxHeartbeats 8000000 in
-- the whole localization, tilt and steering argument elaborates as one proof
theorem support_core [ℱ.IsRightContinuous]
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : A)
    {Z : Type*} [MeasurableSpace Z] (ζ : Ω → Z)
    (Φ : ℝ≥0 → ((b : A) → FiniteActionHistory (Fin (N b))) → Z → GroupInput A N)
    (hΦ : Measurable fun p : ℝ≥0 × (ActionHistories A N × Z) ↦
      Φ p.1 (fun b ↦ actionPast p.1 (p.2.1 b).val) p.2.2)
    (hemit : ∀ t h ω, E.receipts.emit t h ω = Φ t h (ζ ω))
    (hbound : ∀ᵐ ω ∂μ, ∀ h : ActionHistories A N, ∀ T : ℝ≥0, ∃ U : ℝ, ∀ t ≤ T,
      ‖Φ t (fun b ↦ actionPast t (h b).val) (ζ ω)‖ ≤ U)
    (Jv : Finset J) (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ)
    (hσv : ∀ z i j, (E.observed.member a).amplitude z (.inr (.inr (.inl i))) j = σv i j)
    (hσvJ : ∀ i j, j ∉ Jv → σv i j = 0)
    (hposJ : (valueColumns σv Jv * (valueColumns σv Jv).transpose).PosDef)
    (h𝓔 : 𝓔 ≤ mΩ) (hζ𝓔 : Measurable[𝓔] ζ)
    (hjoint : ∀ s, Indep (ℱ s ⊔ 𝓔) (incrementsAfter (fun j : Jv ↦ B j) s) μ)
    {c : ℝ} {ℓ : Fin (n a) → V a → ℝ} (hc : 0 ≤ c)
    (hℓ : ∃ bt : Fin (n a) × V a, ℓ bt.1 bt.2 ≠ 0)
    (hout : ∀ z, (E.observed.member a).reads.output z = c * z.1.1 + ∑ b, ∑ τ, ℓ b τ * z.1.2 b τ)
    {H : ℝ≥0} {m : ℕ} (word : Fin m → Fin (N a))
    (hword : ∀ k, (E.observed.member a).reads.outputs (word k) = true)
    (L U s : Fin m → ℝ) (hLs : ∀ k, L k < s k)
    {δ R0 xC tr ρ : ℝ} (hδ : 0 < δ) (htr : 0 < tr) (hρ : 0 < ρ) (hs0 : ∀ k, tr ≤ s k)
    (hρpause : 2 * ρ < (E.observed.member a).pause false)
    (hsρU : ∀ k, s k + ρ < U k) (hsρH : ∀ k, s k + ρ ≤ H)
    (hsep : ∀ k k', k < k' → s k + (E.observed.member a).pause false < s k')
    {G : Set Ω} (hGm : MeasurableSet[ℱ 0 ⊔ 𝓔] G) (hG0 : μ G ≠ 0)
    (hGstart : ∀ ω ∈ G, ‖E.observed.path a 0 ω‖ ≤ R0)
    (hGmargin : ∀ ω ∈ G, ∀ i, (E.observed.member a).reads.outputs i = true →
      c * mindActivity (E.observed.path a 0 ω) i + projection ℓ (E.observed.path a 0 ω) i -
        (E.observed.member a).reads.actionBar ≤ -δ)
    (hGrel : ∀ ω ∈ G, ∀ k : Fin m, (k : ℕ) = 0 →
      ((E.observed.release a ω false : ℝ≥0) : ℝ) < s k)
    (hGact : ∀ᵐ ω ∂μ, ω ∈ G → ∀ i (t : ℝ≥0), t ≤ H + 1 →
      mindActivity (E.observed.path a t ω) i ≤ xC)
    (hGshort : ∀ᵐ ω ∂μ, ω ∈ G → ∀ i (t : ℝ≥0), (t : ℝ) ≤ tr →
      c * mindActivity (E.observed.path a t ω) i ≤
        c * mindActivity (E.observed.path a 0 ω) i + δ / 4) :
    0 < μ (wordCell E a H word L U) := by
  classical
  set R := E.observed with hR
  set 𝒢 : Filtration ℝ≥0 mΩ := enlarged ℱ h𝓔 with h𝒢
  have hℱ𝒢 : ℱ ≤ 𝒢 := fun t ↦ le_sup_left
  have hGm' : MeasurableSet G := 𝒢.le 0 _ hGm
  set μG := μ[|G] with hμG
  have : IsProbabilityMeasure μG := cond_isProbabilityMeasure hG0
  have hac : μG ≪ μ := cond_absolutelyContinuous
  have hGae : ∀ᵐ ω ∂μG, ω ∈ G := ae_cond_mem hGm'
  have hBvG : BrownianFiltration μG 𝒢 (fun j : Jv ↦ B j) :=
    conditioned_brownian (enlarged_brownian (brownian_sub hB Jv) h𝓔 hjoint) hGm hG0
  -- the design constants
  set pause := (R.member a).pause false
  set thr := (R.member a).reads.actionBar
  set low := thr - c * xC - 2 with hlow
  set high := thr + 2 with hhigh
  set Sℓ : ℝ := ∑ b, ∑ τ, |ℓ b τ| with hSℓ
  set Sσ : ℝ := ∑ z, ∑ j, |σv z j| with hSσ
  have hSℓ0 : 0 ≤ Sℓ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSσ0 : 0 ≤ Sσ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set lstar := |ℓ (Classical.choose hℓ).1 (Classical.choose hℓ).2| with hlstar_def
  have hlstar : 0 < lstar := abs_pos.mpr (Classical.choose_spec hℓ)
  set eps : ℝ := min δ 1 / 4 with heps
  set ε : ℝ := min δ 1 / (4 * ((1 + Sℓ) * (1 + Sσ))) with hε_def
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hε : 0 < ε := div_pos hmin (by positivity)
  have heps1 : eps ≤ δ / 4 := by
    rw [heps]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have heps2 : eps ≤ 1 / 4 := by
    rw [heps]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hSε : Sℓ * (Sσ * ε) ≤ eps := by
    rw [heps, hε_def]
    have h1 : Sℓ * Sσ ≤ (1 + Sℓ) * (1 + Sσ) := by nlinarith
    have h2 : 0 < (1 + Sℓ) * (1 + Sσ) := by positivity
    rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Dp : ℝ := 2 * (Sℓ * R0) + |low| + m * (|high| + Sℓ * R0 + |low|) with hDp
  set Vp : ℝ := (2 * (Sℓ * R0) + |low|) / tr + m * ((|high| + Sℓ * R0 + |low|) / ρ * 2)
    with hVp
  set Vb : ℝ := Vp / lstar with hVb
  set Vv : ℝ := R0 + Dp / lstar + Sσ * ε with hVv
  set S0 : ℝ := 1 + max (max xC R0) Vv with hS0
  -- the start projections and the steering velocity
  set P : Ω → Fin (N a) → ℝ := fun ω i ↦ projection ℓ (R.path a 0 ω) i with hP
  set vel : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ :=
    fun t ω ↦ steerVelocity ℓ hℓ word s ρ tr low high (P ω) t with hvel_def
  have hPm : Measurable[ℱ 0] (fun ω ↦ P ω) := by
    have hX := (R.adapted a 0).measurable
    let : MeasurableSpace Ω := ℱ 0
    refine Measurable.of_eval fun i ↦ ?_
    exact Finset.measurable_sum _ fun b _ ↦ Finset.measurable_sum _ fun τ _ ↦
      measurable_const.mul ((measurable_pi_apply _).comp hX)
  have hvel : Progressive ℱ vel := by
    intro T
    have h2 := steerVelocity_measurable₂ ℓ hℓ word s ρ tr low high
    have hP0 : Measurable[ℱ T] (fun ω ↦ P ω) := hPm.mono (ℱ.mono bot_le) le_rfl
    let : MeasurableSpace Ω := ℱ T
    have hP' : Measurable (fun p : Iic T × Ω ↦ (P p.2, (p.1 : ℝ≥0))) :=
      (hP0.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
    exact (h2.comp hP').stronglyMeasurable
  have hprojb : ∀ (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) i,
      |projection ℓ x i| ≤ Sℓ * ‖x‖ := by
    intro x i
    unfold projection
    rw [hSℓ, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (abs_nonneg _)
  have hPb : ∀ ω ∈ G, ∀ i, |P ω i| ≤ Sℓ * R0 := fun ω hω i ↦
    (hprojb _ i).trans (mul_le_mul_of_nonneg_left (hGstart ω hω) hSℓ0)
  have hR0 : ∀ ω ∈ G, 0 ≤ R0 := fun ω hω ↦ (norm_nonneg _).trans (hGstart ω hω)
  have hvelb : ∀ ω ∈ G, ∀ t, ‖vel t ω‖ ≤ Vb := by
    intro ω hω t
    have hR0' := hR0 ω hω
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦ ?_
    rw [Real.norm_eq_abs]
    refine (projectionLift_norm_le ℓ hℓ _ z).trans (div_le_div_of_nonneg_right ?_ hlstar.le)
    refine (profileRate_bound word s ρ tr low high (P ω) z.1 t).trans ?_
    have hPi := hPb ω hω z.1
    have hm1 : |min (P ω z.1) low - P ω z.1| ≤ 2 * (Sℓ * R0) + |low| := by
      have := abs_min_le_max_abs_abs (a := P ω z.1) (b := low)
      calc |min (P ω z.1) low - P ω z.1| ≤ |min (P ω z.1) low| + |P ω z.1| := abs_sub _ _
        _ ≤ (|P ω z.1| + |low|) + |P ω z.1| := by
            gcongr
            exact this.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (abs_nonneg _)))
        _ ≤ _ := by linarith
    have hm2 : |high - min (P ω z.1) low| ≤ |high| + Sℓ * R0 + |low| := by
      have := abs_min_le_max_abs_abs (a := P ω z.1) (b := low)
      calc |high - min (P ω z.1) low| ≤ |high| + |min (P ω z.1) low| := abs_sub _ _
        _ ≤ |high| + (|P ω z.1| + |low|) := by
            gcongr
            exact this.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (abs_nonneg _)))
        _ ≤ _ := by linarith
    rw [abs_of_pos htr, abs_of_pos hρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact add_le_add (div_le_div_of_nonneg_right hm1 htr.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hm2 hρ.le) (by norm_num)) (Nat.cast_nonneg m))
  -- levels, stops, controls and tilts
  set S0n : ℝ≥0 := S0.toNNReal with hS0n
  set Rk : ℕ → ℝ≥0 := fun K ↦ (max (K : ℝ) (S0 + Vb + 1)).toNNReal with hRk
  set Zst : ℝ≥0 → Ω → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
    fun t ω ↦ zeroLinks (R.path a t ω) with hZst
  set Uin : ℝ≥0 → Ω → Fin (N a) → ℝ := fun t ω ↦ R.input t ω a with hUin_def
  have hZc : ∀ ω, Continuous fun t ↦ Zst t ω := fun ω ↦
    zeroLinks_continuous.comp (R.continuous a ω)
  have hZa : StronglyAdapted ℱ Zst := fun t ↦
    zeroLinks_continuous.comp_stronglyMeasurable (R.adapted a t)
  have hUin : Progressive ℱ Uin := progressive_group_apply R.input_progressive a
  set σK : ℕ → Ω → WithTop ℝ≥0 := fun K ω ↦
    min (min (exitTime Zst S0n ω) (occupationStop Uin (K : ℝ≥0) ω)) ((H + 1 : ℝ≥0) : WithTop ℝ≥0)
    with hσK_def
  have hσK : ∀ K, IsStoppingTime ℱ (σK K) := fun K ↦
    ((isStoppingTime_exitTime hZa hZc S0n).min
      (isStoppingTime_occupationStop hUin (K : ℝ≥0))).min_const (H + 1 : ℝ≥0)
  have hσK𝒢 : ∀ K, IsStoppingTime 𝒢 (σK K) := fun K t ↦ hℱ𝒢 t _ (hσK K t)
  have hσmono : ∀ K K', K ≤ K' → ∀ ω, σK K ω ≤ σK K' ω := fun K K' h ω ↦
    min_le_min (min_le_min le_rfl (occupationStop_mono hUin ω (by exact_mod_cast h))) le_rfl
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hG0
  have hR00 : 0 ≤ R0 := hR0 ω₀ hω₀
  have hS0pos : 1 ≤ S0 := by
    rw [hS0]
    have : 0 ≤ max (max xC R0) Vv := (le_max_right xC R0).trans' hR00 |>.trans
      (le_max_left _ _)
    linarith
  have hVb0 : 0 ≤ Vb := by
    rw [hVb, hVp]
    positivity
  have hRk1 : ∀ K, 1 ≤ Rk K := fun K ↦ by
    have h : (1 : ℝ) ≤ max (K : ℝ) (S0 + Vb + 1) := le_max_of_le_right (by linarith)
    calc (1 : ℝ≥0) = (1 : ℝ).toNNReal := Real.toNNReal_one.symm
      _ ≤ _ := Real.toNNReal_le_toNNReal h
  set uK : ℕ → ℝ≥0 → Ω → Jv → ℝ := fun K ↦
    stoppedControl E a (valueColumns σv Jv) (Rk K) vel (σK K) with huK_def
  have huK : ∀ K, Progressive 𝒢 (uK K) := fun K ↦
    progressive_mono (stoppedControl_progressive E a _ _ hvel (hσK K)) hℱ𝒢
  have hUbex : ∀ K, ∃ U : ℝ≥0, ∀ t ω, ‖uK K t ω‖ ≤ U := fun K ↦
    stoppedControl_bound E a _ _ vel _
  set Ub : ℕ → ℝ≥0 := fun K ↦ Classical.choose (hUbex K) with hUb_def
  have hUb : ∀ K t ω, ‖uK K t ω‖ ≤ Ub K := fun K ↦ Classical.choose_spec (hUbex K)
  set f : ℕ → Jv → Lp ℝ 2 (predMeasure 𝒢 μG H) := fun K ↦
    progressiveLp (μ := μG) (huK K) (Ub K) (hUb K) H with hf_def
  have hfb : ∀ K j, ∀ᵐ p ∂predMeasure 𝒢 μG H, |f K j p| ≤ Ub K := fun K ↦
    progressiveLp_bound (μ := μG) (huK K) (Ub K) (hUb K) H
  set Q : ℕ → Measure Ω := fun K ↦ boundedTilt hBvG H (f K) with hQ_def
  have hQprob : ∀ K, IsProbabilityMeasure (Q K) := fun K ↦
    boundedTilt_isProbabilityMeasure hBvG H (f K) (Ub K) (Ub K).coe_nonneg (hfb K)
  have hQac : ∀ K, Q K ≪ μG := fun K ↦ (boundedTilt_equivalent hBvG H (f K)).1
  set W : ℕ → Ω → Jv → C(Icc (0 : ℝ≥0) H, ℝ) := fun K ↦
    boundedCorrectedPaths hBvG H (f K) (Ub K) (Ub K).coe_nonneg with hW_def
  have hlaw : ∀ K, IdentDistrib (W K) (sourcePaths hBvG H) (Q K) μG := fun K ↦
    bounded_corrected_paths_law hBvG H (f K) (Ub K) (Ub K).coe_nonneg (hfb K)
  set cv := μG {ω | ‖sourcePaths hBvG H ω‖ < ε} with hcv_def
  have hcv : 0 < cv := by
    have h := value_wiener_ball_positive hBvG H (fun _ ↦ 0) (fun _ ↦ rfl) hε
    have h0 : (fun _ : Jv ↦ (0 : C(Icc (0 : ℝ≥0) H, ℝ))) = 0 := rfl
    rw [h0] at h
    simpa only [sub_zero] using h
  have htube : ∀ K, Q K {ω | ‖W K ω‖ < ε} = cv := fun K ↦
    (hlaw K).measure_mem_eq (measurableSet_lt measurable_norm measurable_const)
  have hVbRk : ∀ K, Vb ≤ Rk K := fun K ↦ by
    change Vb ≤ ((max (K : ℝ) (S0 + Vb + 1)).toNNReal : ℝ)
    exact (le_max_of_le_right (by linarith)).trans (Real.le_coe_toNNReal _)
  have hKRk : ∀ K : ℕ, (K : ℝ) ≤ Rk K := fun K ↦ by
    change (K : ℝ) ≤ ((max (K : ℝ) (S0 + Vb + 1)).toNNReal : ℝ)
    exact (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hS0Rk : ∀ K, (S0n : ℝ) ≤ Rk K := fun K ↦ by
    change (S0.toNNReal : ℝ) ≤ ((max (K : ℝ) (S0 + Vb + 1)).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by linarith)]
    exact (le_max_of_le_right (by linarith)).trans (Real.le_coe_toNNReal _)
  have hRkmono : ∀ K K', K ≤ K' → Rk K ≤ Rk K' := fun K K' h ↦
    Real.toNNReal_le_toNNReal (max_le_max (by exact_mod_cast h) le_rfl)
  have hσfin : ∀ K ω, σK K ω ≤ ((H + 1 : ℝ≥0) : WithTop ℝ≥0) := fun K ω ↦ min_le_right _ _
  -- tracking for every level
  have htrack := fun K ↦ link_free_tracking E a floor σv hσv hσvJ hposJ hac hBvG vel (Rk K)
    (hRk1 K) (σK K) (huK K) (hUb K) H
  -- the good set
  set Good : Set Ω := {ω | ω ∈ G ∧ (∀ t, PhysicalMindState (R.path a t ω)) ∧
      (∀ i (t : ℝ≥0), t ≤ H + 1 → mindActivity (R.path a t ω) i ≤ xC) ∧
      (∀ i (t : ℝ≥0), (t : ℝ) ≤ tr → c * mindActivity (R.path a t ω) i ≤
        c * mindActivity (R.path a 0 ω) i + δ / 4) ∧
      (∀ i l (C' : ℝ), (∀ t ≤ H + 1, mindActivity (R.path a t ω) i ≤ C') →
        ∀ t ≤ H + 1, mindTrace (R.path a t ω) i l ≤ max (mindTrace (R.path a 0 ω) i l) C') ∧
      (∀ K (t : Icc (0 : ℝ≥0) H), (t : WithTop ℝ≥0) ≤ σK K ω →
        (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 (t : ℝ≥0) → ‖vel s ω‖ ≤ Rk K ∧
          ‖R.input s ω a‖ ≤ Rk K ∧ ‖zeroLinks (R.path a s ω)‖ ≤ Rk K) →
        ∀ i : ValueIndex (Fin (N a)) (n a) (V a),
          R.path a t ω (.inr (.inr (.inl i))) = R.path a 0 ω (.inr (.inr (.inl i))) +
            (∫ s in Ioc 0 (t : ℝ≥0), vel s ω i ∂timeMeasure) + ∑ j : Jv, σv i j * W K ω j t) ∧
      (∀ h : ActionHistories A N, ∀ T : ℝ≥0, ∃ U : ℝ, ∀ t ≤ T,
        ‖Φ t (fun b ↦ actionPast t (h b).val) (ζ ω)‖ ≤ U)} with hGood_def
  have hGood : ∀ᵐ ω ∂μG, ω ∈ Good := by
    filter_upwards [hGae, hac.ae_le R.physical, hac.ae_le hGact, hac.ae_le hGshort,
      hac.ae_le (trace_bound E a (H + 1)), ae_all_iff.mpr htrack, hac.ae_le hbound]
      with ω h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, fun t ↦ h2 a t, h3 h1, h4 h1, h5, h6, h7⟩
  -- the box before the stop
  have hbox : ∀ ω ∈ Good, ∀ K (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ σK K ω →
      ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → ‖vel s ω‖ ≤ Rk K ∧ ‖R.input s ω a‖ ≤ Rk K ∧
        ‖zeroLinks (R.path a s ω)‖ ≤ Rk K := by
    intro ω hω K t ht
    have hocc : (t : WithTop ℝ≥0) ≤ occupationStop Uin K ω :=
      ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hexit : (t : WithTop ℝ≥0) ≤ exitTime Zst S0n ω :=
      ht.trans ((min_le_left _ _).trans (min_le_left _ _))
    filter_upwards [ae_input_le_of_le_occupationStop hUin K ω hocc] with s hs hsI
    refine ⟨(hvelb ω hω.1 s).trans (hVbRk K), (hs hsI).trans (hKRk K), ?_⟩
    exact (norm_le_of_le_exitTime (hZc ω) hsI.1
      ((WithTop.coe_le_coe.mpr hsI.2).trans hexit)).trans (hS0Rk K)
  have hs0' : ∀ k, 0 ≤ s k := fun k ↦ htr.le.trans (hs0 k)
  -- the values up to the stop, and their projections
  have hrep : ∀ ω ∈ Good, ∀ K (t : ℝ≥0) (ht : t ≤ H), (t : WithTop ℝ≥0) ≤ σK K ω →
      ∀ z : ValueIndex (Fin (N a)) (n a) (V a),
        R.path a t ω (.inr (.inr (.inl z))) = R.path a 0 ω (.inr (.inr (.inl z))) +
          projectionLift (readWeight ℓ hℓ) (readWeight_ne ℓ hℓ)
            (fun i ↦ profile word s ρ tr low high (P ω) i t) z +
          ∑ j : Jv, σv z j * W K ω j ⟨t, bot_le, ht⟩ := by
    intro ω hω K t ht htσ z
    have h := hω.2.2.2.2.2.1 K ⟨t, bot_le, ht⟩ htσ (hbox ω hω K t htσ) z
    rw [h, steerVelocity_integral ℓ hℓ word s (P ω) hρ htr hs0' t z]
  have hWj : ∀ K ω (j : Jv) (t : Icc (0 : ℝ≥0) H), |W K ω j t| ≤ ‖W K ω‖ := fun K ω j t ↦
    (ContinuousMap.norm_coe_le_norm (W K ω j) t).trans (norm_le_pi_norm (W K ω) j)
  have hrow : ∀ (z : ValueIndex (Fin (N a)) (n a) (V a)) (w : Jv → ℝ),
      |∑ j : Jv, σv z j * w j| ≤ Sσ * ‖w‖ := by
    intro z w
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Jv, |σv z j * w j| ≤ ∑ j : Jv, |σv z j| * ‖w‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j) (abs_nonneg _)
      _ = (∑ j ∈ Jv, |σv z j|) * ‖w‖ := by
          rw [← Finset.sum_mul, Finset.sum_coe_sort Jv (fun j ↦ |σv z j|)]
      _ ≤ (∑ j, |σv z j|) * ‖w‖ := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Jv)
            fun j _ _ ↦ abs_nonneg _) (norm_nonneg _)
      _ ≤ Sσ * ‖w‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun z ↦ ∑ j, |σv z j|)
            (fun z _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
          (norm_nonneg _)
  have hWt : ∀ K ω (t : Icc (0 : ℝ≥0) H), ‖fun j : Jv ↦ W K ω j t‖ ≤ ‖W K ω‖ := fun K ω t ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs]; exact hWj K ω j t
  have hprojrep : ∀ ω ∈ Good, ∀ K (t : ℝ≥0) (ht : t ≤ H), (t : WithTop ℝ≥0) ≤ σK K ω →
      ‖W K ω‖ < ε → ∀ i, |projection ℓ (R.path a t ω) i -
        (P ω i + profile word s ρ tr low high (P ω) i t)| ≤ eps := by
    intro ω hω K t ht htσ hW i
    have hsum : projection ℓ (R.path a t ω) i = P ω i + profile word s ρ tr low high (P ω) i t +
        ∑ b, ∑ τ, ℓ b τ * ∑ j : Jv, σv (i, b, τ) j * W K ω j ⟨t, bot_le, ht⟩ := by
      have hl := projection_lift ℓ hℓ (fun i ↦ profile word s ρ tr low high (P ω) i t) i
      simp only [projection, hP, mindValue]
      simp_rw [hrep ω hω K t ht htσ, mul_add, Finset.sum_add_distrib]
      rw [hl]
      rfl
    rw [hsum, add_sub_cancel_left]
    calc |∑ b, ∑ τ, ℓ b τ * ∑ j : Jv, σv (i, b, τ) j * W K ω j ⟨t, bot_le, ht⟩|
        ≤ ∑ b, ∑ τ, |ℓ b τ| * (Sσ * ε) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact (hrow _ _).trans (mul_le_mul_of_nonneg_left
            ((hWt K ω ⟨t, bot_le, ht⟩).trans hW.le) hSσ0)
      _ = Sℓ * (Sσ * ε) := by rw [hSℓ, Finset.sum_mul]; simp_rw [Finset.sum_mul]
      _ ≤ eps := hSε
  have hmin1 : ∀ ω ∈ G, ∀ i, |min (P ω i) low - P ω i| ≤ 2 * (Sℓ * R0) + |low| := by
    intro ω hω i
    have hPi := hPb ω hω i
    have := abs_min_le_max_abs_abs (a := P ω i) (b := low)
    calc |min (P ω i) low - P ω i| ≤ |min (P ω i) low| + |P ω i| := abs_sub _ _
      _ ≤ (|P ω i| + |low|) + |P ω i| := by
          gcongr
          exact this.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _)))
      _ ≤ _ := by linarith
  have hmin2 : ∀ ω ∈ G, ∀ i, |high - min (P ω i) low| ≤ |high| + Sℓ * R0 + |low| := by
    intro ω hω i
    have hPi := hPb ω hω i
    have := abs_min_le_max_abs_abs (a := P ω i) (b := low)
    calc |high - min (P ω i) low| ≤ |high| + |min (P ω i) low| := abs_sub _ _
      _ ≤ |high| + (|P ω i| + |low|) := by
          gcongr
          exact this.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
            (le_add_of_nonneg_left (abs_nonneg _)))
      _ ≤ _ := by linarith
  have hprofb : ∀ ω ∈ G, ∀ i (t : ℝ), |profile word s ρ tr low high (P ω) i t| ≤ Dp := by
    intro ω hω i t
    unfold profile
    refine (abs_add_le _ _).trans ?_
    rw [hDp]
    refine add_le_add ?_ ?_
    · rw [abs_mul, abs_of_nonneg (clamp01_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (clamp01_le_one _)).trans (hmin1 ω hω i)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
        (g := fun _ ↦ |high| + Sℓ * R0 + |low|) fun k _ ↦ ?_) (le_of_eq ?_))
      · split_ifs
        · rw [abs_mul, abs_of_nonneg (tent_nonneg hρ)]
          exact (mul_le_of_le_one_right (abs_nonneg _) tent_le_one).trans (hmin2 ω hω i)
        · simp only [abs_zero]
          exact add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hSℓ0 (hR0 ω hω)))
            (abs_nonneg _)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvalb : ∀ ω ∈ Good, ∀ K (t : ℝ≥0) (ht : t ≤ H), (t : WithTop ℝ≥0) ≤ σK K ω →
      ‖W K ω‖ < ε → ∀ z, |R.path a t ω (.inr (.inr (.inl z)))| ≤ Vv := by
    intro ω hω K t ht htσ hW z
    rw [hrep ω hω K t ht htσ z, hVv]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (norm_le_pi_norm (R.path a 0 ω) _).trans (hGstart ω hω.1)
    · exact (projectionLift_norm_le ℓ hℓ _ z).trans
        (div_le_div_of_nonneg_right (hprofb ω hω.1 z.1 t) hlstar.le)
    · exact (hrow z _).trans (mul_le_mul_of_nonneg_left
        ((hWt K ω ⟨t, bot_le, ht⟩).trans hW.le) hSσ0)
  have hstate : ∀ ω ∈ Good, ∀ K (t : ℝ≥0) (ht : t ≤ H), (t : WithTop ℝ≥0) ≤ σK K ω →
      ‖W K ω‖ < ε → ‖zeroLinks (R.path a t ω)‖ ≤ S0 - 1 := by
    intro ω hω K t ht htσ hW
    have hM : S0 - 1 = max (max xC R0) Vv := by rw [hS0]; ring
    rw [hM]
    have hM0 : 0 ≤ max (max xC R0) Vv := (le_max_right xC R0).trans' hR00 |>.trans
      (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg hM0).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have htH1 : t ≤ H + 1 := ht.trans (le_add_of_nonneg_right zero_le_one)
    rcases k with ij | (i | (z | il))
    · simp only [zeroLinks, Sum.elim_inl, abs_zero]
      exact hM0
    · change |mindActivity (R.path a t ω) i| ≤ _
      rw [abs_of_nonneg ((hω.2.1 t).1 i)]
      exact (hω.2.2.1 i t htH1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · change |R.path a t ω (.inr (.inr (.inl z)))| ≤ _
      exact (hvalb ω hω K t ht htσ hW z).trans (le_max_right _ _)
    · change |mindTrace (R.path a t ω) il.1 il.2| ≤ _
      rw [abs_of_nonneg ((hω.2.1 t).2 il.1 il.2)]
      have hr := hω.2.2.2.2.1 il.1 il.2 xC (hω.2.2.1 il.1) t htH1
      have hr0 : mindTrace (R.path a 0 ω) il.1 il.2 ≤ R0 :=
        (le_abs_self _).trans ((norm_le_pi_norm (R.path a 0 ω) _).trans (hGstart ω hω.1))
      refine hr.trans (max_le ?_ ?_)
      · exact hr0.trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (le_max_left _ _).trans (le_max_left _ _)
  -- the word on the tube when the stop is past the horizon
  have hclaimA : ∀ K, ∀ ω ∈ Good, ‖W K ω‖ < ε → ((H : ℝ≥0) : WithTop ℝ≥0) < σK K ω →
      ω ∈ wordCell E a H word L U := by
    intro K ω hω hW hH
    exact word_of_steering E a hc hout word hword L U s (P ω) hρ htr hδ hlow hhigh heps1 heps2
      hs0 hρpause hLs hsρU hsρH hsep hω.2.1 (hGrel ω hω.1) (hGmargin ω hω.1)
      (fun i t ht ↦ hω.2.2.1 i t (ht.trans (le_add_of_nonneg_right zero_le_one)))
      hω.2.2.2.1
      (fun t ht ↦ hprojrep ω hω K t ht ((WithTop.coe_le_coe.mpr ht).trans hH.le) hW)
  -- exit causes: the start, or an action slot within the horizon
  set capH := slotCap E (H + 1) with hcapH
  let τc : Option (A × Fin capH) → Ω → ℝ≥0 := fun cc ω ↦ match cc with
    | none => 0
    | some p => slotStop R (H + 1) p.1 p.2 ω
  let histc : Option (A × Fin capH) → Ω → ActionHistories A N :=
    fun cc ω b' ↦ R.records (τc cc ω) ω b' false
  have hS0n : (S0n : ℝ) = S0 := Real.coe_toNNReal _ (by linarith)
  have hclaimB : ∀ K : ℕ, ∀ ω ∈ Good, ‖W K ω‖ < ε → σK K ω ≤ ((H : ℝ≥0) : WithTop ℝ≥0) →
      ∃ cc, (τc cc ω : WithTop ℝ≥0) ≤ σK K ω ∧
        0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω) := by
    intro K ω hω hW hσH
    have hH1 : ((H : ℝ≥0) : WithTop ℝ≥0) < ((H + 1 : ℝ≥0) : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.mpr (lt_add_one H)
    have hσdef : σK K ω = min (min (exitTime Zst S0n ω) (occupationStop Uin (K : ℝ≥0) ω))
        ((H + 1 : ℝ≥0) : WithTop ℝ≥0) := rfl
    have hmin : min (exitTime Zst S0n ω) (occupationStop Uin (K : ℝ≥0) ω) ≤
        ((H : ℝ≥0) : WithTop ℝ≥0) := by
      by_contra h
      push Not at h
      rw [hσdef] at hσH
      exact absurd hσH (not_le.mpr (lt_min h hH1))
    have hσeq : σK K ω = min (exitTime Zst S0n ω) (occupationStop Uin (K : ℝ≥0) ω) := by
      rw [hσdef]
      exact min_eq_left (hmin.trans hH1.le)
    rcases le_total (exitTime Zst S0n ω) (occupationStop Uin (K : ℝ≥0) ω) with heo | hoe
    · exfalso
      rw [min_eq_left heo] at hmin hσeq
      have hne : exitTime Zst S0n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hmin
      obtain ⟨e', he'⟩ : ∃ e' : ℝ≥0, exitTime Zst S0n ω = e' :=
        ⟨(exitTime Zst S0n ω).untop hne, (WithTop.coe_untop _ hne).symm⟩
      have hnorm := norm_at_exitTime (hZc ω) he'
      have he'H : e' ≤ H := WithTop.coe_le_coe.mp (he' ▸ hmin)
      have he'σ : (e' : WithTop ℝ≥0) ≤ σK K ω := by rw [hσeq, he']
      have hb := hstate ω hω K e' he'H he'σ hW
      change (S0n : ℝ) ≤ ‖zeroLinks (R.path a e' ω)‖ at hnorm
      rw [hS0n] at hnorm
      exact (sub_lt_self S0 one_pos).not_ge (hnorm.trans hb)
    · rw [min_eq_right hoe] at hmin hσeq
      have hne : occupationStop Uin (K : ℝ≥0) ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hmin
      obtain ⟨o', ho'⟩ : ∃ o' : ℝ≥0, occupationStop Uin (K : ℝ≥0) ω = o' :=
        ⟨(occupationStop Uin (K : ℝ≥0) ω).untop hne, (WithTop.coe_untop _ hne).symm⟩
      have ho'H : o' ≤ H := WithTop.coe_le_coe.mp (ho' ▸ hmin)
      have hpos : ∀ t : ℝ≥0, o' < t → t ≤ H + 1 → 0 < timeMeasure
          {s | s ∈ Ioc o' t ∧ (((K : ℝ≥0)) : ℝ) < ‖E.observed.input s ω a‖} := fun t hot _ ↦
        excess_after_stop hUin (K : ℝ≥0) ω ho' hot
      rcases exit_cause E Φ ζ hemit a (H' := H + 1) (K := (K : ℝ≥0)) (ω := ω) (σ := o')
          (lt_of_le_of_lt ho'H (lt_add_one H)) hpos with h0 | ⟨b, k, hk, hstop, hexc⟩
      · refine ⟨none, ?_, h0⟩
        change ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ σK K ω
        rw [hσeq, ho']
        exact WithTop.coe_le_coe.mpr bot_le
      · refine ⟨some (b, ⟨k, hk⟩), ?_, hexc⟩
        change ((slotStop R (H + 1) b k ω : ℝ≥0) : WithTop ℝ≥0) ≤ σK K ω
        rw [hσeq, ho']
        exact WithTop.coe_le_coe.mpr hstop
  -- each candidate time is a stopping time, and its cause is known there
  have hτc : ∀ cc, IsStoppingTime ℱ (fun ω ↦ (τc cc ω : WithTop ℝ≥0)) := by
    intro cc
    cases cc with
    | none => exact isStoppingTime_const ℱ (0 : ℝ≥0)
    | some p => exact slotStop_isStoppingTime R (H + 1) p.1 p.2
  have hτc𝒢 : ∀ cc, IsStoppingTime 𝒢 (fun ω ↦ (τc cc ω : WithTop ℝ≥0)) := fun cc t ↦
    hℱ𝒢 t _ (hτc cc t)
  have hFmeas : ∀ cc (K : ℕ), MeasurableSet[(hτc𝒢 cc).measurableSpace]
      {ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} := fun cc K ↦
    cause_measurable R hℱ𝒢 (hζ𝓔.mono le_sup_right le_rfl) hΦ a (K : ℝ≥0) (H + 1) (hτc cc)
      (hτc𝒢 cc)
  -- the integrands of two levels agree before the smaller stop
  have htime0 : ∀ᵐ t ∂timeMeasure, t ≠ (0 : ℝ≥0) := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [show {a : ℝ≥0 | a = 0} = {(0 : ℝ≥0)} from rfl, MathFin.ItoIntegralL2.timeMeasure,
      MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.comap_apply, Set.image_singleton, NNReal.coe_zero,
      Real.volume_singleton]
  have hagree : ∀ K K', K ≤ K' → ∀ᵐ ω ∂μG, ∀ᵐ t ∂timeMeasure,
      ((t : ℝ≥0) : WithTop ℝ≥0) ≤ σK K ω → uK K' t ω = uK K t ω := by
    intro K K' hKK'
    filter_upwards [hGood] with ω hω
    have hfin : σK K ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσfin K ω)
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, σK K ω = T := ⟨(σK K ω).untop hfin,
      (WithTop.coe_untop _ hfin).symm⟩
    filter_upwards [hbox ω hω K T (le_of_eq hT.symm), htime0] with t ht ht0 htσ
    have htT : t ≤ T := WithTop.coe_le_coe.mp (hT ▸ htσ)
    obtain ⟨h1, h2, h3⟩ := ht ⟨pos_iff_ne_zero.mpr ht0, htT⟩
    exact stoppedControl_agree E a (valueColumns σv Jv) (hRkmono K K' hKK') (hRk1 K) vel
      (hσmono K K' hKK') htσ h1 h2 h3
  -- the consistent tilts lose no mass on each cause
  have hvanish : ∀ cc, Tendsto (fun K : ℕ ↦
      Q K ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
        {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω})) atTop (𝓝 0) := by
    intro cc
    refine consistent_cause_vanishes μG Q hQac (fun K ↦ {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω})
      (fun K ↦ (hτc𝒢 cc).measurableSpace_le _
        ((hτc𝒢 cc).measurableSet_le_stopping_time (hσK𝒢 K)))
      (fun K K' h ω hω ↦ le_trans hω (hσmono K K' h ω)) (hτc𝒢 cc).measurableSpace_le
      ?_ 1 ENNReal.one_ne_top (fun K ↦ prob_le_one) _ (hFmeas cc) ?_ ?_
    · intro K K' hKK' S hS
      have hS' : MeasurableSet[(hσK𝒢 K).measurableSpace]
          (S ∩ {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω}) :=
        IsStoppingTime.measurableSpace_mono ((hτc𝒢 cc).min (hσK𝒢 K)) (hσK𝒢 K)
          (fun ω ↦ min_le_right _ _) _
          ((hτc𝒢 cc).measurableSet_inter_le (hσK𝒢 K) S hS)
      have hgσ : ∀ j, restrictPred (stopSet (σK K)) (measurableSet_stopSet (hσK𝒢 K))
          (f K' j - f K j) = 0 := fun j ↦
        progressiveLp_agree (huK K) (huK K') (hUb K) (hUb K') H (hσK𝒢 K) (hagree K K' hKK') j
      have hf : f K' = fun j ↦ f K j + (f K' j - f K j) := funext fun j ↦
        (add_sub_cancel _ _).symm
      change boundedTilt hBvG H (f K') _ = boundedTilt hBvG H (f K) _
      rw [hf]
      refine gated_tilt_event hBvG H (f K) (fun j ↦ f K' j - f K j) ((Ub K : ℝ) + Ub K')
        (by positivity) (fun j ↦ ?_) (fun j ↦ ?_) (hσK𝒢 K) hgσ hS'
      · filter_upwards [hfb K j] with p hp
        exact hp.trans (le_add_of_nonneg_right (Ub K').coe_nonneg)
      · filter_upwards [hfb K j, hfb K' j, Lp.coeFn_sub (f K' j) (f K j)] with p hp hp' hs
        rw [hs, Pi.sub_apply]
        exact (abs_sub _ _).trans (by linarith only [hp, hp'])
    · intro K K' hKK' ω hω
      exact lt_of_lt_of_le hω (fixedExcess_antitone Φ a (H + 1) (histc cc ω) (ζ ω) hKK')
    · rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hGood] with ω hω hmem
      obtain ⟨K, hK⟩ := fixedExcess_eventually_zero Φ a (H + 1) (histc cc ω) (ζ ω)
        (hω.2.2.2.2.2.2 (histc cc ω) (H + 1))
      have := mem_iInter.mp hmem K
      simp only [mem_ofPred_eq, hK, lt_self_iff_false] at this
  -- combine: some level keeps positive mass on the tube past the horizon
  have hsum : Tendsto (fun K : ℕ ↦ ∑ cc, Q K
      ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
        {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω})) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun cc _ ↦ hvanish cc
  obtain ⟨K, hK⟩ := (hsum.eventually (gt_mem_nhds hcv)).exists
  set good := {ω | ‖W K ω‖ < ε} ∩ {ω | ((H : ℝ≥0) : WithTop ℝ≥0) < σK K ω} ∩ Good
  have hincl : {ω | ‖W K ω‖ < ε} ⊆ Goodᶜ ∪ good ∪ ⋃ cc,
      ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
        {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω}) := by
    intro ω hW
    by_cases hg : ω ∈ Good
    · by_cases hH : ((H : ℝ≥0) : WithTop ℝ≥0) < σK K ω
      · exact Or.inl (Or.inr ⟨⟨hW, hH⟩, hg⟩)
      · push Not at hH
        obtain ⟨cc, hcc1, hcc2⟩ := hclaimB K ω hg hW hH
        exact Or.inr (mem_iUnion.mpr ⟨cc, hcc2, hcc1⟩)
    · exact Or.inl (Or.inl hg)
  have hQnull : Q K Goodᶜ = 0 := hQac K (ae_iff.mp hGood)
  have hgood : 0 < Q K good := by
    by_contra h
    push Not at h
    have h0 : Q K good = 0 := le_antisymm h bot_le
    have hle : cv ≤ ∑ cc, Q K
        ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
          {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω}) := by
      calc cv = Q K {ω | ‖W K ω‖ < ε} := (htube K).symm
        _ ≤ Q K (Goodᶜ ∪ good ∪ ⋃ cc,
            ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
              {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω})) := measure_mono hincl
        _ ≤ Q K (Goodᶜ ∪ good) + Q K (⋃ cc,
            ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
              {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω})) := measure_union_le _ _
        _ ≤ (Q K Goodᶜ + Q K good) + ∑ cc, Q K
            ({ω | 0 < fixedExcess Φ a (K : ℝ≥0) (H + 1) (histc cc ω) (ζ ω)} ∩
              {ω | (τc cc ω : WithTop ℝ≥0) ≤ σK K ω}) :=
            add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le _ _)
        _ = _ := by rw [hQnull, h0, add_zero, zero_add]
    exact absurd hK (not_lt.mpr hle)
  have hμG : 0 < μG good := pos_iff_ne_zero.mpr fun h ↦ (ne_of_gt hgood) (hQac K h)
  have hcell : 0 < μG (wordCell E a H word L U) := lt_of_lt_of_le hμG (measure_mono
    fun ω hω ↦ hclaimA K ω hω.2 hω.1.1 hω.1.2)
  exact pos_iff_ne_zero.mpr fun h ↦ (ne_of_gt hcell) (hac h)

end
end MindFormal.A907OutputSupport
