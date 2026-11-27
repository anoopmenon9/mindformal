/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.Moment
import MindFormal.Tools.A699Shared.CutFiltration
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology A699Shared
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB} {G : Fin N → ℝ}

private theorem bounded_moment (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) (K : ℕ) (H : ℝ≥0) :
    ∃ D : Ω → ℝ≥0∞, (∫⁻ ω, D ω ∂μ) < ⊤ ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H, (∀ i, act E i 0 ω ≤ (K : ℝ)) →
        ENNReal.ofReal (actMoment E t ω) ≤ D ω := by
  let c := (K : ℝ) + (1 - (member E).drift.activity.g)
  let V (i : Fin N) (ω : Ω) := ‖winNoise C i 0 H ω‖ₑ ^ 2
  let d (i : Fin N) (ω : Ω) := ENNReal.ofReal (2 * c^2) + 8 * V i ω
  have hm i : Measurable (V i) := by
    exact (winNoise_measurable C i 0 H).enorm.pow_const 2
  have hd (i : Fin N) : Measurable (d i) :=
    measurable_const.add (measurable_const.mul (hm i))
  refine ⟨fun ω ↦ ∑ i, d i ω, ?_, ?_⟩
  · rw [lintegral_finsetSum _ (fun i _ ↦ hd i)]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    change (∫⁻ ω, ENNReal.ofReal (2 * c^2) + 8 * V i ω ∂μ) < ⊤
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (hm i)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top (by norm_num) (winNoise_square_finite C i 0 H)⟩
  · filter_upwards [ae_all_iff.mpr (fun i ↦ act_window_bound C floor i 0 H), act_nonneg E]
      with ω hw hn t ht h0
    rw [actMoment, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    have hup : act E i t ω ≤ c + 2 * ‖winNoise C i 0 H ω‖ := by
      have hwin := hw i t bot_le (by simpa only [zero_add] using ht)
      dsimp [c]
      linarith [h0 i]
    have hsq : act E i t ω ^ 2 ≤ 2 * c^2 + 8 * ‖winNoise C i 0 H ω‖^2 := by
      have hx := hn i t
      nlinarith [mul_nonneg (sub_nonneg.mpr hup) (show 0 ≤ c + 2 * ‖winNoise C i 0 H ω‖ +
        act E i t ω by linarith), sq_nonneg (c - 2 * ‖winNoise C i 0 H ω‖)]
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    unfold d V
    congr 1
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    norm_num

/-- Apply the deterministic conditional moment estimate on each disjoint
upper-grid slice of the entering time. -/
private theorem moment_upper (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (r : ℝ≥0) (m : ℕ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (BrownianFiltration.upperTime m (τ ω) + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(member E).drift.activity.ν * r)) *
        ∫⁻ ω in A, ENNReal.ofReal (actMoment E (BrownianFiltration.upperTime m (τ ω)) ω) ∂μ +
      ENNReal.ofReal ((1 - Real.exp (-(member E).drift.activity.ν * r)) * momentStar E G) * μ A := by
  let U (k : ℕ) := A ∩ {ω | BrownianFiltration.upperIndex m (τ ω) = k}
  let t (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (m + 1)
  have hm k : MeasurableSet[ℱ (t k)] (U k) :=
    BrownianFiltration.measurableSet_upperIndex_slice hτ hA m k
  have hm' k : MeasurableSet (U k) := ℱ.le _ _ (hm k)
  have hd : Pairwise (fun k l ↦ Disjoint (U k) (U l)) := fun k l hkl ↦ disjoint_left.mpr
    fun _ wk wl ↦ hkl (wk.2.symm.trans wl.2)
  have hU : (⋃ k, U k) = A := by ext ω; simp [U]
  have heq (u : ℝ≥0) (k : ℕ) :
      (∫⁻ ω in U k, ENNReal.ofReal (actMoment E (BrownianFiltration.upperTime m (τ ω) + u) ω)
        ∂μ) = ∫⁻ ω in U k, ENNReal.ofReal (actMoment E (t k + u) ω) ∂μ := by
    apply setLIntegral_congr_fun (hm' k)
    intro ω hw
    change ENNReal.ofReal (actMoment E
      (((BrownianFiltration.upperIndex m (τ ω) : ℝ≥0) / (m + 1)) + u) ω) = _
    rw [show BrownianFiltration.upperIndex m (τ ω) = k from hw.2]
  rw [← hU, lintegral_iUnion hm' hd, lintegral_iUnion hm' hd, measure_iUnion hd hm']
  have heq0 (k : ℕ) := heq 0 k
  simp only [add_zero] at heq0
  simp_rw [heq r, heq0]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun k ↦ sum_moment C floor (t k) r (hm k))

/-- The same conditional estimate holds on the full original history at a
finite stopping time. Bounded times and bounded time-zero activity give an integrable
bound for the rounded starts. -/
theorem sum_moment_at (C : ActivityNoise E G) (floor : A674GeneralNoise.FloorOnly E) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (r : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω + r) ω) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(member E).drift.activity.ν * r)) *
        ∫⁻ ω in A, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ +
      ENNReal.ofReal ((1 - Real.exp (-(member E).drift.activity.ν * r)) * momentStar E G) * μ A := by
  let D (K : ℕ) := A ∩ {ω | τ ω ≤ (K : ℝ≥0)} ∩ {ω | ∀ i, act E i 0 ω ≤ (K : ℝ)}
  have hτm : Measurable[hτ.measurableSpace] τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable.untopD 0
  have hD K : MeasurableSet[hτ.measurableSpace] (D K) := by
    refine (hA.inter (measurableSet_le hτm measurable_const)).inter ?_
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le
      (((act_adapted E i 0).measurable).mono
        (hτ.le_measurableSpace_of_const_le (fun _ ↦ bot_le)) le_rfl) measurable_const
  have hsub K : D K ⊆ A := fun _ hw ↦ hw.1.1
  have hmono : Monotone D := by
    intro k l hkl ω hw
    have ht : τ ω ≤ (k : ℝ≥0) := hw.1.2
    refine ⟨⟨hw.1.1, ht.trans (by exact_mod_cast hkl)⟩, fun i ↦ ?_⟩
    have hi : act E i 0 ω ≤ (k : ℝ) := hw.2 i
    exact hi.trans (by exact_mod_cast hkl)
  have hcover : (⋃ K, D K) = A := by
    refine subset_antisymm (iUnion_subset hsub) ?_
    intro ω hw
    obtain ⟨K, hK⟩ := exists_nat_ge ((τ ω : ℝ) + ∑ i, |act E i 0 ω|)
    refine mem_iUnion.mpr ⟨K, ⟨hw, ?_⟩, fun i ↦ ?_⟩
    · exact_mod_cast (le_trans (le_add_of_nonneg_right
        (Finset.sum_nonneg (fun i _ ↦ abs_nonneg (act E i 0 ω)))) hK : (τ ω : ℝ) ≤ K)
    · exact ((le_abs_self (act E i 0 ω)).trans
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (act E k 0 ω)) (Finset.mem_univ i))).trans
        ((le_add_of_nonneg_left (τ ω).coe_nonneg).trans hK)
  have hjoint : Measurable (Function.uncurry (actMoment E)) :=
    measurable_uncurry_of_continuous_of_measurable (actMoment_continuous E)
      (fun t ↦ (actMoment_adapted E t).mono (ℱ.le t) le_rfl)
  have hlocal K :
      ∫⁻ ω in D K, ENNReal.ofReal (actMoment E (τ ω + r) ω) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(member E).drift.activity.ν * r)) *
          ∫⁻ ω in D K, ENNReal.ofReal (actMoment E (τ ω) ω) ∂μ +
        ENNReal.ofReal ((1 - Real.exp (-(member E).drift.activity.ν * r)) * momentStar E G) * μ (D K) := by
    obtain ⟨B, hB, hdom⟩ := bounded_moment C floor K ((K : ℝ≥0) + 1 + r)
    let P (m : ℕ) (u : ℝ≥0) (ω : Ω) := ENNReal.ofReal
      (actMoment E (BrownianFiltration.upperTime m (τ ω) + u) ω)
    let Q (u : ℝ≥0) (ω : Ω) := ENNReal.ofReal (actMoment E (τ ω + u) ω)
    have hPm m u : Measurable (P m u) := by
      have ht : Measurable (fun ω ↦ BrownianFiltration.upperTime m (τ ω) + u) :=
        (((measurable_of_countable (fun k : ℕ ↦ (k : ℝ≥0))).comp
          (BrownianFiltration.measurable_upperIndex m hτ)).div_const ((m : ℝ≥0) + 1)).add_const u
      exact (hjoint.comp (ht.prodMk measurable_id)).ennreal_ofReal
    have hconv u (hu : u ≤ r) :
        Tendsto (fun m ↦ ∫⁻ ω in D K, P m u ω ∂μ) atTop (𝓝 (∫⁻ ω in D K, Q u ω ∂μ)) := by
      apply tendsto_lintegral_of_dominated_convergence B (fun m ↦ hPm m u)
      · intro m
        filter_upwards [ae_restrict_of_ae hdom,
          ae_restrict_mem (hτ.measurableSpace_le _ (hD K))] with ω hb hw
        have ht : BrownianFiltration.upperTime m (τ ω) ≤ (K : ℝ≥0) + 1 := by
          have h₁ := BrownianFiltration.upperTime_le m (τ ω)
          have h₂ : (τ ω : ℝ) ≤ (K : ℝ) := by exact_mod_cast hw.1.2
          have h₃ : (1 : ℝ) / (m + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by
            have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            linarith)
          exact_mod_cast (show (BrownianFiltration.upperTime m (τ ω) : ℝ) ≤ (K : ℝ) + 1 by
            linarith)
        exact hb _ (add_le_add ht hu) hw.2
      · have hfin : (∫⁻ ω in D K, B ω ∂μ) ≤ ∫⁻ ω, B ω ∂μ := by
          simpa only [Measure.restrict_univ] using
            lintegral_mono_set (μ := μ) (f := B) (subset_univ (D K))
        exact (hfin.trans_lt hB).ne
      · exact Eventually.of_forall fun ω ↦ ENNReal.tendsto_ofReal
          (((actMoment_continuous E ω).tendsto _).comp
            ((BrownianFiltration.tendsto_upperTime (τ ω)).add_const u))
    have hR := ENNReal.Tendsto.const_mul (hconv 0 bot_le)
      (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (-(member E).drift.activity.ν * r))))
    have hstep m := moment_upper C floor hτ r m (hD K)
    have hlim := le_of_tendsto_of_tendsto (hconv r le_rfl)
      (hR.add_const (ENNReal.ofReal ((1 - Real.exp (-(member E).drift.activity.ν * r)) *
        momentStar E G) * μ (D K))) (Eventually.of_forall fun m ↦ by
          simpa only [P, add_zero] using hstep m)
    simpa only [Q, add_zero] using hlim
  rw [← hcover, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  apply iSup_le
  intro K
  have hbound := hlocal K
  rw [hcover]
  exact hbound.trans (by gcongr <;> exact hsub K)

end
end MindFormal.A1648OwnNoiseOmission
