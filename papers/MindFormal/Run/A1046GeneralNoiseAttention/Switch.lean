/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1046GeneralNoiseAttention.WindowNoise
import MindFormal.Run.RestartedActivity
import MindFormal.Tools.A695LearningValue.OUZeroDynamics
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (11): from any release `s` with `x_i(s) ≤ R_i`, the incumbent's
window noise stays within `h_i = G_i√(2ρ log 4)` with probability at least `1/2`, which keeps
`x_i(s + ρ) < U_i`; the rival's activity is at least the zero-target reflected OU of its own
window, whose tail at `U_i` is `2Φ̄(U_i/√V_j)`. Both windows are independent of everything known
at `s`, and of each other when the two drivers are independent. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MindFormal.A1029AttentionTiming
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld A699Shared A695LearningValue
  CompanionBounds DeterministicBrownianShift.Joint
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- The activity rate as a nonnegative real. -/
def actRate (E : NoiseExperiment Ω N n T Λ J 𝒩) : ℝ≥0 :=
  ⟨E.mind.drift.activity.ν, E.mind.drift.activity.ν_pos.le⟩

/-- **The rival's floor.** The zero-target reflected OU from the actual entering activity,
driven by the content's own original window, lies below the actual activity. -/
theorem act_cut_order (E : NoiseExperiment Ω N n T Λ J 𝒩) (j : Fin N) [ActivityRow E j] (H : ℝ≥0)
    (c : HorizonTime (H : ℝ)) :
    let d : ℝ≥0 := ⟨(H : ℝ) - c, sub_nonneg.mpr c.property.2⟩
    let s : ℝ≥0 := ⟨c, c.property.1⟩
    ∀ᵐ ω ∂E.ground.μ, compactOUEndpoint (actRate E) (actRow E j) d (act E j s ω)
      (sourceWindow (groundBasis E) s d ω) ≤ act E j H ω := by
  intro d s
  filter_upwards [sourceWindow_original (groundBasis E) s d,
    physicalBrownian_good_ae E.data.toPhysicalNoiseData,
    ActivityRow.original (E := E) (i := j)] with ω hs hg ho
  set G := E.data.toPhysicalNoiseData.globalData ω
  set ν := actRate E
  have hc : 0 ≤ (H : ℝ) - c := sub_nonneg.mpr c.property.2
  set x := pathCoordinate ((G.toFinite H).response (G.toFinite H).coupledHistory)
    (.inr (.inl j))
  set w := pathCoordinate (G.toFinite H).driver (.inr (.inl j))
  have hdyn := G.activity_window_dynamics H c j
  set v := compactOUDriver (actRow E j) d (sourceWindow (groundBasis E) s d ω)
  have hv (t : HorizonTime (d : ℝ)) :
      v t = ∑ k, actRow E j k * (E.ground.brownian k (s + ⟨t, t.property.1⟩) ω -
        E.ground.brownian k s ω) := by
    simp only [v, compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply,
      smul_eq_mul, hs, realTime, ContinuousMap.coe_mk]
    simp only [add_zero, sub_self, sub_zero]
  have hwv (t : HorizonTime ((H : ℝ) - c)) :
      shiftPath c w t - shiftPath c w ⟨0, le_rfl, hc⟩ = v t - v ⟨0, le_rfl, hc⟩ := by
    have hv0 : v ⟨0, le_rfl, hc⟩ = 0 := by
      rw [hv]
      simp only
      apply Finset.sum_eq_zero
      intro k _
      have : s + ⟨(0 : ℝ), le_rfl⟩ = s := by
        rw [show (⟨(0 : ℝ), le_rfl⟩ : ℝ≥0) = 0 from rfl, add_zero]
      rw [this, sub_self, mul_zero]
    have hwt (u : HorizonTime ((H : ℝ) - c)) : shiftPath c w u =
        ∑ k, actRow E j k * E.ground.brownian k (s + ⟨u, u.property.1⟩) ω := by
      change w (shiftTime c u) = _
      rw [G.window_driver H j, primitive_driver E hg, ho _]
      unfold loadedSum
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      apply NNReal.eq
      simp [shiftTime, s, Real.coe_toNNReal _ (add_nonneg c.property.1 u.property.1)]
      rfl
    rw [hwt, hwt, hv t, hv0, sub_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : s + ⟨(0 : ℝ), le_rfl⟩ = s := by
      rw [show (⟨(0 : ℝ), le_rfl⟩ : ℝ≥0) = 0 from rfl, add_zero]
    rw [this]
    ring
  have hd' := scalarDynamics_change_driver hc (shiftPath c x) (shiftPath c w) v _ hdyn hwv
  have h0 := hd'.nonnegative ⟨0, le_rfl, hc⟩
  set z := scalarOU hc ν 0 (shiftPath c x ⟨0, le_rfl, hc⟩) v
  have hz := scalarOU_dynamics hc ν 0 h0 v
  have hh := scalar_same_innovation_order hc z (shiftPath c x) v _ _ hz hd'
    ⟨d, d.coe_nonneg, le_rfl⟩ (scalarOU_initial hc ν 0 h0 v).le (by
      intro t _ ht
      change (ν : ℝ) * (0 - z.IccExtend hc t) ≤
        E.mind.drift.activity.ν * (G.target j (c + t) - (shiftPath c x).IccExtend hc t)
      rw [show z.IccExtend hc t = z t from Set.IccExtend_val _ z t,
        show (shiftPath c x).IccExtend hc t = shiftPath c x t from
          Set.IccExtend_val _ (shiftPath c x) t]
      have hT := (G.target_bounds j (c + t)).1
      change E.mind.drift.activity.ν * (0 - z t) ≤ _
      have hν := E.mind.drift.activity.ν_pos
      nlinarith)
  have he0 : shiftPath c x ⟨0, le_rfl, hc⟩ = act E j s ω := by
    change x (shiftTime c ⟨0, le_rfl, hc⟩) = _
    rw [G.window_activity H j]
    unfold act
    congr 2
    simp [shiftTime, s]
    rfl
  have heH : shiftPath c x ⟨d, d.coe_nonneg, le_rfl⟩ = act E j H ω := by
    change x (shiftTime c ⟨d, d.coe_nonneg, le_rfl⟩) = _
    rw [G.window_activity H j]
    unfold act
    congr 2
    change (c : ℝ) + ((H : ℝ) - c) = H
    ring
  rw [← he0, ← heH]
  exact hh

theorem act_cut_order' (E : NoiseExperiment Ω N n T Λ J 𝒩) (j : Fin N)
    [ActivityRow E j] (s d : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, compactOUEndpoint (actRate E) (actRow E j) d (act E j s ω)
      (sourceWindow (groundBasis E) s d ω) ≤ act E j (s + d) ω := by
  have h := act_cut_order E j (s + d) ⟨s, s.coe_nonneg, by simp⟩
  have hd : (⟨((s + d : ℝ≥0) : ℝ) - s, by simp⟩ : ℝ≥0) = d := by
    apply NNReal.eq
    change ((s + d : ℝ≥0) : ℝ) - s = d
    simp
  dsimp only at h
  rw [hd] at h
  exact h

/-- Over a window the activity is at most its held-target reference at `1 − g` plus twice the
window's sup norm. -/
theorem act_window_upper (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N)
    [ActivityRow E i] (s r : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, act E i (s + r) ω ≤
      referenceActivity E.mind.drift.activity.ν (1 - E.mind.drift.activity.g) (act E i s ω) r +
        2 * ‖winNoise E i s r ω‖ := by
  filter_upwards [winNoise_eq E i s r] with ω hw
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hg : 0 < 1 - G.data.activity.g := (G.target_bounds i 0).1.trans_lt (G.target_bounds i 0).2
  have hsu : (s : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) := by simp
  have hb := G.activity_from_bounds i (a := s) (t := ((s + r : ℝ≥0) : ℝ)) (lo := 0)
    (hi := 1 - G.data.activity.g) (b := ‖winNoise E i s r ω‖) s.coe_nonneg hsu le_rfl hg.le
    hg.le (norm_nonneg _)
    (fun t _ ↦ ⟨(G.target_bounds i t).1, (G.target_bounds i t).2.le⟩) (by
      intro t ht
      have h0 : 0 ≤ t - s := sub_nonneg.mpr ht.1
      have h1 : t - s ≤ r := by
        have := ht.2
        simp only [NNReal.coe_add] at this
        linarith
      have he := hw ⟨t - s, h0, h1⟩
      have hi : innov G i s (t - s) = G.driver t.toNNReal (.inr (.inl i)) -
          G.driver (s : ℝ).toNNReal (.inr (.inl i)) := by
        unfold innov; rw [add_sub_cancel]
      rw [← hi, ← he]
      exact (winNoise E i s r ω).norm_coe_le_norm _)
  have ht : ((s + r : ℝ≥0) : ℝ) - s = r := by simp
  rw [ht] at hb
  exact hb.2

/-- (11)'s `ϑ = e^{−νρ}`. -/
def theta (E : NoiseExperiment Ω N n T Λ J 𝒩) (ρ : ℝ≥0) : ℝ :=
  Real.exp (-E.mind.drift.activity.ν * ρ)

/-- (11)'s `K_i = T_max² + G_i²/ν`, with `T_max = 1 − g`. -/
def capK (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] : ℝ :=
  (1 - E.mind.drift.activity.g) ^ 2 + loadNormSq (actRow E i) / E.mind.drift.activity.ν

/-- (11)'s `h_i = G_i √(2ρ log 4)`. -/
def band (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (ρ : ℝ≥0) : ℝ :=
  Real.sqrt (loadNormSq (actRow E i)) * Real.sqrt (2 * ρ * Real.log 4)

/-- (11)'s `U_i = ϑR_i + T_max(1 − ϑ) + 4h_i`, with `R_i = √(2K_i)`. -/
def level (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (ρ : ℝ≥0) : ℝ :=
  theta E ρ * Real.sqrt (2 * capK E i) + (1 - E.mind.drift.activity.g) * (1 - theta E ρ) +
    4 * band E i ρ

/-- (11)'s `V_j = G_j²(1 − e^{−2νρ})/(2ν)`. -/
def rivalVar (E : NoiseExperiment Ω N n T Λ J 𝒩) (j : Fin N) [ActivityRow E j] (ρ : ℝ≥0) : ℝ :=
  loadNormSq (actRow E j) * (1 - Real.exp (-2 * E.mind.drift.activity.ν * ρ)) /
    (2 * E.mind.drift.activity.ν)

/-- (11)'s `π_i^switch = ½ Φ̄(U_i/√V_j)`, `Φ̄` the standard normal upper tail. -/
def switchProb (E : NoiseExperiment Ω N n T Λ J 𝒩) (i j : Fin N)
    [ActivityRow E i] [ActivityRow E j] (ρ : ℝ≥0) : ℝ :=
  1 / 2 * upperNormal (level E i ρ / Real.sqrt (rivalVar E j ρ))

theorem horizon_comap (ρ : ℝ) :
    (inferInstance : MeasurableSpace C(HorizonTime ρ, ℝ)) =
      MeasurableSpace.comap (fun f : C(HorizonTime ρ, ℝ) ↦ (f : HorizonTime ρ → ℝ))
        inferInstance := by
  change borel C(HorizonTime ρ, ℝ) = MeasurableSpace.comap _
    (⨆ t : HorizonTime ρ, (borel ℝ).comap (fun f : HorizonTime ρ → ℝ ↦ f t))
  simp_rw [ContinuousMap.borel_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

/-- Independent drivers have independent loaded windows from time zero. -/
theorem window_pair_indep (E : NoiseExperiment Ω N n T Λ J 𝒩) {i j : Fin N}
    [ActivityRow E i] [ActivityRow E j]
    (hind : IndepFun (fun ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω)
      (fun ω t ↦ loadedSum (actRow E j) E.ground.brownian t ω) E.ground.μ) (ρ : ℝ≥0) :
    IndepFun (fun ω ↦ compactOUDriver (actRow E i) ρ (sourcePaths (groundBasis E) ρ ω))
      (fun ω ↦ compactOUDriver (actRow E j) ρ (sourcePaths (groundBasis E) ρ ω))
      E.ground.μ := by
  set hB := groundBasis E
  set Φ : (ℝ≥0 → ℝ) → (HorizonTime (ρ : ℝ) → ℝ) := fun w t ↦ w ⟨t, t.2.1⟩ - w 0
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h1 := hind.comp hΦ hΦ
  have hv (k : Fin N)
    [ActivityRow E k] : (Φ ∘ fun ω t ↦ loadedSum (actRow E k) E.ground.brownian t ω)
      =ᵐ[E.ground.μ] fun ω ↦ ⇑(compactOUDriver (actRow E k) ρ (sourcePaths hB ρ ω)) := by
    filter_upwards [common_source_version hB] with ω hs
    funext t
    simp only [Φ, Function.comp_apply, loadedSum, compactOUDriver, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.const_apply, smul_eq_mul, sourcePaths, BrownianTube.horizonPath,
      ContinuousMap.coe_mk]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hs l _, hs l 0]
    rw [mul_sub]
    rfl
  have hh := h1.congr (hv i) (hv j)
  rw [IndepFun_iff_Indep] at hh ⊢
  change Indep ((inferInstance : MeasurableSpace C(HorizonTime (ρ : ℝ), ℝ)).comap _)
    ((inferInstance : MeasurableSpace C(HorizonTime (ρ : ℝ), ℝ)).comap _) E.ground.μ
  rw [horizon_comap, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  exact hh

theorem level_nonneg (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (ρ : ℝ≥0)
    (hc : 0 ≤ 1 - E.mind.drift.activity.g) : 0 ≤ level E i ρ := by
  have h1 : theta E ρ ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := E.mind.drift.activity.ν_pos; nlinarith [ρ.coe_nonneg])
  have h0 : 0 < theta E ρ := Real.exp_pos _
  unfold level band
  have := mul_nonneg h0.le (Real.sqrt_nonneg (2 * capK E i))
  have := mul_nonneg hc (sub_nonneg.mpr h1)
  have := mul_nonneg (Real.sqrt_nonneg (loadNormSq (actRow E i)))
    (Real.sqrt_nonneg (2 * ρ * Real.log 4))
  linarith

/-- The incumbent's window stays within `h_i` with probability at least `1/2`. -/
theorem incumbent_window (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i]
    (hGi : 0 < loadNormSq (actRow E i)) (ρ : ℝ≥0) (hρ : 0 < ρ) :
    1 / 2 ≤ E.ground.μ.real {ω | ‖compactOUDriver (actRow E i) ρ
      (sourcePaths (groundBasis E) ρ ω)‖ < band E i ρ} := by
  set hB := groundBasis E
  set G := Real.sqrt (loadNormSq (actRow E i))
  set h := band E i ρ
  have hG : 0 < G := Real.sqrt_pos.mpr hGi
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hh : 0 < h := mul_pos hG (Real.sqrt_pos.mpr (by positivity))
  have hbad := loaded_excursion_union E.ground.isBrownian E.ground.joint_independent
    (fun _ : Unit ↦ actRow E i) ρ hρ (fun _ ↦ h) (fun _ ↦ G) (fun _ ↦ hh) (fun _ ↦ le_rfl)
  have hval : 2 * Real.exp (-(h ^ 2 / (2 * G ^ 2 * ρ))) = 1 / 2 := by
    have hh2 : h ^ 2 = G ^ 2 * (2 * ρ * Real.log 4) := by
      simp only [h, band, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ρ * Real.log 4)]
      rfl
    have hρ' : (0 : ℝ) < ρ := hρ
    rw [hh2, show G ^ 2 * (2 * ρ * Real.log 4) / (2 * G ^ 2 * ρ) = Real.log 4 by
      field_simp, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hsum : ∑ d ∈ Finset.univ.filter (fun _ : Unit ↦ actRow E i ≠ 0),
      2 * Real.exp (-(h ^ 2 / (2 * G ^ 2 * ρ))) ≤ 1 / 2 := by
    rw [← hval]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ by positivity)).trans (le_of_eq ?_)
    simp
  set bad := {z | ∃ _d : Unit, ∃ t ≤ ρ, h ≤ |loadedSum (actRow E i) E.ground.brownian t z|}
  set good := {ω | ‖compactOUDriver (actRow E i) ρ (sourcePaths hB ρ ω)‖ < h}
  have hcov : goodᶜ ≤ᵐ[E.ground.μ] bad := by
    filter_upwards [common_source_version hB,
      ae_all_iff.mpr fun k ↦ (E.ground.isBrownian k).eval_zero_ae_eq_zero] with ω hs hz hω
    simp only [good, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
    have hω' : ¬ ∀ t, ‖compactOUDriver (actRow E i) ρ (sourcePaths hB ρ ω) t‖ < h := by
      rw [← ContinuousMap.norm_lt_iff _ hh]; exact not_lt.mpr hω
    push Not at hω'
    obtain ⟨t, ht⟩ := hω'
    refine ⟨(), ⟨t, t.2.1⟩, t.2.2, ?_⟩
    rw [Real.norm_eq_abs] at ht
    convert ht using 2
    simp only [compactOUDriver, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.const_apply, smul_eq_mul,
      sourcePaths, BrownianTube.horizonPath, ContinuousMap.coe_mk, loadedSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hs k _, hs k 0]
    change _ = actRow E i k * (E.ground.brownian k ⟨t, t.2.1⟩ ω - E.ground.brownian k 0 ω)
    rw [hz k, sub_zero]
  have hle : E.ground.μ.real goodᶜ ≤ 1 / 2 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcov)).trans (hbad.trans hsum)
  have hsplit : 1 ≤ E.ground.μ.real good + E.ground.μ.real goodᶜ := by
    rw [← probReal_univ (μ := E.ground.μ), ← union_compl_self good]
    exact measureReal_union_le _ _
  linarith

theorem chi_eq (E : NoiseExperiment Ω N n T Λ J 𝒩) (j : Fin N) [ActivityRow E j] (ρ : ℝ≥0) :
    ReflectedOU.chi (actRate E : ℝ) (Real.sqrt (loadNormSq (actRow E j))) ρ =
      Real.sqrt (rivalVar E j ρ) := by
  unfold ReflectedOU.chi rivalVar
  rw [← Real.sqrt_mul (loadNormSq_nonneg _)]
  congr 1
  change _ * ((1 - Real.exp (-2 * E.mind.drift.activity.ν * ρ)) /
    (2 * E.mind.drift.activity.ν)) = _
  ring

/-- **The one-release switch bound.** From any time `s`, on any event `S` known at `s`, the
incumbent `i`, with `x_i(s) ≤ R_i`, is strictly overtaken by the rival `j` at `s + ρ` with
probability at least `π_i^switch` times that of `S ∩ {x_i(s) ≤ R_i}`. -/
theorem switch_step (E : NoiseExperiment Ω N n T Λ J 𝒩) {i j : Fin N}
    [ActivityRow E i] [ActivityRow E j]
    (hGi : 0 < loadNormSq (actRow E i)) (hGj : 0 < loadNormSq (actRow E j))
    (hind : IndepFun (fun ω t ↦ loadedSum (actRow E i) E.ground.brownian t ω)
      (fun ω t ↦ loadedSum (actRow E j) E.ground.brownian t ω) E.ground.μ)
    (s ρ : ℝ≥0) (hρ : 0 < ρ) {S : Set Ω} (hS : MeasurableSet[E.ground.filtration s] S) :
    ENNReal.ofReal (switchProb E i j ρ) *
        E.ground.μ (S ∩ {ω | act E i s ω ≤ Real.sqrt (2 * capK E i)}) ≤
      E.ground.μ (S ∩ {ω | act E i s ω ≤ Real.sqrt (2 * capK E i)} ∩
        {ω | act E i (s + ρ) ω < act E j (s + ρ) ω}) := by
  set μ := E.ground.μ
  set hB := groundBasis E
  set R := Real.sqrt (2 * capK E i)
  set h := band E i ρ
  set U := level E i ρ
  set ν' := actRate E
  set S' := S ∩ {ω | act E i s ω ≤ R}
  have hc : 0 < 1 - E.mind.drift.activity.g := sub_pos.mpr E.mind.drift.activity.g_lt_one
  have hU : 0 ≤ U := level_nonneg E i ρ hc.le
  have hS' : MeasurableSet[E.ground.filtration s] S' :=
    hS.inter (measurableSet_le (act_adapted E i s).measurable measurable_const)
  set Fi : Set C(HorizonTime (ρ : ℝ), ℝ) := {y | ‖y‖ < h}
  have hFi : MeasurableSet Fi := measurableSet_lt continuous_norm.measurable measurable_const
  set Fj : Set C(HorizonTime (ρ : ℝ), ℝ) :=
    {y | U ≤ scalarOU ρ.coe_nonneg ν' 0 0 y ⟨ρ, ρ.coe_nonneg, le_rfl⟩}
  have hFj : MeasurableSet Fj := by
    have hm := ou_start_measurable ρ.coe_nonneg ν' (fun _ : C(HorizonTime (ρ : ℝ), ℝ) ↦ 0)
      id measurable_const measurable_id
    exact measurableSet_le measurable_const
      ((ContinuousMap.measurable_eval (⟨ρ, ρ.coe_nonneg, le_rfl⟩ : HorizonTime (ρ : ℝ))).comp hm)
  set Bset := compactOUDriver (actRow E i) ρ ⁻¹' Fi ∩ compactOUDriver (actRow E j) ρ ⁻¹' Fj
  have hBset : MeasurableSet Bset :=
    (compactOUDriver_measurable _ ρ hFi).inter (compactOUDriver_measurable _ ρ hFj)
  -- the window is independent of the past and has the time-zero law
  have hi := @sourceWindow_independent Ω J Ω _ (E.ground.filtration s) μ E.ground.filtration
    E.ground.brownian _ hB s ρ id measurable_id
  have h1 : μ (S' ∩ sourceWindow hB s ρ ⁻¹' Bset) = μ S' * μ (sourceWindow hB s ρ ⁻¹' Bset) :=
    hi.measure_inter_preimage_eq_mul S' Bset hS' hBset
  have h2 : μ (sourceWindow hB s ρ ⁻¹' Bset) = μ (sourcePaths hB ρ ⁻¹' Bset) :=
    (sourceWindow_identDistrib hB s ρ).measure_mem_eq hBset
  have h3 : μ (sourcePaths hB ρ ⁻¹' Bset) =
      μ ((fun ω ↦ compactOUDriver (actRow E i) ρ (sourcePaths hB ρ ω)) ⁻¹' Fi) *
        μ ((fun ω ↦ compactOUDriver (actRow E j) ρ (sourcePaths hB ρ ω)) ⁻¹' Fj) :=
    (window_pair_indep E hind ρ).measure_inter_preimage_eq_mul Fi Fj hFi hFj
  have h4 : ENNReal.ofReal (1 / 2) ≤
      μ ((fun ω ↦ compactOUDriver (actRow E i) ρ (sourcePaths hB ρ ω)) ⁻¹' Fi) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (incumbent_window E i hGi ρ hρ)
  have h5 : μ ((fun ω ↦ compactOUDriver (actRow E j) ρ (sourcePaths hB ρ ω)) ⁻¹' Fj) =
      ENNReal.ofReal (2 * upperNormal (U / Real.sqrt (rivalVar E j ρ))) := by
    have ht := compactOU_tail hB (show 0 < ν' from E.mind.drift.activity.ν_pos) (actRow E j) hGj
      hρ (x := 0) le_rfl hU
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    congr 1
    change μ.real {ω | U ≤ compactOUEndpoint ν' (actRow E j) ρ 0 (sourcePaths hB ρ ω)} = _
    rw [ht]
    unfold sw12Floor
    rw [chi_eq]
    simp only [zero_mul, sub_zero, add_zero]
    ring
  have hπ : ENNReal.ofReal (switchProb E i j ρ) ≤ μ (sourceWindow hB s ρ ⁻¹' Bset) := by
    rw [h2, h3, h5]
    have hu : 0 ≤ upperNormal (U / Real.sqrt (rivalVar E j ρ)) := measureReal_nonneg
    calc ENNReal.ofReal (switchProb E i j ρ)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * upperNormal (U /
            Real.sqrt (rivalVar E j ρ))) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          unfold switchProb
          nlinarith [hu]
      _ ≤ _ := by gcongr
  -- pathwise: on the two window events, `j` overtakes `i`
  have hsub : S' ∩ sourceWindow hB s ρ ⁻¹' Bset ≤ᵐ[μ]
      S' ∩ {ω | act E i (s + ρ) ω < act E j (s + ρ) ω} := by
    filter_upwards [act_window_upper E i s ρ, act_cut_order' E j s ρ] with ω hup hcut hω
    obtain ⟨⟨hSω, hxR⟩, hFiω, hFjω⟩ := hω
    refine ⟨⟨hSω, hxR⟩, ?_⟩
    have hY : ‖winNoise E i s ρ ω‖ < h := hFiω
    have hθ : theta E ρ ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := E.mind.drift.activity.ν_pos; nlinarith [ρ.coe_nonneg])
    have hθ0 : 0 < theta E ρ := Real.exp_pos _
    have hxi : act E i (s + ρ) ω < U := by
      unfold referenceActivity at hup
      change act E i s ω ≤ R at hxR
      have hm := mul_le_mul_of_nonneg_right hxR hθ0.le
      have hh : 0 ≤ h := (norm_nonneg _).trans hY.le
      simp only [U, level, R] at hm ⊢
      change act E i (s + ρ) ω ≤ 1 - E.mind.drift.activity.g +
        (act E i s ω - (1 - E.mind.drift.activity.g)) * theta E ρ +
          2 * ‖winNoise E i s ρ ω‖ at hup
      nlinarith
    have hxj : U ≤ act E j (s + ρ) ω := by
      have hFjω' : U ≤ compactOUEndpoint ν' (actRow E j) ρ 0 (sourceWindow hB s ρ ω) := hFjω
      refine hFjω'.trans (le_trans ?_ hcut)
      exact A641Awareness.scalarOU_start_mono ρ.coe_nonneg ν' le_rfl (act_nonneg E j s ω) _ _
    exact hxi.trans_le hxj
  calc ENNReal.ofReal (switchProb E i j ρ) * μ S'
      ≤ μ (sourceWindow hB s ρ ⁻¹' Bset) * μ S' := by gcongr
    _ = μ (S' ∩ sourceWindow hB s ρ ⁻¹' Bset) := by rw [h1, mul_comm]
    _ ≤ _ := measure_mono_ae hsub

end
end MindFormal.A1046GeneralNoiseAttention
