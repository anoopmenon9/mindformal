import MindFormal.Run.OwnLoading
import MindFormal.Tools.StateNoiseParts
import MindFormal.Tools.BoundedL2Limit
set_option linter.style.header false

/-!
The untruncated own driver as one common-filtration integral, for a bounded row. The bound
is on the instance's actual amplitude throughout its argument domain; the row may depend
on every source, the live state, its world and its native focus. This includes all admitted
activity rows. No continuity in time of the causal world is assumed.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open ItoFiltration

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The actual amplitude class at truncation level `k`. -/
def levelRow (k : ℕ) (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  haveI := E.ground.probability
  (E.level k).toNoise.noise.coeff.ampLp (E.level k).toNoise.noise.stateLp c j

/-- On a path whose exit is beyond the horizon, a level's integrand is the mind's own
loading at almost every horizon time. This keeps the actual state, input and focus. -/
theorem levelRow_own_ae (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ k, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.levelRow k c j (s, ω) = E.ownLoading ω s c j := by
  have := E.ground.probability
  filter_upwards [E.own_ident, ae_all_iff.mpr fun k ↦
    (E.level k).toNoise.noise.toStateNoise.native_amp_ae_time c j]
    with ω hown hnative k hk
  have hload := (hown.2 k).2
  filter_upwards [hnative k, ae_restrict_of_ae hload,
    ae_restrict_mem measurableSet_Ioc] with s hs hl hsH
  exact hs.trans (congrFun (congrFun
    (hl hsH.1 hsH.2 ((WithTop.coe_le_coe.mpr hsH.2).trans hk)) c) j)

/-- Almost surely the truncation exits eventually lie beyond the whole horizon. -/
theorem eventually_level_survives :
    ∀ᵐ ω ∂E.ground.μ, ∀ᶠ k in atTop,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω := by
  have hmono : ∀ᵐ ω ∂E.ground.μ, ∀ k m : ℕ, k ≤ m →
      (E.bridge.level k).ownExit ω ≤ (E.bridge.level m).ownExit ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ?_
    by_cases hkm : k ≤ m
    · exact (E.bridge.level_agree hkm).mono fun _ h _ ↦ h.2.2.1
    · exact Eventually.of_forall fun _ h ↦ (hkm h).elim
  filter_upwards [E.ownPath_ae_level, hmono] with ω ⟨k, hk⟩ hm
  exact eventually_atTop.2 ⟨k, fun m hkm ↦ hk.trans (hm k m hkm)⟩

/-- Each scalar native integrand stabilizes almost everywhere in the common predictable
space. Stabilization follows from nonexplosion and native coefficient identification. -/
theorem levelRow_stabilizes (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ E.horizon,
      ∃ k, ∀ m, k ≤ m → E.levelRow m c j z = E.levelRow k c j z := by
  have := E.ground.probability
  apply ae_predMeasure_of_ae_horizon E.horizon
  · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
    convert MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun _ : k ≤ m ↦
        (Lp.stronglyMeasurable (E.levelRow m c j)).measurableSet_eq_fun
          (Lp.stronglyMeasurable (E.levelRow k c j)) using 1
    ext z
    simp
  · filter_upwards [E.levelRow_own_ae c j, E.eventually_level_survives] with ω hrow hsurv
    obtain ⟨k, hk⟩ := eventually_atTop.mp hsurv
    have ha : ∀ m, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        k ≤ m → E.levelRow m c j (s, ω) = E.ownLoading ω s c j := by
      intro m
      by_cases hm : k ≤ m
      · exact (hrow m (hk m hm)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    filter_upwards [ae_all_iff.mpr ha] with s hs
    exact ⟨k, fun m hm ↦ (hs m hm).trans (hs k le_rfl).symm⟩

/-- A global bound on a native row bounds each scalar entry at every truncation level. -/
theorem levelRow_bound (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (k : ℕ) (j : J) :
    ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ E.horizon,
      ‖E.levelRow k c j z‖ ≤ |G| := by
  have := E.ground.probability
  have := (E.level k).toNoise.ground.probability
  have hb := (E.bridge.level k).stage_amp_row_le
    (c := c) (G := G) (fun z hx hu ↦
      extendedAmplitude_row_le E.mind (fun z hz _ _ ↦ hrow z hz) hx hu)
    (E.bridge.level k).stages
  filter_upwards [(E.level k).toNoise.noise.toStateNoise.coeFn_native_amp c j] with z hz
  change ‖(E.level k).toNoise.noise.coeff.ampLp
    (E.level k).toNoise.noise.stateLp c j z‖ ≤ |G|
  rw [hz, Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg G)).mp
  rw [sq_abs, sq_abs]
  exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg
    ((E.bridge.level k).finalStage.coeff.amp z
      ((E.level k).toNoise.noise.state z.1 z.2) c l)) (Finset.mem_univ j)).trans (hb z _)

/-- A bounded native row has one limiting predictable L² integrand. This derives the
integrand from the constructed levels; it is not supplied as a solution hypothesis. -/
theorem exists_ownRow (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (j : J) :
    ∃ f : Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon),
      (f =ᵐ[predMeasure E.ground.filtration E.ground.μ E.horizon]
        fun z ↦ limUnder atTop (fun k ↦ E.levelRow k c j z)) ∧
      Tendsto (fun k ↦ E.levelRow k c j) atTop (𝓝 f) ∧
      ∀ᵐ z ∂predMeasure E.ground.filtration E.ground.μ E.horizon, ‖f z‖ ≤ |G| := by
  have := E.ground.probability
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  exact bounded_stabilizing_L2_limit (fun k ↦ E.levelRow k c j)
    (fun k ↦ E.levelRow_bound c hrow k j) (E.levelRow_stabilizes c j)

/-- The predictable L² class of a bounded own loading row, constructed by the levels. -/
def ownRow (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (j : J) : Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon) :=
  (E.exists_ownRow c hrow j).choose

/-- The levels converge to the actual native loading in predictable L². -/
theorem tendsto_levelRow (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (j : J) : Tendsto (fun k ↦ E.levelRow k c j) atTop (𝓝 (E.ownRow c hrow j)) :=
  (E.exists_ownRow c hrow j).choose_spec.2.1

/-- The limiting integrand is the amplitude at the mind's own state, input and pulse,
on almost every path at almost every time in the horizon. -/
theorem ownRow_native (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2)
    (j : J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      E.ownRow c hrow j (s, ω) = E.ownLoading ω s c j := by
  have := E.ground.probability
  let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
  have he := (E.exists_ownRow c hrow j).choose_spec.1
  have he' := ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
    ((Lp.stronglyMeasurable (E.ownRow c hrow j)).measurableSet_eq_fun
      (StronglyMeasurable.limUnder (fun k ↦ Lp.stronglyMeasurable (E.levelRow k c j)))) he
  filter_upwards [he', E.levelRow_own_ae c j, E.eventually_level_survives] with ω hω hr hsurv
  obtain ⟨k, hk⟩ := eventually_atTop.mp hsurv
  have ha : ∀ m, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
      k ≤ m → E.levelRow m c j (s, ω) = E.ownLoading ω s c j := by
    intro m
    by_cases hm : k ≤ m
    · exact (hr m (hk m hm)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  filter_upwards [hω, ae_all_iff.mpr ha] with s hs hs'
  exact hs.trans (limUnder_eq_of_eventually_eq (eventually_atTop.2 ⟨k, hs'⟩))

/-- **02.20.6–8: the bounded native row is one true stochastic integral.** On one event
of probability one, at all times, the untruncated own driver is the integral of `ownRow`,
whose native coefficient identification is `ownRow_native`. The ground's several sources
and original filtration are retained. -/
theorem ownPath_eq_integral (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ G ^ 2) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t, E.ownPath t ω c =
      itoVecCont E.ground.brownian E.horizon (E.ownRow c hrow) t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hcont : ∀ᵐ ω ∂E.ground.μ, Continuous (fun t ↦ E.ownPath t ω c) :=
    E.ownDriver.continuous.mono fun _ h ↦ (continuous_apply c).comp h
  apply ae_forall_eq_of_continuous hcont (itoVecCont_spec hB E.horizon _).1
  intro t
  have hlim := itoVecCont_tendstoInMeasure hB E.horizon
    (fun k j ↦ E.levelRow k c j) (E.ownRow c hrow) (E.tendsto_levelRow c hrow) t
  have hlev : ∀ k, ∀ᵐ ω ∂E.ground.μ,
      itoVecCont E.ground.brownian E.horizon (E.levelRow k c) t ω =
        (E.level k).toNoise.noise.driverPath t ω c := fun k ↦ by
    have := (E.level k).toNoise.ground.probability
    exact ((E.level k).toNoise.noise.toStateNoise.driverPath_ae).mono fun _ h ↦ (h t c).symm
  have hown : TendstoInMeasure E.ground.μ
      (fun k ↦ itoVecCont E.ground.brownian E.horizon (E.levelRow k c) t) atTop
      (fun ω ↦ E.ownPath t ω c) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun k ↦ ((itoVecCont_spec hB E.horizon (E.levelRow k c)).2.2.1 t).mono
        (E.ground.filtration.le t) |>.aestronglyMeasurable)
    filter_upwards [E.ownPath_eq, E.eventually_level_survives, ae_all_iff.mpr hlev]
      with ω he hs hl
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with k hk
    exact (hl k).trans (he k hk t c).symm |>.symm
  exact tendstoInMeasure_ae_unique hown hlim

/-- 23.10, PV20.1.7: a predictable L² loading equal to the actual own loading
identifies the whole own driver. The hypothesis is only along the constructed
run; no bound on the amplitude away from that run is needed. Surviving levels
and the zero-bracket locality theorem discharge the identification. -/
theorem ownPath_eq_integral_of_loading (c : CoordinateIndex (Fin N) n T Λ)
    (f : J → Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (hf : ∀ j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f j (s, ω)) :
    haveI := E.ground.probability
    ∀ᵐ ω ∂E.ground.μ, ∀ t, E.ownPath t ω c =
      itoVecCont E.ground.brownian E.horizon f t ω := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let diff (k : ℕ) (j : J) := E.levelRow k c j - f j
  have hdiff (k : ℕ) (j : J) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        diff k j (s, ω) = E.levelRow k c j (s, ω) - f j (s, ω) := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration)
      (T := E.horizon) (P := fun z ↦ diff k j z = E.levelRow k c j z - f j z)
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      exact (Lp.stronglyMeasurable (diff k j)).measurableSet_eq_fun
        ((Lp.stronglyMeasurable (E.levelRow k c j)).sub (Lp.stronglyMeasurable (f j)))
    · exact Lp.coeFn_sub _ _
  have hsplit (k : ℕ) : (fun j ↦ f j + diff k j) = E.levelRow k c := by
    funext j
    dsimp [diff]
    abel
  have hlev (k : ℕ) : ∀ᵐ ω ∂E.ground.μ, ∀ t,
      (E.level k).toNoise.noise.driverPath t ω c =
        itoVecCont E.ground.brownian E.horizon (E.levelRow k c) t ω := by
    have := (E.level k).toNoise.ground.probability
    exact ((E.level k).toNoise.noise.toStateNoise.driverPath_ae).mono fun _ h t ↦ h t c
  filter_upwards [E.ownPath_eq, E.ownPath_ae_level,
    ae_all_iff.mpr fun j ↦ E.levelRow_own_ae c j,
    ae_all_iff.mpr hf,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hdiff k),
    ae_all_iff.mpr hlev,
    ae_all_iff.mpr fun k ↦ itoVecCont_add hB E.horizon f (diff k),
    ae_all_iff.mpr fun k ↦ itoVecCont_eq_zero_of_sqIntegral hB (diff k)]
    with ω hown ⟨k, hk⟩ hnative hload hd hl hadd hzero t
  have hz : sqIntegral E.horizon (fun z j ↦ diff k j z) ω = 0 := by
    have he : ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        ∑ j, ‖diff k j (s, ω)‖ₑ ^ 2 = 0 := by
      filter_upwards [ae_all_iff.mpr fun j ↦ hnative j k hk,
        ae_all_iff.mpr hload, ae_all_iff.mpr (hd k)] with s hs1 hs2 hs3
      apply Finset.sum_eq_zero
      intro j _
      rw [hs3 j, hs1 j, hs2 j, sub_self]
      simp
    change (∫⁻ s, ∑ j, ‖diff k j (s, ω)‖ₑ ^ 2
      ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon) = 0
    rw [lintegral_congr_ae he]
    simp
  have hzt := hzero k E.horizon le_rfl hz (min t E.horizon) (min_le_right _ _)
  rw [itoVecCont_min] at hzt
  rw [hown k hk t c, hl k t, ← hsplit k, hadd k t, hzt, add_zero]

end StateExperiment
end
end MindFormal
