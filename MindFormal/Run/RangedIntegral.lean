import MindFormal.Run.OwnRun
import MindFormal.Tools.StateNoiseParts
import MindFormal.Tools.BoundedL2Limit
set_option linter.style.header false

/-! The merged global state at arbitrary declared floors and caps has a native joint
innovation. Bounded rows converge in predictable L² from the actual truncation levels.
This construction uses no identification with the activity-floor physical run. -/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open ItoFiltration
namespace StateMindData
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- Drivers of the actual declared-range levels agree up to the smaller exit. The proof
uses joint integral locality, and does not require an activity-floor physical adapter. -/
theorem level_driver_agree {k k' : ℕ} (hkk : k ≤ k') :
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ((M.level k').noiseOf (M.level k').finalStage.coeff).driverPath t ω =
        ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω := by
  have : IsProbabilityMeasure M.μ := M.probability
  -- both drivers on the experiment's own integrand space
  have hB : BrownianFiltration M.μ M.filtration M.sources :=
    ((M.level k).noiseOf (M.level k).finalStage.coeff).brownian
  let c : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J :=
    ((M.level k).noiseOf (M.level k).finalStage.coeff).coeff
  let c' : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J :=
    ((M.level k').noiseOf (M.level k').finalStage.coeff).coeff
  let X : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2
      (ItoFiltration.predMeasure M.filtration M.μ M.horizon) :=
    ((M.level k).noiseOf (M.level k).finalStage.coeff).stateLp
  let X' : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2
      (ItoFiltration.predMeasure M.filtration M.μ M.horizon) :=
    ((M.level k').noiseOf (M.level k').finalStage.coeff).stateLp
  let Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ := (M.level k).finalStage.state
  let Z' : ℝ≥0 → Ω → MindState (Fin N) n T Λ := (M.level k').finalStage.state
  have hd : ∀ᵐ ω ∂M.μ, ∀ t i, ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω i =
      ItoFiltration.itoVecCont M.sources M.horizon (c.ampLp X i) t ω :=
    ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath_ae
  have hd' : ∀ᵐ ω ∂M.μ, ∀ t i,
      ((M.level k').noiseOf (M.level k').finalStage.coeff).driverPath t ω i =
      ItoFiltration.itoVecCont M.sources M.horizon (c'.ampLp X' i) t ω :=
    ((M.level k').noiseOf (M.level k').finalStage.coeff).driverPath_ae
  have hX : X =ᵐ[ItoFiltration.predMeasure M.filtration M.μ M.horizon]
      fun z ↦ Z z.1 z.2 := ((M.level k).noiseOf (M.level k).finalStage.coeff).memLp_state.coeFn_toLp
  have hX' : X' =ᵐ[ItoFiltration.predMeasure M.filtration M.μ M.horizon]
      fun z ↦ Z' z.1 z.2 :=
    ((M.level k').noiseOf (M.level k').finalStage.coeff).memLp_state.coeFn_toLp
  have hZp : StronglyMeasurable[M.filtration.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (M.level k).finalStage.adapted
      fun ω _ ↦ ((M.level k).finalStage.cont ω).continuousWithinAt
  have hZp' : StronglyMeasurable[M.filtration.predictable] fun z : ℝ≥0 × Ω ↦ Z' z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (M.level k').finalStage.adapted
      fun ω _ ↦ ((M.level k').finalStage.cont ω).continuousWithinAt
  -- the integrands' difference is the difference of the amplitudes along the two states
  have hdiff : ∀ i, ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 M.horizon)), ∀ j,
      (c'.ampLp X' i j - c.ampLp X i j) (s, ω) =
        c'.amp (s, ω) (Z' s ω) i j - c.amp (s, ω) (Z s ω) i j := by
    intro i
    refine ItoFiltration.ae_ae_of_ae_predMeasure (ℱ := M.filtration) (μ := M.μ)
      (P := fun z ↦ ∀ j, (c'.ampLp X' i j - c.ampLp X i j) z =
        c'.amp z (Z' z.1 z.2) i j - c.amp z (Z z.1 z.2) i j) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable _).measurableSet_eq_fun
        ((c'.stronglyMeasurable_amp hZp'.measurable i j).sub
          (c.stronglyMeasurable_amp hZp.measurable i j))
    · filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (c'.ampLp X' i j) (c.ampLp X i j),
        ae_all_iff.mpr fun j ↦ c'.coeFn_ampLp X' i j,
        ae_all_iff.mpr fun j ↦ c.coeFn_ampLp X i j, hX', hX] with z h0 h1 h2 h3 h4 j
      rw [h0 j, Pi.sub_apply, h1 j, h2 j, h3, h4]
  filter_upwards [hd, hd',
    ae_all_iff.mpr fun i ↦ ItoFiltration.itoVecCont_sub hB M.horizon (c'.ampLp X' i)
      (c.ampLp X i),
    ae_all_iff.mpr fun i ↦ ItoFiltration.itoVecCont_eq_zero_of_sqIntegral hB
      (c'.ampLp X' i - c.ampLp X i),
    ae_all_iff.mpr hdiff, M.level_agree hkk] with ω h1 h2 h3 h4 h5 h6 t ht
  funext i
  rw [h1 t i, h2 t i]
  have hsq : ItoFiltration.sqIntegral (min t M.horizon)
      (fun z j ↦ (c'.ampLp X' i - c.ampLp X i) j z) ω = 0 := by
    have hsub : Ioc 0 (min t M.horizon) ⊆ Ioc 0 M.horizon :=
      Ioc_subset_Ioc_right (min_le_right _ _)
    have hz : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 (min t M.horizon))),
        ∑ j, ‖(c'.ampLp X' i - c.ampLp X i) j (s, ω)‖ₑ ^ 2 = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (h5 i),
        ae_restrict_of_ae h6.2.2.2, ae_restrict_mem measurableSet_Ioc] with s hs ha hsI
      have hsς : (s : WithTop ℝ≥0) ≤ (M.level k).ownExit ω :=
        (WithTop.coe_le_coe.mpr (hsI.2.trans (min_le_left _ _))).trans ht
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : (c'.ampLp X' i - c.ampLp X i) j (s, ω) = 0 := by
        change (c'.ampLp X' i j - c.ampLp X i j) (s, ω) = 0
        rw [hs j]
        change (M.level k').finalStage.coeff.amp (s, ω)
            ((M.level k').finalStage.state s ω) i j -
          (M.level k).finalStage.coeff.amp (s, ω)
            ((M.level k).finalStage.state s ω) i j = 0
        rw [h6.1 s hsς, ha hsI.1 hsς, sub_self]
      rw [hj]
      simp
    unfold ItoFiltration.sqIntegral
    rw [lintegral_congr_ae hz]
    simp
  have hzero := h4 i (min t M.horizon) (min_le_right _ _) hsq (min t M.horizon) le_rfl
  rw [ItoFiltration.itoVecCont_min] at hzero
  have e := h3 i t
  rw [hzero] at e
  linarith


/-- The actual innovation of the declared-range global state, obtained from its levels. -/
def globalInnovation (t : ℝ≥0) (ω : Ω) (c : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  limUnder atTop fun k : ℕ ↦
    ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω c

/-- On a surviving level, the global innovation agrees with that level at every time. -/
theorem globalInnovation_eq : ∀ᵐ ω ∂M.μ, ∀ k : ℕ,
    (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω → ∀ t c,
      M.globalInnovation t ω c =
        ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω c := by
  have ha : ∀ᵐ ω ∂M.μ, ∀ k m : ℕ, k ≤ m → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ((M.level m).noiseOf (M.level m).finalStage.coeff).driverPath t ω =
        ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ?_
    by_cases hkm : k ≤ m
    · exact (M.level_driver_agree hkm).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hkm h).elim
  filter_upwards [ha] with ω h k hk t c
  apply limUnder_eq_of_eventually_eq
  refine eventually_atTop.2 ⟨k, fun m hm ↦ ?_⟩
  rw [← ((M.level m).noiseOf _).driverPath_min t ω,
    ← ((M.level k).noiseOf _).driverPath_min t ω]
  exact congrFun (h k m hm _
    ((WithTop.coe_le_coe.mpr (min_le_right t M.horizon)).trans hk)) c

/-- The actual scalar amplitude class at a declared-range truncation level. -/
def globalLevelRow (k : ℕ) (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    Lp ℝ 2 (predMeasure M.filtration M.μ M.horizon) :=
  ((M.level k).noiseOf (M.level k).finalStage.coeff).coeff.ampLp
    ((M.level k).noiseOf (M.level k).finalStage.coeff).stateLp c j

/-- Nonexplosion makes the declared-range levels survive the horizon eventually. -/
theorem eventually_globalLevel_survives {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) :
    ∀ᵐ ω ∂M.μ, ∀ᶠ k in atTop,
      (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω := by
  have hm : ∀ᵐ ω ∂M.μ, ∀ k m : ℕ, k ≤ m →
      (M.level k).ownExit ω ≤ (M.level m).ownExit ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ?_
    by_cases hkm : k ≤ m
    · exact (M.level_agree hkm).mono fun _ h _ ↦ h.2.2.1
    · exact Eventually.of_forall fun _ h ↦ (hkm h).elim
  filter_upwards [M.level_exit_eventually hG hKa, hm] with ω ⟨k, hk⟩ h
  exact eventually_atTop.2 ⟨k, fun m hkm ↦ hk.trans (h k m hkm)⟩

/-- The level amplitudes stabilize, at almost every horizon time, on any surviving level. -/
theorem globalLevelRow_agree (c : CoordinateIndex (Fin N) n T Λ) (j : J) :
    ∀ᵐ ω ∂M.μ, ∀ k m : ℕ, k ≤ m →
      (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon,
        M.globalLevelRow m c j (s, ω) = M.globalLevelRow k c j (s, ω) := by
  refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ?_
  by_cases hkm : k ≤ m
  · filter_upwards [M.level_agree hkm,
      ((M.level k).noiseOf (M.level k).finalStage.coeff).native_amp_ae_time c j,
      ((M.level m).noiseOf (M.level m).finalStage.coeff).native_amp_ae_time c j]
      with ω h h1 h2 _ hk
    filter_upwards [h1, h2, ae_restrict_of_ae h.2.2.2,
      ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 ha hs
    have hsk := (WithTop.coe_le_coe.mpr hs.2).trans hk
    apply hs2.trans
    apply Eq.trans _ hs1.symm
    change (M.level m).finalStage.coeff.amp (s, ω) ((M.level m).finalStage.state s ω) c j =
      (M.level k).finalStage.coeff.amp (s, ω) ((M.level k).finalStage.state s ω) c j
    rw [h.1 s hsk, ha hs.1 hsk]
  · exact Eventually.of_forall fun _ h ↦ (hkm h).elim

/-- A bounded row on the mind's complete argument space bounds every declared-range level. -/
theorem globalLevelRow_bound (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (k : ℕ) (j : J) :
    ∀ᵐ z ∂predMeasure M.filtration M.μ M.horizon, ‖M.globalLevelRow k c j z‖ ≤ |C| := by
  have hb := (M.level k).stage_amp_row_le (c := c) (G := C)
    (fun a _ _ ↦ hC a) (M.level k).stages
  filter_upwards [((M.level k).noiseOf (M.level k).finalStage.coeff).coeFn_native_amp c j]
    with z hz
  apply (congrArg norm hz).trans_le
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg C)).mp
  rw [sq_abs, sq_abs]
  exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg
    ((M.level k).finalStage.coeff.amp z ((M.level k).finalStage.state z.1 z.2) c l))
    (Finset.mem_univ j)).trans (hb z _)

/-- Bounded native rows at declared ranges have a predictable L² limit. -/
theorem exists_globalRow {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (j : J) :
    ∃ f : Lp ℝ 2 (predMeasure M.filtration M.μ M.horizon),
      (f =ᵐ[predMeasure M.filtration M.μ M.horizon]
        fun z ↦ limUnder atTop (fun k ↦ M.globalLevelRow k c j z)) ∧
      Tendsto (fun k ↦ M.globalLevelRow k c j) atTop (𝓝 f) ∧
      ∀ᵐ z ∂predMeasure M.filtration M.μ M.horizon, ‖f z‖ ≤ |C| := by
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  apply bounded_stabilizing_L2_limit _ (fun k ↦ M.globalLevelRow_bound c hC k j)
  apply ae_predMeasure_of_ae_horizon M.horizon
  · convert MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun m ↦
      MeasurableSet.iInter fun _ : k ≤ m ↦
        (Lp.stronglyMeasurable (M.globalLevelRow m c j)).measurableSet_eq_fun
          (Lp.stronglyMeasurable (M.globalLevelRow k c j)) using 1
    ext z
    simp
  · filter_upwards [M.globalLevelRow_agree c j, M.eventually_globalLevel_survives hG hKa]
      with ω ha hs
    obtain ⟨k, hk'⟩ := eventually_atTop.mp hs
    have he : ∀ m, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon,
        k ≤ m → M.globalLevelRow m c j (s, ω) = M.globalLevelRow k c j (s, ω) := by
      intro m
      by_cases hm : k ≤ m
      · exact (ha k m hm (hk' k le_rfl)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    filter_upwards [ae_all_iff.mpr he] with s hs
    exact ⟨k, hs⟩

/-- The limiting native row of the merged global state, with declared ranges retained. -/
def globalRow {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (j : J) :
    Lp ℝ 2 (predMeasure M.filtration M.μ M.horizon) :=
  (M.exists_globalRow hG hKa c hC j).choose

/-- The limiting row equals every surviving level's amplitude at almost every horizon time. -/
theorem globalRow_eq_level {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (j : J) :
    ∀ᵐ ω ∂M.μ, ∀ k, (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon,
        M.globalRow hG hKa c hC j (s, ω) = M.globalLevelRow k c j (s, ω) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  have he := ae_ae_of_ae_predMeasure (ℱ := M.filtration)
    ((Lp.stronglyMeasurable (M.globalRow hG hKa c hC j)).measurableSet_eq_fun
      (StronglyMeasurable.limUnder (fun k ↦ Lp.stronglyMeasurable (M.globalLevelRow k c j))))
    (M.exists_globalRow hG hKa c hC j).choose_spec.1
  filter_upwards [he, M.globalLevelRow_agree c j] with ω h ha k hk
  have he' : ∀ m, ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon,
      k ≤ m → M.globalLevelRow m c j (s, ω) = M.globalLevelRow k c j (s, ω) := by
    intro m
    by_cases hm : k ≤ m
    · exact (ha k m hm hk).mono fun _ hh _ ↦ hh
    · exact Eventually.of_forall fun _ hh ↦ (hm hh).elim
  filter_upwards [h, ae_all_iff.mpr he'] with s hs ha'
  exact hs.trans (limUnder_eq_of_eventually_eq (eventually_atTop.2 ⟨k, ha'⟩))

/-- **02.20.6–8: the global declared-range innovation is a true joint stochastic integral.**
Nonexplosion and the bounded native row derive the integrand from the constructed levels.
The identity holds at every time on one event of probability one. -/
theorem globalInnovation_eq_integral {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) :
    ∀ᵐ ω ∂M.μ, ∀ t, M.globalInnovation t ω c =
      itoVecCont M.sources M.horizon (M.globalRow hG hKa c hC) t ω := by
  have hcont : ∀ᵐ ω ∂M.μ, Continuous (fun t ↦ M.globalInnovation t ω c) := by
    filter_upwards [M.globalInnovation_eq, M.level_exit_eventually hG hKa,
      ae_all_iff.mpr fun k ↦ ((M.level k).noiseOf (M.level k).finalStage.coeff).driver.continuous]
      with ω he ⟨k, hk⟩ hc
    exact ((continuous_apply c).comp (hc k)).congr (fun t ↦ (he k hk t c).symm)
  apply ae_forall_eq_of_continuous hcont (itoVecCont_spec M.brownian M.horizon _).1
  intro t
  have hlim := itoVecCont_tendstoInMeasure M.brownian M.horizon
    (fun k j ↦ M.globalLevelRow k c j) (M.globalRow hG hKa c hC)
    (fun j ↦ (M.exists_globalRow hG hKa c hC j).choose_spec.2.1) t
  have hlev : ∀ k, ∀ᵐ ω ∂M.μ,
      itoVecCont M.sources M.horizon (M.globalLevelRow k c) t ω =
        ((M.level k).noiseOf (M.level k).finalStage.coeff).driverPath t ω c :=
    fun k ↦ (((M.level k).noiseOf _).driverPath_ae).mono fun _ h ↦ (h t c).symm
  have hown : TendstoInMeasure M.μ
      (fun k ↦ itoVecCont M.sources M.horizon (M.globalLevelRow k c) t) atTop
      (fun ω ↦ M.globalInnovation t ω c) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun k ↦ ((itoVecCont_spec M.brownian M.horizon (M.globalLevelRow k c)).2.2.1 t).mono
        (M.filtration.le t) |>.aestronglyMeasurable)
    filter_upwards [M.globalInnovation_eq, M.eventually_globalLevel_survives hG hKa,
      ae_all_iff.mpr hlev] with ω he hs hl
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with k hk
    exact (hl k).trans (he k hk t c).symm |>.symm
  exact tendstoInMeasure_ae_unique hown hlim

/-- **Native coefficient identification at declared ranges.** For every surviving level,
the limiting row is the mind's actual amplitude at the global state, the world's input
from that level's own action record, and its own focus pulse. The records are generated by
the same state path as `globalState`; no external solution or loading is assumed. -/
theorem globalRow_native {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) (j : J) :
    ∀ᵐ ω ∂M.μ, ∀ k, (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ∀ᵐ s ∂MathFin.ItoIntegralCLM.timeMeasure_T M.horizon,
        M.globalRow hG hKa c hC j (s, ω) =
          M.amp (strictPastInput M.world s ((M.level k).finalStage.records ω false) ω,
            historyPulse (M.pause true) ((M.level k).finalStage.records ω true) s,
            M.globalState s ω) c j := by
  filter_upwards [M.globalRow_eq_level hG hKa c hC j, M.globalState_eq,
    ae_all_iff.mpr fun k ↦ (M.level k).amp_own_at,
    ae_all_iff.mpr fun k ↦
      ((M.level k).noiseOf (M.level k).finalStage.coeff).native_amp_ae_time c j]
    with ω hr hx ha hn k hk
  filter_upwards [hr k hk, hn k, ae_restrict_of_ae (ha k),
    ae_restrict_of_ae ((M.level k).ae_input_le_of_le_clampExit ω),
    ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hs3 hs4 hs
  have hsk := (WithTop.coe_le_coe.mpr hs.2).trans hk
  have hb := norm_le_of_le_exitTime ((M.level k).finalStage.cont ω) hs.1
    (hsk.trans (min_le_left _ _))
  have hu := hs4 (hsk.trans (min_le_right _ _))
  apply hs1.trans (hs2.trans ?_)
  change (M.level k).finalStage.coeff.amp (s, ω) ((M.level k).finalStage.state s ω) c j = _
  rw [hs3 hs.1 hb hu, hx k hk s]
  rfl

/-- The native limiting row retains the full sum-of-squares bound, without a factor
equal to the number of Brownian sources. -/
theorem globalRow_sq_sum_le {G Ka : ℝ≥0}
    (hG : ∀ a i j, |M.amp a (.inr (.inl i)) j| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖))
    (c : CoordinateIndex (Fin N) n T Λ) {C : ℝ}
    (hC : ∀ a, ∑ j, (M.amp a c j) ^ 2 ≤ C ^ 2) :
    ∀ᵐ z ∂predMeasure M.filtration M.μ M.horizon,
      ∑ j, (M.globalRow hG hKa c hC j z) ^ 2 ≤ C ^ 2 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := M.filtration.predictable
  apply ae_predMeasure_of_ae_horizon M.horizon
  · exact measurableSet_le (Finset.measurable_sum _ fun j _ ↦
      (Lp.stronglyMeasurable (M.globalRow hG hKa c hC j)).measurable.pow_const 2)
      measurable_const
  · filter_upwards [ae_all_iff.mpr fun j ↦ M.globalRow_native hG hKa c hC j,
      M.level_exit_eventually hG hKa] with ω hn ⟨k, hk⟩
    filter_upwards [ae_all_iff.mpr fun j ↦ hn j k hk] with s hs
    simp_rw [hs]
    exact hC _

end StateMindData
end
end MindFormal
