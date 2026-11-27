import MindFormal.Run.OwnRun
set_option linter.style.header false

/-!
02.12, C3: **the run on the mind's own noise, its loading and its paths.** On almost every draw the
run on the mind's own driver (`StateExperiment.own`) is, up to the exit of any truncation level and
within the horizon, that level's state, with the world input and focus pulse of that state's own
records; its driver is the level's driver, and the level's loading along its state is the instance's
amplitude at the run's own state, input and focus (`own_ident`). The run's focus pulse is the
state's a little beyond a time up to which they agree, as its input is (`pulse_eq_of_agree`). Up to
the experiment's own truncation exit the run on the mind's own driver is the experiment's run
(`own_eq_toNoise`), and on a learning corridor's event, with the truncation containing the corridor
and no input exit, through the corridor's horizon (`StateLearning.own_eq_run`). The innovation
allowances of `local_allowance_event` hold for the mind's own driver with its own loading bounded
only where the state goes (`own_allowance_event`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-- **A pulse reads only records up to its time**: before `r`, the pulse of a history is that of its
strict past at `r`. -/
theorem historyPulse_actionPast {C : Type*} (ρ : ℝ) (h : FiniteActionHistory C) {s r : ℝ}
    (hsr : s < r) : historyPulse ρ (actionPast r h) s = historyPulse ρ h s := by
  funext i
  have hiff : (∃ k, ((actionPast r h).val k).2 = Sum.inl i ∧ ((actionPast r h).val k).1 ≤ s ∧
      s < ((actionPast r h).val k).1 + ρ) ↔
      (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ s ∧ s < (h.val k).1 + ρ) := by
    refine exists_congr fun k ↦ ?_
    change (if (h.val k).1 < r then h.val k else emptyActionSlot C).2 = Sum.inl i ∧
      (if (h.val k).1 < r then h.val k else emptyActionSlot C).1 ≤ s ∧
        s < (if (h.val k).1 < r then h.val k else emptyActionSlot C).1 + ρ ↔ _
    by_cases hk : (h.val k).1 < r
    · simp only [hk, ite_true]
    · simp only [hk, ite_false, emptyActionSlot]
      constructor
      · rintro ⟨h1, -⟩; exact absurd h1 (by simp)
      · rintro ⟨-, h2, -⟩; exact absurd (lt_of_le_of_lt h2 hsr) hk
  unfold historyPulse
  split_ifs with H1 H2 H2
  · rfl
  · exact absurd (hiff.mp H1) H2
  · exact absurd (hiff.mpr H2) H1
  · rfl

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- **The run's focus pulse is the state's own, up to a time to which they agree.** Almost surely,
whenever the run and the state agree up to a time `a` within the horizon, the state physical, the
run's focus pulse is the pulse of the state's own focus record at every time up to `a`. -/
theorem pulse_eq_of_agree : ∀ᵐ ω ∂M.μ, ∀ a ≤ M.horizon,
    (∀ s ≤ a, PhysicalMindState (M.finalStage.state s ω) ∧
      ((M.toNoiseData.globalData ω).path s).val = M.finalStage.state s ω) →
    ∀ r : ℝ≥0, r ≤ a →
      (M.toNoiseData.globalData ω).pulse r =
        historyPulse (M.pause true) (M.finalStage.records ω true) r := by
  filter_upwards [physicalBrownian_global_identification M.toNoiseData] with ω hG a haH hag
  obtain ⟨-, -, hpath, -⟩ := hG
  set S := M.toNoiseData
  set D := (S.globalData ω).toFinite M.horizon
  have hxy : ∀ u : HorizonTime (M.horizon : ℝ), (u : ℝ) ≤ a →
      D.coupledPath u = retractPath (statePath S ω) u := by
    intro u hu
    have hu' : (u : ℝ).toNNReal ≤ a := Real.toNNReal_le_iff_le_coe.mpr hu
    obtain ⟨hph, heq⟩ := hag _ hu'
    have h1 := hpath M.horizon (u : ℝ).toNNReal (Real.toNNReal_le_iff_le_coe.mpr u.2.2)
    have hu2 : (⟨((u : ℝ).toNNReal : ℝ), ((u : ℝ).toNNReal).property,
        Real.toNNReal_le_iff_le_coe.mpr u.2.2⟩ : HorizonTime (M.horizon : ℝ)) = u :=
      Subtype.ext (Real.coe_toNNReal _ u.2.1)
    rw [hu2] at h1
    refine Subtype.ext ?_
    rw [← h1, heq]
    exact (physicalRetract_of_physical hph).symm
  obtain ⟨δ, hδ, hpast⟩ := observe_past_eq D D.coupledPath (retractPath (statePath S ω))
    (by exact_mod_cast haH) hxy
  intro r hr
  funext i
  rw [physicalGlobal_pulse_eq (S.globalData ω) M.horizon r
    ⟨r.coe_nonneg, by exact_mod_cast hr.trans haH⟩ i, (physical_coupled_solution D).2 true]
  have hra : (r : ℝ) < a + δ := by
    have : (r : ℝ) ≤ a := by exact_mod_cast hr
    linarith
  rw [← historyPulse_actionPast _ _ hra, hpast true (a + δ) le_rfl, historyPulse_actionPast _ _ hra]
  rfl

end StateMindData

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- 02.12, C3: **the mind's own loading**: the instance's amplitude at the state of the run on the
mind's own driver, at its world input and at its focus pulse. -/
def ownLoading (ω : Ω) (s : ℝ) : CoordinateIndex (Fin N) n T Λ → J → ℝ :=
  E.mind.amplitude ((E.own.data.toPhysicalNoiseData.globalData ω).state s,
    (E.own.data.toPhysicalNoiseData.globalData ω).input s,
    (E.own.data.toPhysicalNoiseData.globalData ω).pulse s)

/-- **02.12: the run on the mind's own driver, read through every truncation level.** Almost surely
the draw is well constructed for the mind's own driver, and for every level `k`, at every time
within the horizon and the level's exit, the level's state is physical, the run is that state, its
world input is the state's own and its driver is the level's driver; and at almost every positive
such time the level's loading along its state is the mind's own loading. The run is a level's run
whose exit is beyond the horizon (`own_run`); the levels agree two by two up to the lower exit
(`level_agree`, `level_driver_agree`). -/
theorem own_ident : ∀ᵐ ω ∂E.ground.μ, E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ k : ℕ,
    (∀ s : ℝ≥0, s ≤ E.horizon → (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      PhysicalMindState ((E.bridge.level k).finalStage.state s ω) ∧
      ((E.own.data.toPhysicalNoiseData.globalData ω).path s).val =
        (E.bridge.level k).finalStage.state s ω ∧
      (E.own.data.toPhysicalNoiseData.globalData ω).input s =
        strictPastInput E.world.world s ((E.bridge.level k).finalStage.records ω false) ω ∧
      ∀ c, (E.own.data.toPhysicalNoiseData.globalData ω).driver s c =
        (E.level k).toNoise.noise.driverPath s ω c) ∧
    ∀ᵐ s ∂timeMeasure, 0 < s → s ≤ E.horizon → (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (E.level k).toNoise.noise.coeff.amp (s, ω) ((E.bridge.level k).finalStage.state s ω) =
        E.ownLoading ω s := by
  have hagree : ∀ᵐ ω ∂E.ground.μ, ∀ k k' : ℕ, k ≤ k' →
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
        (E.bridge.level k').finalStage.state t ω = (E.bridge.level k).finalStage.state t ω) ∧
      (∀ v : ℝ≥0, (v : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
        strictPastInput E.bridge.world v ((E.bridge.level k').finalStage.records ω false) ω =
          strictPastInput E.bridge.world v ((E.bridge.level k).finalStage.records ω false) ω) ∧
      (E.bridge.level k).ownExit ω ≤ (E.bridge.level k').ownExit ω ∧
      ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s → (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
        (E.bridge.level k').finalStage.coeff.amp (s, ω) ((E.bridge.level k).finalStage.state s ω) =
          (E.bridge.level k).finalStage.coeff.amp (s, ω)
            ((E.bridge.level k).finalStage.state s ω) := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ ?_
    by_cases hkk : k ≤ k'
    · filter_upwards [E.bridge.level_agree hkk] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  have hdrv : ∀ᵐ ω ∂E.ground.μ, ∀ k k' : ℕ, k ≤ k' → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (E.level k').toNoise.noise.driverPath t ω = (E.level k).toNoise.noise.driverPath t ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ ?_
    by_cases hkk : k ≤ k'
    · filter_upwards [E.level_driver_agree hkk] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData, E.own_run, E.ownPath_eq,
    hagree, hdrv, ae_all_iff.mpr fun k ↦ (E.bridge.level k).input_eq_of_agree,
    ae_all_iff.mpr fun k ↦ (E.bridge.level k).pulse_eq_of_agree] with ω hgood hrun hown hag hdr
      hinp hpul
  obtain ⟨m, hm, hG, hon⟩ := hrun
  set G := E.own.data.toPhysicalNoiseData.globalData ω with hGdef
  obtain ⟨hpath, hamp⟩ := hon
  -- the run is level `m`'s state through the horizon, with its input and pulse
  have hpm : ∀ s ≤ E.horizon, PhysicalMindState ((E.bridge.level m).finalStage.state s ω) ∧
      (((E.bridge.level m).toNoiseData.globalData ω).path s).val =
        (E.bridge.level m).finalStage.state s ω := hpath
  obtain ⟨δ, hδ, hin⟩ := hinp m E.horizon le_rfl hpm
  have hGm : G = (E.bridge.level m).toNoiseData.globalData ω := hG
  have hst : ∀ s : ℝ≥0, s ≤ E.horizon → (G.path s).val = (E.bridge.level m).finalStage.state s ω :=
    fun s hs ↦ by rw [hGm]; exact (hpm s hs).2
  have hGin : ∀ s : ℝ≥0, s ≤ E.horizon →
      G.input s =
        strictPastInput E.world.world s ((E.bridge.level m).finalStage.records ω false) ω :=
    fun s hs ↦ by
      have hsH : (s : ℝ) ≤ E.horizon := by exact_mod_cast hs
      rw [hGm]
      exact hin s (by linarith) hs
  have hGpu : ∀ s : ℝ≥0, s ≤ E.horizon →
      G.pulse s =
        historyPulse (E.mind.pause true) ((E.bridge.level m).finalStage.records ω true) s :=
    fun s hs ↦ by rw [hGm]; exact hpul m E.horizon le_rfl hpm s hs
  have hGst : ∀ s : ℝ≥0, G.state s = (G.path s).val := fun s ↦ by
    simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
      Real.toNNReal_coe]
  -- the run's driver is level `m`'s
  have hGd : ∀ s c, G.driver s c = (E.level m).toNoise.noise.driverPath s ω c := fun s c ↦ by
    rw [E.own_driver_eq hgood s c]
    exact hown m hm s c
  -- level `m`'s loading along the run is the mind's own loading
  have hamp' : ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 E.horizon →
      (E.bridge.level m).finalStage.coeff.amp (s, ω) ((E.bridge.level m).finalStage.state s ω) =
        E.mind.amplitude ((E.bridge.level m).finalStage.state s ω,
          strictPastInput E.world.world s ((E.bridge.level m).finalStage.records ω false) ω,
          historyPulse (E.mind.pause true) ((E.bridge.level m).finalStage.records ω true) s) := hamp
  have hmload : ∀ᵐ s ∂timeMeasure, 0 < s → s ≤ E.horizon →
      (E.bridge.level m).finalStage.coeff.amp (s, ω) ((E.bridge.level m).finalStage.state s ω) =
        E.ownLoading ω s := by
    filter_upwards [hamp'] with s hs hs0 hsH
    rw [hs ⟨hs0, hsH⟩]
    unfold ownLoading
    rw [hGst s, hst s hsH, hGin s hsH, hGpu s hsH]
  have hcoeff : ∀ k, (E.level k).toNoise.noise.coeff = (E.bridge.level k).finalStage.coeff :=
    fun k ↦ rfl
  refine ⟨hgood, fun k ↦ ?_⟩
  rcases le_total k m with hkm | hmk
  · -- a lower level: level `m` is level `k` up to `k`'s exit
    obtain ⟨h1, h2, -, h4⟩ := hag k m hkm
    refine ⟨fun s hsH hsk ↦ ⟨?_, ?_, ?_, fun c ↦ ?_⟩, ?_⟩
    · rw [← h1 s hsk]; exact (hpm s hsH).1
    · rw [hst s hsH, h1 s hsk]
    · rw [hGin s hsH]; exact h2 s hsk
    · rw [hGd s c, hdr k m hkm s hsk]
    · filter_upwards [h4, hmload] with s hs4 hsm hs0 hsH hsk
      rw [hcoeff, ← hsm hs0 hsH, h1 s hsk]
      exact (hs4 hs0 hsk).symm
  · -- a higher level: level `k` is level `m` up to `m`'s exit, beyond the horizon
    obtain ⟨h1, h2, h3, h4⟩ := hag m k hmk
    have hsm : ∀ s : ℝ≥0, s ≤ E.horizon → (s : WithTop ℝ≥0) ≤ (E.bridge.level m).ownExit ω :=
      fun s hs ↦ (WithTop.coe_le_coe.mpr hs).trans hm
    refine ⟨fun s hsH _ ↦ ⟨?_, ?_, ?_, fun c ↦ ?_⟩, ?_⟩
    · rw [h1 s (hsm s hsH)]; exact (hpm s hsH).1
    · rw [hst s hsH, h1 s (hsm s hsH)]
    · rw [hGin s hsH]; exact (h2 s (hsm s hsH)).symm
    · rw [hGd s c, hdr m k hmk s (hsm s hsH)]
    · filter_upwards [h4, hmload] with s hs4 hsm' hs0 hsH _
      rw [hcoeff, h1 s (hsm s hsH), hs4 hs0 (hsm s hsH)]
      exact hsm' hs0 hsH

/-- **02.12: up to the experiment's truncation exit, the run on the mind's own driver is the
experiment's run.** Almost surely, at every time within the horizon and the truncation's exit, the
run on the mind's own driver is the run of the experiment: both are the bridge's state there (a
level whose exit is beyond the horizon agrees with the truncation up to the truncation's exit). -/
theorem own_eq_toNoise : ∀ᵐ ω ∂E.ground.μ, ∀ s : ℝ≥0, s ≤ E.horizon →
    (s : WithTop ℝ≥0) ≤ E.bridge.ownExit ω →
    ((E.own.data.toPhysicalNoiseData.globalData ω).path s).val =
      ((E.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val := by
  have hret : ∀ k : ℕ, ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ E.bridge.ownExit ω →
      (E.bridge.level k).finalStage.state t ω = E.bridge.finalStage.state t ω := fun k ↦ by
    have hr : 0 < E.bridge.radius + (k : ℝ≥0) :=
      add_pos_of_pos_of_nonneg E.bridge.radius_pos (Nat.cast_nonneg k)
    filter_upwards [E.bridge.state_retrunc_exit (hr := hr) (A := E.bridge.allow)
      (hA := E.bridge.allow_pos) (le_self_add) (le_self_add)] with ω hω
    exact hω.2
  filter_upwards [E.own_ident, E.ownPath_ae_level, ae_all_iff.mpr hret,
    E.bridge.run_is_state_exit rfl] with ω hid hlev hret' hrun s hsH hsς
  obtain ⟨k, hk⟩ := hlev
  have h1 := ((hid.2 k).1 s hsH ((WithTop.coe_le_coe.mpr hsH).trans hk)).2.1
  rw [h1, hret' k s hsς]
  exact ((hrun s hsH hsς) s le_rfl).2.symm

open Classical in
/-- **02.20 (RP6) on the mind's own driver, with its own loading bounded only where the state
goes.** Let every coordinate `c` have an allowance `ϖ_c > 0` and a number `G_c`, `E_u` be a
measurable event of mass at least `1 − ε_u`, and `H` within the horizon. Then on one measurable
event inside `E_u`, of mass at least `1 − min(1, ε_u + Σ_{G_c ≠ 0} 2 exp(−ϖ_c²/(2G_c²H)))`, every
draw is well constructed for the mind's own driver, and up to every time `t ≤ H` up to which every
row of the mind's own loading has squared size at most `G_c²` at almost every time, every coordinate
of the run's driver stays below its allowance. The event is the union over the truncation levels of
each level's event of `local_allowance_event` on the draws whose level exit is beyond the horizon:
there the run's driver is the level's and its own loading the level's (`own_ident`); the chance that
the exit falls before the horizon tends to zero (`level_exit_tendsto`). -/
theorem own_allowance_event {H : ℝ≥0} (hH : H ≤ E.horizon) {εu : ℝ}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c) (Eu : Set Ω)
    (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ E.ground.μ.real Eu) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
      (∀ z ∈ good, E.own.data.toPhysicalNoiseData.Good z) ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ t ≤ H, (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → ∀ c,
        ∑ k, (E.ownLoading z s c k) ^ 2 ≤ Gd c ^ 2) →
        ∀ s ≤ t, ∀ c, |(E.own.data.toPhysicalNoiseData.globalData z).driver s c| < ϖ c := by
  set μ := E.ground.μ with hμ
  have : IsProbabilityMeasure μ := E.ground.probability
  set m := min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
    2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) with hm
  set Q : Ω → Prop := fun ω ↦ E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ k : ℕ,
    (∀ s : ℝ≥0, s ≤ E.horizon → (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      PhysicalMindState ((E.bridge.level k).finalStage.state s ω) ∧
      ((E.own.data.toPhysicalNoiseData.globalData ω).path s).val =
        (E.bridge.level k).finalStage.state s ω ∧
      (E.own.data.toPhysicalNoiseData.globalData ω).input s =
        strictPastInput E.world.world s ((E.bridge.level k).finalStage.records ω false) ω ∧
      ∀ c, (E.own.data.toPhysicalNoiseData.globalData ω).driver s c =
        (E.level k).toNoise.noise.driverPath s ω c) ∧
    ∀ᵐ s ∂timeMeasure, 0 < s → s ≤ E.horizon → (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (E.level k).toNoise.noise.coeff.amp (s, ω) ((E.bridge.level k).finalStage.state s ω) =
        E.ownLoading ω s with hQ
  have hQae : ∀ᵐ ω ∂μ, Q ω := E.own_ident
  -- each level's event
  have hlev := fun k : ℕ ↦ (E.level k).local_allowance_event (H := H) hH ϖ Gd hϖ Eu hEu hEuμ hQae
  choose gd hgdm hgdE hgdQ hgdμ hgdtail using hlev
  -- the draws whose level exit is beyond the horizon, measurably
  set A : ℕ → Set Ω := fun k ↦ (toMeasurable μ {ω | (E.bridge.level k).ownExit ω < E.horizon})ᶜ
    with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦ (measurableSet_toMeasurable _ _).compl
  have hAsub : ∀ k, ∀ ω ∈ A k, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω := by
    intro k ω hω
    by_contra hlt
    exact hω (subset_toMeasurable μ _ (not_le.mp hlt))
  have hAc : ∀ k, μ.real (A k)ᶜ = μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon} := by
    intro k
    rw [hA, compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
  refine ⟨⋃ k, gd k ∩ A k, MeasurableSet.iUnion fun k ↦ (hgdm k).inter (hAm k),
    Set.iUnion_subset fun k ↦ inter_subset_left.trans (hgdE k), fun z hz ↦ ?_, ?_,
    fun z hz t ht hload s hs c ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact ((hgdQ k z hk.1).1).1
  · -- the mass: every level's part, less the chance of its exit before the horizon
    have hk : ∀ k, 1 - m - μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon} ≤
        μ.real (⋃ k, gd k ∩ A k) := by
      intro k
      have h1 : μ.real (gd k) ≤ μ.real (gd k ∩ A k) + μ.real (A k)ᶜ := by
        refine (measureReal_mono (fun ω hω ↦ ?_)).trans (measureReal_union_le _ _)
        by_cases hωA : ω ∈ A k
        · exact Or.inl ⟨hω, hωA⟩
        · exact Or.inr hωA
      have h2 : μ.real (gd k ∩ A k) ≤ μ.real (⋃ k, gd k ∩ A k) :=
        measureReal_mono (Set.subset_iUnion (fun k ↦ gd k ∩ A k) k)
      have h3 := hgdμ k
      rw [hAc k] at h1
      change 1 - m ≤ μ.real (gd k) at h3
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon})
        atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp E.level_exit_tendsto
      rw [ENNReal.toReal_zero] at h
      exact h
    have hl : Tendsto (fun k : ℕ ↦ 1 - m - μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon})
        atTop (𝓝 (1 - m)) := by
      simpa using (tendsto_const_nhds (x := 1 - m)).sub hlim
    exact le_of_tendsto' hl hk
  · -- on a level's part: the run's driver and own loading are the level's
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have hexit := hAsub k z hk.2
    obtain ⟨-, hid⟩ := (hgdQ k z hk.1).1
    have htH : t ≤ E.horizon := ht.trans hH
    have hsk : (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z :=
      (WithTop.coe_le_coe.mpr ((hs.trans ht).trans hH)).trans hexit
    rw [((hid k).1 s ((hs.trans ht).trans hH) hsk).2.2.2 c]
    refine hgdtail k z hk.1 t ht ?_ s hs c
    filter_upwards [hload, (hid k).2] with r hr hr2 hrI c'
    have hrk : (r : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit z :=
      (WithTop.coe_le_coe.mpr (hrI.2.trans htH)).trans hexit
    have he : (E.level k).toNoise.noise.coeff.amp (r, z) ((E.level k).bridge.finalStage.state r z) =
        E.ownLoading z r := hr2 hrI.1 (hrI.2.trans htH) hrk
    rw [he]
    exact hr hrI c'

end StateExperiment

namespace StateLearning

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (C : StateLearning Ω N n T Λ J)

/-- **On the learning corridor's event the truncation's exit is beyond the corridor's horizon.**
When the truncation contains the corridor and the input is known within its bound (ε_u=0), almost
surely on the corridor's event the state stays strictly inside the truncation's ball (within the
reference's bound and its clearance) and its world input within the clamp through the corridor's
horizon. -/
theorem ownExit_of_good (hC : C.Contained) (hεu : C.control.εu = 0) :
    ∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good →
      (C.horizon : WithTop ℝ≥0) ≤ C.experiment.bridge.ownExit z := by
  obtain ⟨hR, hU, hH⟩ := hC
  have : IsProbabilityMeasure C.experiment.data.toPhysicalNoiseData.μ :=
    C.experiment.ground.probability
  have hw : ∀ᵐ z ∂C.run.data.μ, z ∈ C.control.world := by
    have hc := probReal_add_probReal_compl (μ := C.run.data.μ) C.control.world_measurable
    have hm : 1 - C.control.εu ≤ C.run.data.μ.real C.control.world := C.control.world_mass
    have h0 : C.run.data.μ.real C.control.worldᶜ = 0 :=
      le_antisymm (by rw [hεu] at hm; linarith) measureReal_nonneg
    exact mem_ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)
  have hB : ∀ x ∈ {x : MindState (Fin N) n T Λ | ‖x‖ < C.control.B + C.control.C},
      ‖x‖ < C.experiment.radius := fun x hx ↦ lt_of_lt_of_le hx hR
  have hV : ∀ u ∈ Metric.closedBall (0 : Fin N → ℝ) C.control.U, ‖u‖ ≤ C.experiment.inputBound :=
    fun u hu ↦ (mem_closedBall_zero_iff.mp hu).trans hU
  filter_upwards [C.experiment.onOwnNoise_of_run hB hV, hw] with z hz hzw hzg
  set G := C.experiment.data.toPhysicalNoiseData.globalData z
  -- the run stays strictly inside `B + C`, its input within `U`
  have hinside : ∀ s ≤ C.horizon, ‖(G.path s).val‖ < C.control.B + C.control.C := by
    intro s hs
    have hsI : (s : ℝ) ∈ Icc 0 (C.horizon : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    obtain ⟨hd, -⟩ := (learning_good_spec C.control).2.2 z hzg s hsI
    have href : ‖(C.reference z).path.IccExtend C.horizon.coe_nonneg s‖ ≤ C.control.B := by
      rw [show (C.reference z).path.IccExtend C.horizon.coe_nonneg s = (C.reference z).path ⟨s, hsI⟩
        from Set.IccExtend_of_mem _ _ hsI]
      exact C.control.reference_bound z _
    have hstate : G.state s = (G.path s).val := by
      simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe]
    have h1 := norm_le_norm_sub_add (G.state s)
      ((C.reference z).path.IccExtend C.horizon.coe_nonneg s)
    have he : C.control.error < C.control.C := C.control.closure
    change _ ≤ C.control.error at hd
    rw [hstate] at h1 hd
    linarith
  obtain ⟨⟨hpath, -⟩, hbox⟩ := hz C.horizon hH fun s hs ↦ ⟨hinside s hs,
    mem_closedBall_zero_iff.mpr
      (C.control.input_bound z hzw s ⟨s.coe_nonneg, by exact_mod_cast hs⟩)⟩
  refine le_min ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    obtain ⟨u, hu, hRu⟩ := (exitTime_le_iff (C.experiment.bridge.finalStage.cont z) a).mp
      (le_of_eq ha.symm)
    have hau : u ≤ C.horizon := hu.trans (WithTop.coe_le_coe.mp (ha ▸ hlt.le))
    have h2 := hinside u hau
    have h3 : (G.path u).val = C.experiment.bridge.finalStage.state u z := (hpath u hau).2
    rw [h3] at h2
    have hRr : (C.experiment.radius : ℝ) ≤ ‖C.experiment.bridge.finalStage.state u z‖ := hRu
    have : C.control.B + C.control.C ≤ (C.experiment.radius : ℝ) := hR
    linarith
  · exact C.experiment.bridge.le_clampExit_iff_input.mpr
      (Eventually.of_forall fun v hv ↦ (hbox v hv.2).2)

/-- **04.20, 05.26: on the learning corridor's event, the run on the mind's own driver is the
learning run through the corridor's horizon.** When the truncation contains the corridor and the
input is known within its bound (ε_u=0), almost surely on the corridor's event, at every time of
`[0, H]` the run on the mind's own driver is the learning run. -/
theorem own_eq_run (hC : C.Contained) (hεu : C.control.εu = 0) :
    ∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → ∀ t ∈ Icc 0 (C.horizon : ℝ),
      (C.experiment.own.data.toPhysicalNoiseData.globalData z).state t =
        (C.run.data.toPhysicalNoiseData.globalData z).state t := by
  have hH : C.horizon ≤ C.experiment.horizon := hC.2.2
  filter_upwards [C.ownExit_of_good hC hεu, C.experiment.own_eq_toNoise] with z hz hown hzg t ht
  have hς := hz hzg
  have ht' : t.toNNReal ≤ C.horizon := Real.toNNReal_le_iff_le_coe.mpr ht.2
  simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk]
  exact hown t.toNNReal (ht'.trans hH) ((WithTop.coe_le_coe.mpr ht').trans hς)

end StateLearning

end
end MindFormal
