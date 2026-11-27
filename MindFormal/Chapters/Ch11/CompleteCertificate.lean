import MindFormal.Chapters.Ch11.CompleteReads
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The nonnegative supremum of the complete drift discrepancy. The existing
physical extension only makes the expression total outside the physical domain;
`completeMismatch_eq` proves its exact original-drift meaning on the envelope. -/
def completeMismatch (d : MindDriftData (Fin N) n T Λ)
    (B : Set (MindState (Fin N) n T Λ)) (u q u₀ q₀ : Fin N → ℝ) : ℝ≥0∞ :=
  ⨆ s : B, ENNReal.ofReal ‖assembledDrift (extendMindData d) u q s.val -
    assembledDrift (extendMindData d) u₀ q₀ s.val‖

theorem completeMismatch_eq (d : MindDriftData (Fin N) n T Λ)
    (B : Set (MindState (Fin N) n T Λ)) (hphys : ∀ s ∈ B, PhysicalMindState s)
    (u q u₀ q₀ : Fin N → ℝ) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (hq₀ : ∀ i, q₀ i ∈ ({0, 1} : Set ℝ)) :
    completeMismatch d B u q u₀ q₀ =
      ⨆ s : B, ENNReal.ofReal ‖assembledDrift d u q s.val - assembledDrift d u₀ q₀ s.val‖ := by
  apply iSup_congr
  intro s
  rw [extendMindData_drift_eq d u q s.val hu hq (hphys s.val s.property).2,
    extendMindData_drift_eq d u₀ q₀ s.val hu₀ hq₀ (hphys s.val s.property).2]

private theorem mismatch_finite (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (B : Set (MindState (Fin N) n T Λ))
    (hB : IsCompact B) (u q u₀ q₀ : Fin N → ℝ) :
    completeMismatch d B u q u₀ q₀ ≠ ∞ := by
  have he := (assembledDrift_localLipschitz (extendMindData d)
    (extendMindData_regular d hd)).continuous
  have hc : Continuous (fun s : MindState (Fin N) n T Λ ↦
      ‖assembledDrift (extendMindData d) u q s -
        assembledDrift (extendMindData d) u₀ q₀ s‖) :=
    ((he.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
      (he.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).norm
  obtain ⟨M, hM⟩ := (hB.image hc).bddAbove
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  exact iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (hM ⟨s.val, s.property, rfl⟩)

private theorem mismatch_measurable (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (B : Set (MindState (Fin N) n T Λ))
    (u q u₀ q₀ : ℝ → Fin N → ℝ) (hu : Measurable u) (hq : Measurable q)
    (hu₀ : Measurable u₀) (hq₀ : Measurable q₀) :
    Measurable (fun t ↦ completeMismatch d B (u t) (q t) (u₀ t) (q₀ t)) := by
  have he := (assembledDrift_localLipschitz (extendMindData d)
    (extendMindData_regular d hd)).continuous
  have hm : Measurable (⨆ s : B, fun t ↦ ENNReal.ofReal
    ‖assembledDrift (extendMindData d) (u t) (q t) s.val -
      assembledDrift (extendMindData d) (u₀ t) (q₀ t) s.val‖) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro s
      exact ((he.measurable.comp (hu.prodMk (hq.prodMk measurable_const))).sub
        (he.measurable.comp (hu₀.prodMk (hq₀.prodMk measurable_const)))).norm.ennreal_ofReal
    · intro t
      exact (ENNReal.continuous_ofReal.comp
        (((he.comp (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val))).sub
          (he.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_subtype_val)))).norm)).lowerSemicontinuous
  convert hm using 1
  ext t
  simp only [completeMismatch, iSup_apply]

private theorem mismatch_bound (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (B : Set (MindState (Fin N) n T Λ))
    (hB : IsCompact B) (hphys : ∀ s ∈ B, PhysicalMindState s)
    (u q u₀ q₀ : Fin N → ℝ) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (hq₀ : ∀ i, q₀ i ∈ ({0, 1} : Set ℝ))
    {s : MindState (Fin N) n T Λ} (hs : s ∈ B) :
    ‖assembledDrift d u q s - assembledDrift d u₀ q₀ s‖ ≤
      (completeMismatch d B u q u₀ q₀).toReal := by
  have hle : ENNReal.ofReal ‖assembledDrift d u q s - assembledDrift d u₀ q₀ s‖ ≤
      completeMismatch d B u q u₀ q₀ := by
    rw [completeMismatch_eq d B hphys u q u₀ q₀ hu hu₀ hq hq₀]
    exact le_iSup_of_le (⟨s, hs⟩ : B) le_rfl
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono (mismatch_finite d hd B hB u q u₀ q₀) hle

/-- D4 has no innovation; the other bounds retain the full joint loading. -/
def completeLoading (Gd : CoordinateIndex (Fin N) n T Λ → ℝ) :
    CoordinateIndex (Fin N) n T Λ → ℝ
  | .inr (.inr (.inr _)) => 0
  | c => Gd c

/-- PG1.20, with zero loading rows omitted from the martingale union bill. -/
def completeFailure (H b : ℝ) (Gd : CoordinateIndex (Fin N) n T Λ → ℝ) : ℝ :=
  min 1 (∑ c ∈ Finset.univ.filter (fun c ↦ completeLoading Gd c ≠ 0),
    2 * Real.exp (-(b ^ 2 / (2 * completeLoading Gd c ^ 2 * H))))

/-- PG1.20 on every original own-noise experiment. The finite integrated
supremum is the entry's stream hold, quantified over every chronological
history and every binary focus path. Neither stream nor entering events need
measurability premises: their outer failure bills give a measurable inner
certificate. Compact geometry, full drift Lipschitz and loading bounds are
primitive envelope data; the reference is the existing complete reference.
The physical floor is allowed in the envelope clearance. -/
theorem complete_state_certificate (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) (R : LearningReference E.mind.drift H)
    (B : Set (MindState (Fin N) n T Λ)) (hB : IsCompact B)
    (hphys : ∀ s ∈ B, PhysicalMindState s) (U : Set (Fin N → ℝ))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : completeError H L δ b A < r)
    (hbox : ∀ t, ∀ s, PhysicalMindState s → ‖s - R.path t‖ ≤ r → s ∈ B)
    (hlip : ∀ u ∈ U, ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ s ∈ B, PhysicalMindState s → ∀ s' ∈ B, PhysicalMindState s' →
        ‖assembledDrift E.mind.drift u q s - assembledDrift E.mind.drift u q s'‖ ≤ L * ‖s-s'‖)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hloading : ∀ s ∈ B, ∀ u ∈ U, 0 ≤ u → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, (E.mind.amplitude (s,u,q) c j)^2 ≤ Gd c ^ 2)
    (stream : Set Ω) (εstream εinit : ℝ)
    (hstreamMass : E.ground.μ.real streamᶜ ≤ εstream)
    (hinitMass : E.ground.μ.real {ω | δ < ‖(E.start.state ω).val - R.start.val‖} ≤ εinit)
    (hstream : ∀ ω ∈ stream, ∀ h, ChronologicalHistory h →
      ∀ q : ℝ → Fin N → ℝ, (∀ t i, q t i ∈ ({0, 1} : Set ℝ)) →
      let u := fun t ↦ strictPastInput E.world.world (max t 0) h ω
      (∀ t ∈ Icc (0 : ℝ) H, u t ∈ U) ∧
      (∫⁻ t in Ioc (0 : ℝ) H, completeMismatch E.mind.drift B (u t) (q t)
        (R.input t) (R.mode t)) ≤ ENNReal.ofReal A) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1 - completeFailure H b Gd - εstream - εinit ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          ‖(E.supportHistory ω).state t - R.path.IccExtend H.coe_nonneg t‖ ≤
            completeError H L δ b A ∧ (E.supportHistory ω).state t ∈ B) ∧
        (∀ f : PhysicalState N n T Λ → ℝ, ∀ Lread : ℝ, 0 ≤ Lread →
          (∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ s' : PhysicalState N n T Λ, s'.val ∈ B →
              |f s - f s'| ≤ Lread * ‖s.val-s'.val‖) →
          ∀ t a : ℝ, t ∈ Icc (0 : ℝ) H →
            (a + Lread * completeError H L δ b A < f (R.realPath t) →
              a < f ((E.supportHistory ω).realPath t)) ∧
            (f (R.realPath t) < a - Lread * completeError H L δ b A →
              f ((E.supportHistory ω).realPath t) < a)) ∧
        (∀ LO : ℝ, 0 ≤ LO →
          (∀ i, E.mind.reads.outputs i = true →
            ∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ s' : PhysicalState N n T Λ, s'.val ∈ B →
              |E.mind.reads.scores false s i - E.mind.reads.scores false s' i| ≤
                LO * ‖s.val-s'.val‖) →
          ∀ w, E.mind.reads.outputs w = true → ∀ ready, ready ∈ Icc (0 : ℝ) H →
          (∀ t ∈ Icc (0 : ℝ) H, ∀ i, E.mind.reads.outputs i = true → i ≠ w →
            E.mind.reads.scores false (R.realPath t) i <
              E.mind.reads.actionBar - LO * completeError H L δ b A) →
          E.mind.reads.actionBar + LO * completeError H L δ b A <
            E.mind.reads.scores false (R.realPath ready) w →
          ∃ t ∈ Icc 0 ready,
            (((E.supportHistory ω).native H false).search 0).event = some (t,w)) := by
  classical
  let μ := E.ground.μ
  let : IsProbabilityMeasure μ := E.ground.probability
  let bad := streamᶜ ∪ {ω | δ < ‖(E.start.state ω).val - R.start.val‖}
  let inner := (toMeasurable μ bad)ᶜ
  have him : MeasurableSet inner := (measurableSet_toMeasurable _ _).compl
  have his : ∀ ω ∈ inner, ω ∈ stream ∧ ‖(E.start.state ω).val - R.start.val‖ ≤ δ := by
    intro ω hω
    have hn : ω ∉ bad := fun h ↦ hω (subset_toMeasurable μ bad h)
    exact ⟨by simpa [bad] using fun h ↦ hn (Or.inl h),
      le_of_not_gt fun h ↦ hn (Or.inr h)⟩
  have hiμ : 1 - (εstream + εinit) ≤ μ.real inner := by
    have hbad : μ.real bad ≤ εstream + εinit :=
      (measureReal_union_le _ _).trans (add_le_add hstreamMass hinitMass)
    have he : μ.real innerᶜ = μ.real bad := by
      simp only [inner, compl_compl, measureReal_def, measure_toMeasurable]
    have hc := probReal_add_probReal_compl (μ := μ) him
    rw [he] at hc
    linarith
  obtain ⟨good, hgm, hgi, hg, hgμ, hn⟩ := E.own_allowance_event hH
    (fun _ ↦ b) (completeLoading Gd) (fun _ ↦ hb) inner him hiμ
  refine ⟨good, hgm, fun ω hω ↦ (his ω (hgi hω)).1, ?_, fun ω hω ↦ ⟨hg ω hω, ?_⟩⟩
  · have he : 0 ≤ εstream + εinit := add_nonneg
      (measureReal_nonneg.trans hstreamMass) (measureReal_nonneg.trans hinitMass)
    have hmin (S : ℝ) : min 1 (εstream + εinit + S) ≤ min 1 S + εstream + εinit := by
      rcases le_total S 1 with hs | hs
      · rw [min_eq_right hs]; exact (min_le_right _ _).trans_eq (by ring)
      · rw [min_eq_left hs]; linarith [min_le_left (1 : ℝ) (εstream + εinit + S)]
    have hh := hmin (∑ c ∈ Finset.univ.filter (fun c ↦ completeLoading Gd c ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * completeLoading Gd c ^ 2 * H))))
    unfold completeFailure
    linarith
  let G := E.supportHistory ω
  let D := G.toFinite H
  let h := (D.coupledHistory false).val
  let q := D.coupledMode
  let u := fun t ↦ strictPastInput E.world.world (max t 0) h ω
  have hu : ∀ t ∈ Icc (0 : ℝ) H, G.input t = u t := by
    intro t ht
    rw [physicalGlobal_input_eq G H t ht]
    unfold PhysicalWorld.input
    rw [max_eq_left ht.1]
    change (if E.own.data.toPhysicalNoiseData.Good ω then
      E.world.world t (actionPast t h) ω else 0) = u t
    simp only [u, strictPastInput, max_eq_left ht.1, ite_eq_left (hg ω hω)]
  have hq : ∀ t ∈ Icc (0 : ℝ) H, G.pulse t = q t :=
    fun t ht ↦ funext (physicalGlobal_pulse_eq G H t ht)
  obtain ⟨huU, hbudgetENN⟩ := hstream ω (his ω (hgi hω)).1 h
    (D.coupledHistory false).property q (fun t ↦ historyPulse_binary _ _ t)
  let M := fun t ↦ completeMismatch E.mind.drift B (u t) (q t) (R.input t) (R.mode t)
  let m := fun t ↦ (M t).toReal
  have hdata : G.data = E.mind.drift := rfl
  have hd : PhysicalCoefficientRegularity E.mind.drift := hdata ▸ G.regular
  have hMm : Measurable M := mismatch_measurable E.mind.drift hd B u q R.input R.mode
    (causalWorld_fixed_history_measurable _ _ _ E.world.causal h
      (D.coupledHistory false).property ω)
    (historyPulse_measurable _ _) R.input_measurable R.mode_measurable
  have hMf : ∀ t, M t ≠ ∞ := fun t ↦ mismatch_finite _ hd B hB _ _ _ _
  have hfinite : (∫⁻ t in Ioc (0 : ℝ) H, M t) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudgetENN
  have hmi : IntegrableOn m (Ioc (0 : ℝ) H) volume :=
    integrable_toReal_of_lintegral_ne_top hMm.aemeasurable hfinite
  have hm : IntervalIntegrable m volume 0 H :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mpr hmi
  have hbudget : (∫ t in (0 : ℝ)..H, m t) ≤ A := by
    rw [intervalIntegral.integral_of_le H.coe_nonneg,
      integral_toReal hMm.aemeasurable (Eventually.of_forall fun t ↦ (hMf t).lt_top)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbudgetENN).trans_eq
      (ENNReal.toReal_ofReal hA)
  have hmis : ∀ t ∈ Icc (0 : ℝ) H, ∀ s ∈ B,
      ‖assembledDrift E.mind.drift (G.input t) (G.pulse t) s -
        assembledDrift E.mind.drift (R.input t) (R.mode t) s‖ ≤ m t := by
    intro t ht s hs
    have hh := mismatch_bound G.data G.regular B hB hphys (G.input t) (G.pulse t)
      (R.input t) (R.mode t) (G.input_nonneg t) (R.input_nonnegative t ht)
      (G.pulse_mem t) (R.mode_binary t ht) hs
    have hdata : G.data = E.mind.drift := rfl
    rw [hdata] at hh
    simpa only [m, M, hu t ht, hq t ht] using hh
  have hm0 : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ m t := fun _ _ ↦ ENNReal.toReal_nonneg
  have hp : ∀ t ∈ Icc (0 : ℝ) H,
      ‖(E.supportHistory ω).state t - R.path.IccExtend H.coe_nonneg t‖ ≤
        completeError H L δ b A ∧ (E.supportHistory ω).state t ∈ B := by
    apply complete_state_path E H R ω B U L δ b A r hL hδ hb hA hroom hbox hlip
      (his ω (hgi hω)).2 m hm hm0 hbudget (fun t ht ↦ by rw [hu t ht]; exact huU t ht) hmis
    intro t ht hstate
    apply hn ω hω t ht
    exact Eventually.of_forall fun s hs c ↦ by
      have hsH : (s : ℝ) ∈ Icc 0 (H : ℝ) :=
        ⟨s.coe_nonneg, by exact_mod_cast hs.2.trans ht⟩
      have hlu := hloading (G.state s) (hstate s hs.2) (G.input s)
        (by rw [hu s hsH]; exact huU s hsH) (G.input_nonneg s) (G.pulse s) (G.pulse_mem s) c
      change ∑ j, (E.mind.amplitude (G.state s, G.input s, G.pulse s) c j)^2 ≤
        completeLoading Gd c ^ 2
      rcases c with ij | (i | (iv | il))
      · exact hlu.resolve_left (by rintro ⟨_, _, h⟩; cases h)
      · exact hlu.resolve_left (by rintro ⟨_, _, h⟩; cases h)
      · exact hlu.resolve_left (by rintro ⟨_, _, h⟩; cases h)
      · simp [E.admission.trace_noise_zero, completeLoading]
  have hr : 0 < r := lt_of_le_of_lt (by unfold completeError; positivity) hroom
  have href : ∀ t, R.path t ∈ B := fun t ↦
    hbox t _ (R.physical t) (by simpa using hr.le)
  exact ⟨hp, complete_terminal_read E H R ω B _ hp href,
    complete_first_action E H R ω B _ hp href⟩

end
end MindFormal.Page
