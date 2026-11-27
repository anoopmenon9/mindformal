import MindFormal.Run.LearningBrownianEvent
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.12, 02.20 paragraph 4: native focus held along a reference. When the reference holds one
focus mode throughout, no content or one content selected from the start, and the native focus
guards at every state within the corridor's error of the reference admit exactly that mode, the
actual run's own native pulse equals the reference's mode on the corridor's event. The proof is an
induction over the native releases: on each prefix where the pulses already agree the corridor
holds with no focus mismatch, so at the next release the actual state is close enough for IV to
select as the reference does (02.20's inductive agreement of native events at strict margins).
The focus mismatch is then zero, derived rather than supplied.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.12, IV: the focus mode holding one content, or none. -/
def heldMode (e : Option (Fin N)) : Fin N → ℝ := fun i ↦ if e = some i then 1 else 0

/-- 02.12, IV: a native schedule whose guards at each release mp ≤ H admit j and no other
content, whenever the earlier releases selected j at once, selects j at every such release, at the
release itself. -/
theorem native_schedule_held {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (j : Fin N)
    (step : ∀ m : ℕ, (m : ℝ) * pause ≤ H →
      (∀ k < m, (S.search k).event = some ((k : ℝ) * pause, j)) →
      0 ≤ guard ((m : ℝ) * pause) j ∧ ∀ i, i ≠ j → guard ((m : ℝ) * pause) i < 0) :
    ∀ m : ℕ, (m : ℝ) * pause ≤ H → (S.search m).event = some ((m : ℝ) * pause, j) := by
  have hp := S.positive_pause
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hprev : ∀ k < m, (S.search k).event = some ((k : ℝ) * pause, j) := fun k hk ↦
    ih k hk (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hp.le) hm)
  have hrel : S.release m = (m : ℝ) * pause := by
    cases m with
    | zero => simp [S.initial_release]
    | succ k =>
      rw [S.next_release k _ _ (hprev k (Nat.lt_succ_self k))]
      push_cast; ring
  obtain ⟨hj, hi⟩ := step m hm hprev
  cases he : (S.search m).event with
  | none => exact absurd hj (not_le.mpr ((S.search m).deferred he _ ⟨hrel.le, hm⟩ j))
  | some p =>
    obtain ⟨t, i⟩ := p
    have ha := (S.search m).attained t i he
    have ht : t = (m : ℝ) * pause := by
      refine le_antisymm ?_ (hrel ▸ ha.1)
      by_contra hlt
      exact absurd hj (not_le.mpr ((S.search m).earliest t i he _ hrel.le (lt_of_not_ge hlt) j))
    subst ht
    have hij : i = j := by
      by_contra hne
      exact absurd ha.2.2 (not_le.mpr (hi i hne))
    rw [hij]

/-- 02.12, IV: while the releases before mp have each selected j at once, the native pulse is
j's alone at every time of [0, mp). -/
theorem native_schedule_held_pulse {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (j : Fin N) {m : ℕ}
    (hm : ∀ k < m, (S.search k).event = some ((k : ℝ) * pause, j)) {t : ℝ} (ht0 : 0 ≤ t)
    (htm : t < (m : ℝ) * pause) :
    nativeFocusPulse S t = heldMode (some j) := by
  have hp := S.positive_pause
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at htm; linarith
    · exact h
  funext i
  unfold nativeFocusPulse heldMode
  set k := ⌊t / pause⌋₊ with hk
  have hkt : (k : ℝ) * pause ≤ t := by
    have := Nat.floor_le (div_nonneg ht0 hp.le)
    rw [← hk] at this
    calc (k : ℝ) * pause ≤ t / pause * pause := mul_le_mul_of_nonneg_right this hp.le
      _ = t := div_mul_cancel₀ t hp.ne'
  have htk : t < (k : ℝ) * pause + pause := by
    have := Nat.lt_floor_add_one (t / pause)
    rw [← hk] at this
    have h2 : t / pause * pause < ((k : ℝ) + 1) * pause := mul_lt_mul_of_pos_right this hp
    rw [div_mul_cancel₀ t hp.ne'] at h2
    linarith
  have hkm : k < m := by
    by_contra hge
    have : (m : ℝ) * pause ≤ (k : ℝ) * pause :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp hge) hp.le
    linarith
  split_ifs with hA hB hB
  · rfl
  · exfalso
    obtain ⟨l, s, hl, hst, -⟩ := hA
    rcases Nat.lt_or_ge l m with hlm | hlm
    · rw [hm l hlm] at hl
      exact hB (congrArg some (Prod.ext_iff.mp (Option.some.inj hl)).2)
    · have hlast := hm (m - 1) (by omega)
      have hsep := native_event_separated S (show m - 1 < l by omega) hlast hl
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast] at hsep
      nlinarith
  · exfalso
    have hji : j = i := Option.some.inj hB
    subst hji
    exact hA ⟨k, (k : ℝ) * pause, hm k hkm, hkt, htk⟩
  · rfl

/-- 02.12, IV: a native schedule whose guards are all negative at each time t of [0,H] before
which no search has selected has no event at all. -/
theorem native_schedule_quiet {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause)
    (step : ∀ t ∈ Icc 0 H, (∀ m s i, (S.search m).event = some (s, i) → t ≤ s) →
      ∀ i, guard t i < 0) :
    ∀ m, (S.search m).event = none := by
  have h0 : (S.search 0).event = none := by
    cases he : (S.search 0).event with
    | none => rfl
    | some p =>
      obtain ⟨s, i⟩ := p
      have ha := (S.search 0).attained s i he
      rw [S.initial_release] at ha
      have hafter : ∀ m s' i', (S.search m).event = some (s', i') → s ≤ s' := by
        intro m s' i' hm
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h
          rw [he] at hm
          exact le_of_eq (Prod.ext_iff.mp (Option.some.inj hm)).1
        · have := native_event_separated S h he hm
          linarith [S.positive_pause]
      exact absurd ha.2.2 (not_le.mpr (step s ⟨ha.1, ha.2.1⟩ hafter i))
  intro m
  induction m with
  | zero => exact h0
  | succ m ih => exact S.terminal m ih

/-- 02.12, IV: with no native event the pulse is zero. -/
theorem native_schedule_quiet_pulse {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (hS : ∀ m, (S.search m).event = none) (t : ℝ) :
    nativeFocusPulse S t = heldMode none := by
  funext i
  unfold nativeFocusPulse heldMode
  have hA : ¬ ∃ l s, (S.search l).event = some (s, i) ∧ s ≤ t ∧ t < s + pause := by
    rintro ⟨l, s, hl, -⟩
    rw [hS l] at hl
    cases hl
  simp [hA]

/-- 02.20: a verified continuing reference restricted to the prefix [0,a] of its horizon. -/
def LearningReference.prefix {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (a : ℝ≥0) (ha : a ≤ H) : LearningReference d a where
  start := R.start
  input := R.input
  mode := R.mode
  input_measurable := R.input_measurable
  mode_measurable := R.mode_measurable
  input_nonnegative := fun t ht ↦ R.input_nonnegative t ⟨ht.1, ht.2.trans (by exact_mod_cast ha)⟩
  mode_binary := fun t ht ↦ R.mode_binary t ⟨ht.1, ht.2.trans (by exact_mod_cast ha)⟩
  path := prefixPath ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩ R.path
  physical := fun t ↦ R.physical _
  integrable := by
    have hf := forcing_prefix_integrable H.coe_nonneg ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
      (learningForcing d H.coe_nonneg R.input R.mode R.path) R.integrable
    refine hf.congr ?_
    intro t ht
    change t ∈ uIoc 0 (a : ℝ) at ht
    rw [uIoc_of_le a.coe_nonneg] at ht
    have ht' : t ∈ Icc (0 : ℝ) a := ⟨ht.1.le, ht.2⟩
    have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1.le, ht.2.trans (by exact_mod_cast ha)⟩
    simp only [learningForcing, ContinuousMap.coe_IccExtend]
    rw [Set.IccExtend_of_mem _ _ htH, Set.IccExtend_of_mem _ _ ht']
    rfl
  equation := by
    have hh := reflectedForcing_prefix H.coe_nonneg ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
      mindFloor
      (learningForcing d H.coe_nonneg R.input R.mode R.path) R.integrable R.start.val 0
    rw [R.equation] at hh
    refine Eq.trans ?_ hh
    have h0 : prefixPath ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
        (0 : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ)) = 0 := by
      ext t; rfl
    rw [h0]
    apply reflectedForcing_congr_before
    intro t ht
    symm
    have ht' : t ∈ Icc (0 : ℝ) a := ⟨ht.1, ht.2.le⟩
    have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.le.trans (by exact_mod_cast ha)⟩
    simp only [learningForcing, ContinuousMap.coe_IccExtend]
    rw [Set.IccExtend_of_mem _ _ htH, Set.IccExtend_of_mem _ _ ht']
    rfl

/-- 02.20: the restricted reference's path is the reference's on the prefix. -/
theorem LearningReference.prefix_IccExtend {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) {a : ℝ≥0} (ha : a ≤ H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    (R.prefix a ha).path.IccExtend a.coe_nonneg t = R.path.IccExtend H.coe_nonneg t := by
  have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.trans (by exact_mod_cast ha)⟩
  simp only [ContinuousMap.coe_IccExtend]
  rw [Set.IccExtend_of_mem _ _ htH, Set.IccExtend_of_mem _ _ ht]
  rfl

/-- 02.20 paragraph 4: the corridor's error grows with the horizon. -/
theorem learningCorridorError_mono (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) {H H' U B C d0 dw Δu Δq : ℝ} (hHH : H ≤ H')
    (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hΔu : 0 ≤ Δu) (hΔq : 0 ≤ Δq) :
    learningCorridorError d hd H U B C d0 dw Δu Δq ≤
      learningCorridorError d hd H' U B C d0 dw Δu Δq := by
  have hK : (0 : ℝ) ≤ fullBoxLipschitz d hd U (B+C) := (fullBoxLipschitz d hd U (B+C)).coe_nonneg
  unfold learningCorridorError
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hHH (by positivity))

/-- 02.20 paragraph 4, THE CORRIDOR ON A PREFIX, one actual realization: the corridor's bound at
horizon H holds at every time of [0,a], a ≤ H, when the noise driver, the inputs and their
mismatch, and the focus mismatch are controlled on [0,a] only. -/
theorem physicalGlobal_prefix_corridor (G : PhysicalGlobalData N n T Λ) {H : ℝ≥0}
    (R : LearningReference G.data H) {a : ℝ≥0} (ha : a ≤ H) {U B C d0 dw Δu Δq : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw)
    (hΔu : 0 ≤ Δu) (hΔq : 0 ≤ Δq) (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (a : ℝ), ‖G.input t‖ ≤ U)
    (hrefinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hstart : ‖G.start.val - R.start.val‖ ≤ d0)
    (hdriver : ∀ t : ℝ≥0, t ≤ a → ‖G.driver t‖ ≤ dw)
    (hinput_error : ∀ t ∈ Icc 0 (a : ℝ), (∫ s in (0 : ℝ)..t, ‖G.input s - R.input s‖) ≤ Δu)
    (hfocus_error : ∀ t ∈ Icc 0 (a : ℝ), (∫ s in (0 : ℝ)..t, ‖G.pulse s - R.mode s‖) ≤ Δq)
    (hclose : learningCorridorError G.data G.regular H U B C d0 dw Δu Δq < C) :
    ∀ t ∈ Icc 0 (a : ℝ), ‖G.state t - R.path.IccExtend H.coe_nonneg t‖ ≤
      learningCorridorError G.data G.regular H U B C d0 dw Δu Δq := by
  let D := G.toFinite a
  let R' := R.prefix a ha
  have hmono := learningCorridorError_mono G.data G.regular (U := U) (B := B) (C := C)
    (show (a : ℝ) ≤ H by exact_mod_cast ha) hd0 hdw hΔu hΔq
  have hi (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G a t ht).symm
  have hq (t : ℝ) (ht : t ∈ Icc 0 (a : ℝ)) : D.coupledMode t = G.pulse t :=
    funext (fun i ↦ (physicalGlobal_pulse_eq G a t ht i).symm)
  have hc := coupled_learning_corridor D R' hU hB hC hd0 hdw hΔu hΔq
    (fun t ↦ href _) (fun t ht ↦ by rw [hi t ht]; exact hinput t ht)
    (fun t ht ↦ hrefinput t ⟨ht.1, ht.2.trans (by exact_mod_cast ha)⟩) hstart
    (fun t ↦ hdriver ⟨t, t.property.1⟩ t.property.2)
    (fun t ↦ by
      have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s - R'.input s‖) =
          (∫ s in (0 : ℝ)..(t : ℝ), ‖G.input s - R.input s‖) := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro s hs
        dsimp only
        rw [hi s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        rfl
      rw [he]; exact hinput_error t t.property)
    (fun t ↦ by
      have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s - R'.mode s‖) =
          (∫ s in (0 : ℝ)..(t : ℝ), ‖G.pulse s - R.mode s‖) := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro s hs
        dsimp only
        rw [hq s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
        rfl
      rw [he]; exact hfocus_error t t.property)
    (hmono.trans_lt hclose)
  intro t ht
  let t' : HorizonTime (a : ℝ) := ⟨t, ht⟩
  have hs : G.state t = D.response D.coupledHistory t' := by
    rw [physicalGlobal_state_eq G a t ht]
    exact Set.IccExtend_val a.2 _ t'
  have hr : R.path.IccExtend H.coe_nonneg t = R'.path t' := by
    rw [← R.prefix_IccExtend ha ht]
    simp only [ContinuousMap.coe_IccExtend]
    rw [Set.IccExtend_of_mem _ _ ht]
  rw [hs, hr]
  exact (hc t').1.trans hmono

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 paragraph 4: quantitative controls of the corridor for a reference that holds one focus
mode throughout: the Lipschitz corridor's controls with no focus allowance, the held mode (no
content, or one content), and the native margins: at every time of [0,H] and every physical state
within the corridor's error of the reference, a content's focus guard is nonnegative exactly when
it is the held content. -/
structure LearningHeldControl (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : Ω → LearningReference S.data H) where
  U : ℝ
  B : ℝ
  C : ℝ
  d0 : ℝ
  dw : ℝ
  Δu : ℝ
  εu : ℝ
  hU : 0 ≤ U
  hB : 0 ≤ B
  hC : 0 ≤ C
  hd0 : 0 ≤ d0
  hdw : 0 ≤ dw
  hΔu : 0 ≤ Δu
  levels : J → ℝ
  levels_pos : ∀ j, 0 < levels j
  rows : ∀ i, S.driver.allow levels i ≤ dw
  world : Set Ω
  world_measurable : MeasurableSet world
  world_mass : 1-εu ≤ S.μ.real world
  reference_bound : ∀ z t, ‖(R z).path t‖ ≤ B
  reference_input : ∀ z, ∀ t ∈ Icc 0 (H : ℝ), ‖(R z).input t‖ ≤ U
  start_bound : ∀ z, ‖(S.start z).val-(R z).start.val‖ ≤ d0
  input_bound : ∀ z ∈ world, ∀ t ∈ Icc 0 (H : ℝ), ‖(S.globalData z).input t‖ ≤ U
  input_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).input s-(R z).input s‖) ≤ Δu
  held : Option (Fin N)
  mode : ∀ z, ∀ t ∈ Ico 0 (H : ℝ), (R z).mode t = heldMode held
  closure : learningCorridorError S.data S.regular H U B C d0 dw Δu 0 < C
  margins : ∀ z, ∀ t ∈ Icc 0 (H : ℝ), ∀ y : PhysicalState N n T Λ,
    ‖y.val - (R z).path.IccExtend H.coe_nonneg t‖ ≤
      learningCorridorError S.data S.regular H U B C d0 dw Δu 0 →
    ∀ i, (0 ≤ S.reads.guards true y i ↔ held = some i)

/-- 02.20 paragraph 4: the held corridor's computed full-state allowance. -/
def LearningHeldControl.error {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningHeldControl S R) : ℝ :=
  learningCorridorError S.data S.regular H P.U P.B P.C P.d0 P.dw P.Δu 0

/-- 02.20 RP6/RP10: the held corridor's failure allowance, as the corridor's. -/
def LearningHeldControl.failure {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningHeldControl S R) : ℝ :=
  min 1 (P.εu+S.driver.failure H P.levels)

/-- 02.20 RP9--RP10 paragraph 4, THE HELD CORRIDOR'S EVENT, actual run, for any case of noise:
one measurable event, inside the control's world, of mass at least 1-failure on which the actual
run's own native focus pulse is the reference's held mode at every time of [0,H], and every actual
state stays within the corridor's error of the reference. The native pulse is derived, release by
release, from the margins; no focus allowance is supplied. -/
theorem physical_learning_held_event (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure S.μ] {H : ℝ≥0} (R : Ω → LearningReference S.data H)
    (P : LearningHeldControl S R) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.world ∧ 1-P.failure ≤ S.μ.real good ∧
      ∀ z ∈ good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖(S.globalData z).state t - (R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error ∧
        (S.globalData z).pulse t = heldMode P.held := by
  have hA : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good, hgood, hsub, hmass, hnoise⟩ := noise_excursion_event S.driver
    H P.levels P.levels_pos P.world {z | S.Good z}
    P.world_measurable hA (physicalBrownian_good_ae S) P.world_mass
  refine ⟨good, hgood, fun z hz ↦ (hsub hz).1, hmass, ?_⟩
  intro z hz
  have hw := (hsub hz).1
  have hAz : S.Good z := (hsub hz).2
  let G := S.globalData z
  have hdr (t : ℝ≥0) (ht : t ≤ H) : ‖G.driver t‖ ≤ P.dw := by
    have he : G.driver t = S.driver.path t z := by
      simp only [G, PhysicalNoiseData.globalData, hAz, dite_true, ContinuousMap.coe_mk]
    rw [he]
    apply (pi_norm_le_iff_of_nonneg P.hdw).mpr
    intro i
    exact (hnoise z hz t ht i).trans (P.rows i)
  -- the corridor on every prefix where the pulse is already the held mode
  have hcorr (a : ℝ≥0) (ha : a ≤ H)
      (hpulse : ∀ s ∈ Ico 0 (a : ℝ), G.pulse s = heldMode P.held) :
      ∀ t ∈ Icc 0 (a : ℝ), ‖G.state t - (R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error := by
    have haH : (a : ℝ) ≤ H := by exact_mod_cast ha
    refine physicalGlobal_prefix_corridor G (R z) ha P.hU P.hB P.hC P.hd0 P.hdw P.hΔu le_rfl
      (P.reference_bound z) (fun t ht ↦ P.input_bound z hw t ⟨ht.1, ht.2.trans haH⟩)
      (P.reference_input z) (P.start_bound z) (fun t ht ↦ hdr t (ht.trans ha))
      (fun t ht ↦ P.input_error z hw ⟨t, ht.1, ht.2.trans haH⟩) (fun t ht ↦ ?_) P.closure
    · have he : (∫ s in (0 : ℝ)..t, ‖G.pulse s - (R z).mode s‖) = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht.1
        intro s hs
        dsimp only
        rw [hpulse s ⟨hs.1.le, hs.2.trans_le ht.2⟩,
          P.mode z s ⟨hs.1.le, (hs.2.trans_le ht.2).trans_le haH⟩, sub_self, norm_zero]
      rw [he, intervalIntegral.integral_zero]
  -- the pulse through the native schedule on [0,H]
  have hfield (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      G.pulse t = nativeFocusPulse (G.native H true) t :=
    funext fun i ↦ physicalGlobal_native_focus_field G H t ht i
  have hguard (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ))
      (hclose : ‖G.state t - (R z).path.IccExtend H.coe_nonneg t‖ ≤ P.error) (i : Fin N) :
      (0 ≤ S.reads.guards true (G.realPath t) i ↔ P.held = some i) :=
    P.margins z t ht (G.realPath t) hclose i
  have hpulse : ∀ t ∈ Icc 0 (H : ℝ), G.pulse t = heldMode P.held := by
    cases hheld : P.held with
    | none =>
      have hq := native_schedule_quiet (G.native H true) (fun t ht hbefore i ↦ by
        have hp : ∀ s ∈ Ico 0 t, G.pulse s = heldMode none := by
          intro s hs
          rw [hfield s ⟨hs.1, hs.2.le.trans ht.2⟩]
          funext k
          unfold nativeFocusPulse heldMode
          have hA : ¬ ∃ l s', (G.native H true |>.search l).event = some (s', k) ∧ s' ≤ s ∧
              s < s' + G.pause true := by
            rintro ⟨l, s', hl, hs', -⟩
            linarith [hbefore l s' k hl, hs.2]
          simp [hA]
        have hc := hcorr ⟨t, ht.1⟩ (show (⟨t, ht.1⟩ : ℝ≥0) ≤ H from ht.2)
          (by rw [hheld]; exact hp) t ⟨ht.1, le_rfl⟩
        have := hguard t ht hc i
        rw [hheld] at this
        exact lt_of_not_ge fun h ↦ by simpa using this.mp h)
      intro t ht
      rw [hfield t ht]
      exact native_schedule_quiet_pulse _ hq t
    | some j =>
      have hp0 := G.pause_pos true
      have hsel := native_schedule_held (G.native H true) j (fun m hm hprev ↦ by
        have hmH : (0 : ℝ) ≤ (m : ℝ) * G.pause true := by positivity
        have hp : ∀ s ∈ Ico 0 ((m : ℝ) * G.pause true), G.pulse s = heldMode (some j) := by
          intro s hs
          rw [hfield s ⟨hs.1, hs.2.le.trans hm⟩]
          exact native_schedule_held_pulse _ j hprev hs.1 hs.2
        have hc := hcorr ⟨(m : ℝ) * G.pause true, hmH⟩ (show (⟨_, hmH⟩ : ℝ≥0) ≤ H from hm)
          (by rw [hheld]; exact hp) _ ⟨hmH, le_rfl⟩
        have hg := hguard _ ⟨hmH, hm⟩ hc
        rw [hheld] at hg
        refine ⟨(hg j).mpr rfl, fun i hij ↦ lt_of_not_ge fun h ↦ hij ?_⟩
        exact (Option.some.inj ((hg i).mp h)).symm)
      intro t ht
      rw [hfield t ht]
      set m := ⌊t / G.pause true⌋₊ + 1 with hm
      have htm : t < (m : ℝ) * G.pause true := by
        have := Nat.lt_floor_add_one (t / G.pause true)
        have h2 : t / G.pause true * G.pause true < (m : ℝ) * G.pause true := by
          apply mul_lt_mul_of_pos_right _ hp0
          rw [hm]; push_cast; exact this
        rwa [div_mul_cancel₀ t hp0.ne'] at h2
      refine native_schedule_held_pulse _ j (fun k hk ↦ hsel k ?_) ht.1 htm
      have hkf : k ≤ ⌊t / G.pause true⌋₊ := by omega
      have h1 : (k : ℝ) ≤ t / G.pause true :=
        (Nat.cast_le.mpr hkf).trans (Nat.floor_le (div_nonneg ht.1 hp0.le))
      calc (k : ℝ) * G.pause true ≤ t / G.pause true * G.pause true :=
            mul_le_mul_of_nonneg_right h1 hp0.le
        _ = t := div_mul_cancel₀ t hp0.ne'
        _ ≤ H := ht.2
  intro t ht
  refine ⟨hcorr H le_rfl (fun s hs ↦ hpulse s ⟨hs.1, hs.2.le⟩) t ht, hpulse t ht⟩

end
end MindFormal
