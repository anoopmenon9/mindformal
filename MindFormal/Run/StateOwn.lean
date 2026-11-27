import MindFormal.Run.StateAdapter
import MindFormal.Tools.PredictableAgreement
import MindFormal.Tools.DiagonalReflection
set_option linter.style.header false

/-!
02.12: **the run on its own noise, on an event.** The experiment's run is the bridge's state, and
its noise the mind's own, up to the truncation's exit (`run_is_state_on`, `amp_own_at`). Here the
exit is closed path by path. Native records are finitely many, so a path
records nothing for a short while after any time (`native_gap`); two paths that agree up to a time
therefore have the same strict-past records a little beyond it (`observe_past_eq`), and where the
run and the state agree the run's world input is the state's own (`input_eq_of_agree`). Hence, if
up to a time the run stays in a set strictly inside the truncation's ball and its world input in a
set inside the clamp, the state never reaches the ball's edge or the clamp before then: the first
time it would, it is the run, strictly inside, and stays so a little longer
(`StateMindData.inside_of_run`). Up to that time the run is then the state and its noise the
instance's own amplitude at its own state, input and focus (`StateExperiment.OnOwnNoise`,
`StateExperiment.onOwnNoise_of_run`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-! ### Native records after a time -/

/-- **A native schedule records nothing for a short while after any time.** -/
theorem native_gap {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (a : ℝ) :
    ∃ δ > 0, ∀ k t i, (s.search k).event = some (t, i) → a < t → a + δ ≤ t := by
  classical
  set f : ℕ → ℝ := fun k ↦ match (s.search k).event with
    | some p => if a < p.1 then p.1 - a else 1
    | none => 1 with hfdef
  have hf : ∀ k, 0 < f k := by
    intro k
    simp only [hfdef]
    split
    · split_ifs with h
      · linarith
      · exact one_pos
    · exact one_pos
  have hne : (Finset.range (⌊H / pause⌋₊ + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_inf' hne f
  refine ⟨(Finset.range (⌊H / pause⌋₊ + 1)).inf' hne f, by rw [hk0]; exact hf k0, ?_⟩
  intro k t i he hat
  have hk : k ∈ Finset.range (⌊H / pause⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (native_event_index_cap s he))
  have h1 := Finset.inf'_le f hk
  have h2 : f k = t - a := by simp only [hfdef, he, hat, ite_true]
  linarith

/-- **Records are local in the path, a little beyond a time of agreement.** Where two physical paths
agree up to `a ≤ H`, their native records have the same strict past at every time up
to `a + δ`, for some `δ > 0`: neither records anything in between. -/
theorem observe_past_eq {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (D : PhysicalCouplingData H N n T Λ) (x y : C(HorizonTime H, PhysicalState N n T Λ))
    {a : ℝ} (haH : a ≤ H) (hxy : ∀ u : HorizonTime H, (u : ℝ) ≤ a → x u = y u) :
    ∃ δ > 0, ∀ c r, r ≤ a + δ →
      actionPast r (nativeActionHistory (D.observe x c)) =
        actionPast r (nativeActionHistory (D.observe y c)) := by
  have hext : ∀ u ∈ Icc 0 a,
      x.IccExtend D.horizon_nonneg u = y.IccExtend D.horizon_nonneg u := by
    intro u hu
    have hm : u ∈ Icc 0 H := ⟨hu.1, hu.2.trans haH⟩
    rw [show x.IccExtend D.horizon_nonneg u = x ⟨u, hm⟩ from Set.IccExtend_of_mem _ _ hm,
      show y.IccExtend D.horizon_nonneg u = y ⟨u, hm⟩ from Set.IccExtend_of_mem _ _ hm]
    exact hxy _ hu.2
  have hgap : ∀ c, ∃ δ > 0,
      (∀ k t i, ((D.observe x c).search k).event = some (t, i) → a < t → a + δ ≤ t) ∧
      (∀ k t i, ((D.observe y c).search k).event = some (t, i) → a < t → a + δ ≤ t) := by
    intro c
    obtain ⟨δ1, h1, hδ1⟩ := native_gap (D.observe x c) a
    obtain ⟨δ2, h2, hδ2⟩ := native_gap (D.observe y c) a
    refine ⟨min δ1 δ2, lt_min h1 h2, fun k t i he hat ↦ ?_, fun k t i he hat ↦ ?_⟩
    · linarith [hδ1 k t i he hat, min_le_left δ1 δ2]
    · linarith [hδ2 k t i he hat, min_le_right δ1 δ2]
  obtain ⟨δf, hf0, hf⟩ := hgap false
  obtain ⟨δt, ht0, ht⟩ := hgap true
  refine ⟨min δf δt, lt_min hf0 ht0, fun c r hr ↦ ?_⟩
  obtain ⟨δ, hδle, hx, hy⟩ : ∃ δ, min δf δt ≤ δ ∧
      (∀ k t i, ((D.observe x c).search k).event = some (t, i) → a < t → a + δ ≤ t) ∧
      (∀ k t i, ((D.observe y c).search k).event = some (t, i) → a < t → a + δ ≤ t) := by
    cases c
    · exact ⟨δf, min_le_left _ _, hf⟩
    · exact ⟨δt, min_le_right _ _, ht⟩
  have hguard : ∀ u ∈ Icc 0 a, D.guard c (x.IccExtend D.horizon_nonneg u) =
      D.guard c (y.IccExtend D.horizon_nonneg u) := fun u hu ↦ by rw [hext u hu]
  have hscore : ∀ u ∈ Icc 0 a, D.score c (x.IccExtend D.horizon_nonneg u) =
      D.score c (y.IccExtend D.horizon_nonneg u) := fun u hu ↦ by rw [hext u hu]
  apply native_history_past_congr
  · intro k t i he htr
    have hta : t ≤ a := by
      by_contra hlt
      linarith [hx k t i he (not_le.mp hlt)]
    exact native_schedule_local_transfer (D.observe x c) (D.observe y c) haH hguard hscore k t i
      he hta
  · intro k t i he htr
    have hta : t ≤ a := by
      by_contra hlt
      linarith [hy k t i he (not_le.mp hlt)]
    exact native_schedule_local_transfer (D.observe y c) (D.observe x c) haH
      (fun u hu ↦ (hguard u hu).symm) (fun u hu ↦ (hscore u hu).symm) k t i he hta

/-! ### The truncation's exit, closed from the run's side -/

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- **The run's world input is the state's own, a little beyond a time up to which they agree.**
Almost surely, whenever the run and the state agree up to a time `a` within the horizon, the state
physical, the run's world input is the world's at the strict past of the state's own action record
at every time up to `a + δ` within the horizon, for some `δ > 0`. -/
theorem input_eq_of_agree : ∀ᵐ ω ∂M.μ, ∀ a ≤ M.horizon,
    (∀ s ≤ a, PhysicalMindState (M.finalStage.state s ω) ∧
      ((M.toNoiseData.globalData ω).path s).val = M.finalStage.state s ω) →
    ∃ δ > 0, ∀ r : ℝ≥0, (r : ℝ) ≤ a + δ → r ≤ M.horizon →
      (M.toNoiseData.globalData ω).input r =
        strictPastInput M.world r (M.finalStage.records ω false) ω := by
  filter_upwards [physicalBrownian_global_identification M.toNoiseData] with ω hG a haH hag
  obtain ⟨-, hread, hpath, -⟩ := hG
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
  refine ⟨δ, hδ, fun r hr hrH ↦ ?_⟩
  rw [physicalGlobal_input_eq (S.globalData ω) M.horizon r ⟨r.coe_nonneg, by exact_mod_cast hrH⟩,
    (physical_coupled_solution D).2 false]
  simp only [PhysicalWorld.input, max_eq_left r.coe_nonneg]
  rw [hpast false r hr]
  change (S.globalData ω).read r _ = _
  rw [hread]
  rfl

/-- **02.12: the state stays inside the truncation while the run stays inside a smaller set.** At
the activity floor, let every state of `B` lie strictly inside the ball of the truncation radius and
every input of `V` within the clamp. Almost surely, if up to a time within the horizon the run stays
in `B` and its world input in `V`, then up to that time the state lies in the ball and its world
input within the clamp. -/
theorem inside_of_run (hM : M.ranges = floorRanges) {B : Set (MindState (Fin N) n T Λ)}
    {V : Set (Fin N → ℝ)} (hB : ∀ x ∈ B, ‖x‖ < M.radius) (hV : ∀ u ∈ V, ‖u‖ ≤ M.inputBound) :
    ∀ᵐ ω ∂M.μ, ∀ t ≤ M.horizon, (∀ s ≤ t, ((M.toNoiseData.globalData ω).path s).val ∈ B ∧
      (M.toNoiseData.globalData ω).input s ∈ V) →
    ∀ s ≤ t, ‖M.finalStage.state s ω‖ ≤ M.radius ∧
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound := by
  filter_upwards [M.run_is_state_on hM, M.input_eq_of_agree] with ω hrun hinp t htH hBV
  set X := fun s ↦ M.finalStage.state s ω
  set Y := fun s ↦ ((M.toNoiseData.globalData ω).path s).val
  set In : ℝ≥0 → Prop := fun a ↦ ∀ s ≤ a, ‖X s‖ ≤ M.radius ∧
    ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound
  have hX : Continuous X := M.finalStage.cont ω
  have hY : Continuous Y := continuous_subtype_val.comp (M.toNoiseData.globalData ω).path.continuous
  have hagree : ∀ a ≤ t, In a → ∀ s ≤ a, PhysicalMindState (X s) ∧ Y s = X s :=
    fun a hat hin ↦ hrun a (hat.trans htH) fun s _ hs ↦ hin s hs
  -- inside up to a time where the run and the state agree up to it
  have hclose : ∀ a ≤ t, (∀ s ≤ a, PhysicalMindState (X s) ∧ Y s = X s) →
      ‖X a‖ < M.radius ∧ ‖strictPastInput M.world a (M.finalStage.records ω false) ω‖ ≤
        M.inputBound := by
    intro a hat hag
    obtain ⟨δ, hδ, hδin⟩ := hinp a (hat.trans htH) hag
    refine ⟨?_, ?_⟩
    · rw [← (hag a le_rfl).2]
      exact hB _ (hBV a hat).1
    · rw [← hδin a (by linarith) (hat.trans htH)]
      exact hV _ (hBV a hat).2
  set A : Set ℝ≥0 := {a | a ≤ t ∧ In a}
  have h0 : (0 : ℝ≥0) ∈ A := by
    refine ⟨zero_le, fun s hs ↦ ?_⟩
    rw [nonpos_iff_eq_zero.mp hs]
    have hag0 : ∀ s ≤ (0 : ℝ≥0), PhysicalMindState (X s) ∧ Y s = X s :=
      hrun 0 zero_le (fun s hs0 hs ↦ absurd hs (not_le.mpr hs0))
    exact ⟨(hclose 0 zero_le hag0).1.le, (hclose 0 zero_le hag0).2⟩
  have hbdd : BddAbove A := ⟨t, fun a ha ↦ ha.1⟩
  set σ := sSup A
  have hσt : σ ≤ t := csSup_le ⟨0, h0⟩ fun a ha ↦ ha.1
  -- the state and the run agree before σ, so up to σ
  have hbefore : ∀ s < σ, In s := by
    intro s hs
    obtain ⟨a, ha, hsa⟩ := (lt_csSup_iff hbdd ⟨0, h0⟩).mp hs
    exact fun r hr ↦ ha.2 r (hr.trans hsa.le)
  have hagσ : ∀ s ≤ σ, PhysicalMindState (X s) ∧ Y s = X s := by
    intro s hs
    rcases hs.lt_or_eq with hs | hseq
    · exact hagree s ((hs.trans_le hσt).le) (hbefore s hs) s le_rfl
    · rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hpos | h0s
      · have hcl : IsClosed {r | Y r = X r} := isClosed_eq hY hX
        have hmem : s ∈ closure (Ico 0 s) := by
          rw [closure_Ico hpos.ne]; exact ⟨zero_le, le_rfl⟩
        have hYX : Y s = X s := hcl.closure_subset_iff.mpr
          (fun r hr ↦ (hagree r ((hr.2.trans_eq hseq).trans_le hσt).le
            (hbefore r (hr.2.trans_eq hseq)) r le_rfl).2) hmem
        refine ⟨?_, hYX⟩
        rw [← hYX]
        exact ((M.toNoiseData.globalData ω).path s).property
      · rw [← h0s]
        exact hrun 0 zero_le (fun r hr0 hr ↦ absurd hr (not_le.mpr hr0)) 0 le_rfl
  have hInσ : In σ := by
    intro s hs
    rcases hs.lt_or_eq with hs | hseq
    · exact hbefore s hs s le_rfl
    · rw [hseq]
      exact ⟨(hclose σ hσt hagσ).1.le, (hclose σ hσt hagσ).2⟩
  -- σ is t: otherwise the state stays inside a little longer
  have hσeq : σ = t := by
    by_contra hne
    have hlt : σ < t := lt_of_le_of_ne hσt hne
    obtain ⟨δ2, hδ2, hδin⟩ := hinp σ (hσt.trans htH) hagσ
    have hXσ : ‖X σ‖ < M.radius := (hclose σ hσt hagσ).1
    obtain ⟨δ1, hδ1, hball⟩ : ∃ δ1 > (0 : ℝ), ∀ s, dist s σ < δ1 → ‖X s‖ < M.radius := by
      have hopen : IsOpen {s | ‖X s‖ < M.radius} := isOpen_lt (continuous_norm.comp hX)
        continuous_const
      obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hopen σ hXσ
      exact ⟨ε, hε, fun s hs ↦ hεs (Metric.mem_ball.mpr hs)⟩
    set d : ℝ≥0 := ⟨min δ1 δ2 / 2, by positivity⟩
    have hd0 : 0 < d := by
      change (0 : ℝ) < min δ1 δ2 / 2
      positivity
    set a' := min (σ + d) t
    have ha'A : a' ∈ A := by
      refine ⟨min_le_right _ _, fun s hs ↦ ?_⟩
      rcases le_or_gt s σ with hsσ | hsσ
      · exact hInσ s hsσ
      · have hsd : (s : ℝ) ≤ σ + min δ1 δ2 / 2 := by
          have := hs.trans (min_le_left _ _)
          exact_mod_cast this
        have hst : s ≤ t := hs.trans (min_le_right _ _)
        refine ⟨(hball s ?_).le, ?_⟩
        · rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (by exact_mod_cast hsσ))]
          have := min_le_left δ1 δ2
          linarith
        · rw [← hδin s (by have := min_le_right δ1 δ2; linarith) (hst.trans htH)]
          exact hV _ (hBV s hst).2
    have hσlt : σ < a' := lt_min (lt_add_of_pos_right σ hd0) hlt
    exact absurd (le_csSup hbdd ha'A) (not_le.mpr hσlt)
  rw [← hσeq]
  exact hInσ

end StateMindData

/-! ### The run on its own noise -/

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- **02.12, C3: the experiment's run is, through `t`, the mind's run on its own noise**: at every
time of `[0,t]` the run is the bridge's state and physical, and at almost every time of `(0,t]` the
amplitude of the experiment's noise along the run is the instance's amplitude at the run's state,
the world input of its own action record and the pulse of its own focus record. -/
def OnOwnNoise (ω : Ω) (t : ℝ≥0) : Prop :=
  (∀ s ≤ t, PhysicalMindState (E.bridge.finalStage.state s ω) ∧
    ((E.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val =
      E.bridge.finalStage.state s ω) ∧
  ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
    E.toNoise.noise.coeff.amp (s, ω) (E.bridge.finalStage.state s ω) =
      E.mind.amplitude (E.bridge.finalStage.state s ω,
        strictPastInput E.world.world s (E.bridge.finalStage.records ω false) ω,
        historyPulse (E.mind.pause true) (E.bridge.finalStage.records ω true) s)

/-- **02.12: inside the truncation, the run is on its own noise.** Almost surely, up to every time
within the horizon before which the state lies in the ball of the truncation radius and its world
input within the clamp, the run is the mind's run on its own noise. -/
theorem onOwnNoise_of_inside : ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
    (∀ s ≤ t, ‖E.bridge.finalStage.state s ω‖ ≤ E.radius ∧
      ‖strictPastInput E.world.world s (E.bridge.finalStage.records ω false) ω‖ ≤
        E.inputBound) → E.OnOwnNoise ω t := by
  filter_upwards [E.bridge.run_is_state_on rfl, E.bridge.amp_own_at] with ω hrun hamp t ht hin
  have hag := hrun t ht (fun s _ hs ↦ hin s hs)
  refine ⟨hag, ?_⟩
  filter_upwards [hamp] with s hs hsI
  change E.bridge.finalStage.coeff.amp (s, ω) _ = _
  rw [hs hsI.1 (hin s hsI.2).1 (hin s hsI.2).2]
  refine extendedAmplitude_eq E.mind (hag s hsI.2).1 ?_ fun i ↦ ?_
  · exact E.world.nonnegative ω _ (pathRecord_chronological _ _ _ _ _ _) s s.coe_nonneg
  · change historyPulse _ _ _ i ∈ _
    unfold historyPulse
    split_ifs <;> simp

/-- **02.12, the truncation's exit closed on an event: the run on its own noise.** Let every state
of `B` lie strictly inside the ball of the truncation radius and every input of `V` within the
clamp. Almost surely, if up to a time within the horizon the run stays in `B` and its world input in
`V`, then up to that time the run is the mind's run on its own noise, and the state lies in the ball
and its world input within the clamp. -/
theorem onOwnNoise_of_run {B : Set (MindState (Fin N) n T Λ)} {V : Set (Fin N → ℝ)}
    (hB : ∀ x ∈ B, ‖x‖ < E.radius) (hV : ∀ u ∈ V, ‖u‖ ≤ E.inputBound) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
      (∀ s ≤ t, ((E.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val ∈ B ∧
        (E.toNoise.data.toPhysicalNoiseData.globalData ω).input s ∈ V) →
      E.OnOwnNoise ω t ∧ ∀ s ≤ t, ‖E.bridge.finalStage.state s ω‖ ≤ E.radius ∧
        ‖strictPastInput E.world.world s (E.bridge.finalStage.records ω false) ω‖ ≤
          E.inputBound := by
  filter_upwards [E.bridge.inside_of_run rfl hB hV, E.onOwnNoise_of_inside] with ω hin hown t ht hBV
  have h := hin t ht hBV
  exact ⟨hown t ht h, h⟩

end StateExperiment

/-! ### One run for every truncation: uniqueness up to the exit -/

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-- The same mind truncated at another radius and another clamp, with other allowances. -/
def retrunc (r : ℝ≥0) (hr : 0 < r) (U : ℝ≥0) (A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i) : StateMindData Ω N n T Λ J :=
  { M with radius := r, radius_pos := hr, inputBound := U, allow := A, allow_pos := hA }

variable {M}

/-- Inside the smaller ball, the pieces of two truncations read the same arguments where their
clamped input versions agree. -/
theorem pieceArgs_retrunc {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (θ : Ω → WithTop ℝ≥0) (h : Ω → ClockHistories N) (z : ℝ≥0 × Ω)
    (hin : clampBox U (predVersion (pieceInput M.world U θ h) z) =
      clampBox M.inputBound (predVersion (pieceInput M.world M.inputBound θ h) z))
    {x : MindState (Fin N) n T Λ} (hx : ‖x‖ ≤ M.radius) :
    (M.retrunc r hr U A hA).pieceArgs θ h z x = M.pieceArgs θ h z x := by
  simp only [pieceArgs, retrunc]
  rw [hin, clampBox_of_mem (mem_closedBall_zero_iff.mpr (hx.trans (by exact_mod_cast hMr))),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hx)]

/-- A piece's arguments on one sample read its switch and history only there. -/
theorem pieceArgs_congr {θ θ' : Ω → WithTop ℝ≥0} {h h' : Ω → ClockHistories N} {ω : Ω}
    (hθ : θ ω = θ' ω) (hh : h ω = h' ω) (s : ℝ≥0) (x : MindState (Fin N) n T Λ) :
    M.pieceArgs θ h (s, ω) x = M.pieceArgs θ' h' (s, ω) x := by
  have hu : ∀ s' ≤ s, pieceInput M.world M.inputBound θ h s' ω =
      pieceInput M.world M.inputBound θ' h' s' ω := fun s' _ ↦ by simp only [pieceInput, hθ, hh]
  have hq : ∀ s' ≤ s, piecePulse (M.pause true) θ h s' ω = piecePulse (M.pause true) θ' h' s' ω :=
    fun s' _ ↦ by simp only [piecePulse, hθ, hh]
  simp only [pieceArgs, predVersion_congr hu le_rfl, predVersion_congr hq le_rfl]

variable (M)

/-- Where two processes agree up to `σ`, a slot of their records that is full at or before `σ` in
either is the same slot in both. -/
theorem slot_eq_of_agree {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω) {ω : Ω}
    {σ : WithTop ℝ≥0} (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X' t ω = X t ω) (c : Bool) (j : ℕ)
    (h : (SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ∧
        slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ≤ σ) ∨
      (SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j) ∧
        slotTime ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j) ≤ σ) ∨
      (¬ SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j) ∧
        ¬ SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j))) :
    (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j =
      (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j := by
  rcases h with ⟨hf, ht⟩ | ⟨hf, ht⟩ | ⟨hf, hf'⟩
  · exact M.records_transfer hX hX' hag c j hf ht
  · exact (M.records_transfer hX' hX (fun t ht ↦ (hag t ht).symm) c j hf ht).symm
  · have e1 : (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j =
        emptyActionSlot (Fin N) := (pathRecord_chronological M.reads M.pause M.pause_pos
          M.horizon.property (processPath hX' M.horizon ω) c).2.2.2 j (not_not.mp hf')
    have e2 : (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j =
        emptyActionSlot (Fin N) := (pathRecord_chronological M.reads M.pause M.pause_pos
          M.horizon.property (processPath hX M.horizon ω) c).2.2.2 j (not_not.mp hf)
    rw [e1, e2]

/-- Where two processes agree up to `σ`, their records censored at any time up to `σ` agree. -/
theorem censor_eq_of_agree {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω) {ω : Ω}
    {σ θ : WithTop ℝ≥0} (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X' t ω = X t ω) (hθ : θ ≤ σ)
    (c : Bool) :
    censorHistory θ (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c) =
      censorHistory θ (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c) := by
  classical
  refine Subtype.ext (funext fun j ↦ ?_)
  rw [censorHistory_val, censorHistory_val]
  set p := (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c).val j
  set p' := (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω c).val j
  by_cases heq : p' = p
  · rw [heq]
  · have hn1 : ¬ (SlotFull p ∧ slotTime p ≤ θ) := fun h ↦
      heq (M.slot_eq_of_agree hX hX' hag c j (Or.inl ⟨h.1, h.2.trans hθ⟩))
    have hn2 : ¬ (SlotFull p' ∧ slotTime p' ≤ θ) := fun h ↦
      heq (M.slot_eq_of_agree hX hX' hag c j (Or.inr (Or.inl ⟨h.1, h.2.trans hθ⟩)))
    have hcens : ∀ q : ActionSlot (Fin N), (¬ SlotFull q → q = emptyActionSlot (Fin N)) →
        ¬ (SlotFull q ∧ slotTime q ≤ θ) →
        (if slotTime q ≤ θ then q else emptyActionSlot (Fin N)) = emptyActionSlot (Fin N) := by
      intro q hq hn
      split_ifs with hle
      · by_cases hf : SlotFull q
        · exact absurd ⟨hf, hle⟩ hn
        · exact hq hf
      · rfl
    rw [hcens p (fun hf ↦ (pathRecord_chronological _ _ _ _ _ _).2.2.2 j (not_not.mp hf)) hn1,
      hcens p' (fun hf ↦ (pathRecord_chronological _ _ _ _ _ _).2.2.2 j (not_not.mp hf)) hn2]

open Classical in
/-- Where two processes agree up to `σ`, the first full slot of their records not in a history
`h` is the same when it is at or before `σ`, and after `σ` for both otherwise. -/
theorem firstNew_of_agree {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω) {ω : Ω}
    {σ : WithTop ℝ≥0} (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X' t ω = X t ω)
    (h : ClockHistories N) :
    (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h ≤ σ →
      firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω) h =
        firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h) ∧
    (σ < firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h →
      σ < firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω) h) := by
  set g : Bool × ℕ → WithTop ℝ≥0 := fun cj ↦
    if SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2) ∧
      ¬ SlotFull ((h cj.1).val.val cj.2)
    then slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2) else ⊤
  set g' : Bool × ℕ → WithTop ℝ≥0 := fun cj ↦
    if SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2) ∧
      ¬ SlotFull ((h cj.1).val.val cj.2)
    then slotTime ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2) else ⊤
  have hF : firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h =
      (Finset.univ ×ˢ Finset.range M.cap).inf g := rfl
  have hF' : firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX' M.horizon ω) h =
      (Finset.univ ×ˢ Finset.range M.cap).inf g' := rfl
  -- a slot is the same in both unless both are full after σ, or one full after σ and one empty
  have hcj : ∀ cj, (g cj ≤ σ ∨ g' cj ≤ σ) → g' cj = g cj := by
    intro cj hle
    by_cases heq : (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2 =
        (procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2
    · simp only [g, g', heq]
    · exfalso
      have h1 : SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2) →
          ¬ slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2) ≤ σ :=
        fun hf ht ↦ heq (M.slot_eq_of_agree hX hX' hag cj.1 cj.2 (Or.inl ⟨hf, ht⟩))
      have h2 : SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2) →
          ¬ slotTime ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2) ≤ σ :=
        fun hf ht ↦ heq (M.slot_eq_of_agree hX hX' hag cj.1 cj.2 (Or.inr (Or.inl ⟨hf, ht⟩)))
      have h3 : ¬ SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2) →
          ¬ SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2) →
            False :=
        fun hf hf' ↦ heq (M.slot_eq_of_agree hX hX' hag cj.1 cj.2 (Or.inr (Or.inr ⟨hf, hf'⟩)))
      have hσ : σ ≠ ⊤ := by
        intro hσ
        by_cases hf :
            SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω cj.1).val cj.2)
        · exact h1 hf (hσ ▸ le_top)
        · by_cases hf' : SlotFull
              ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω cj.1).val cj.2)
          · exact h2 hf' (hσ ▸ le_top)
          · exact h3 hf hf'
      have hgt : ∀ (p : ActionSlot (Fin N)), (SlotFull p → ¬ slotTime p ≤ σ) →
          σ < (if SlotFull p ∧ ¬ SlotFull ((h cj.1).val.val cj.2) then slotTime p else ⊤) := by
        intro p hp
        split_ifs with hc
        · exact not_le.mp (hp hc.1)
        · exact lt_top_iff_ne_top.mpr hσ
      rcases hle with hle | hle
      · exact absurd hle (not_le.mpr (hgt _ h1))
      · exact absurd hle (not_le.mpr (hgt _ h2))
  have hne : (Finset.univ ×ˢ Finset.range M.cap).Nonempty := ⟨(false, 0), by simp [cap]⟩
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hF, hF']
    rw [hF] at hle
    obtain ⟨cj, hcjmem, hcjeq⟩ := Finset.exists_mem_eq_inf _ hne g
    refine le_antisymm ?_ (Finset.le_inf fun cj' hcj' ↦ ?_)
    · rw [hcjeq, ← hcj cj (Or.inl (hcjeq ▸ hle))]
      exact Finset.inf_le hcjmem
    · by_cases h' : g' cj' ≤ σ
      · rw [hcj cj' (Or.inr h')]
        exact Finset.inf_le hcj'
      · exact hle.trans (not_le.mp h').le
  · rw [hF] at hlt
    rw [hF', Finset.lt_inf_iff (lt_of_lt_of_le hlt le_top)]
    intro cj hcjmem
    by_contra hle
    have h1 := hcj cj (Or.inr (not_lt.mp hle))
    exact absurd ((Finset.inf_le hcjmem).trans (h1 ▸ not_lt.mp hle)) (not_le.mpr hlt)

variable {M}

/-- Two truncations' stages agree up to `σ`: every switch of the first at or before `σ` is a switch
of the second at the same time with the same accepted records, and every switch of the first after
`σ` is after `σ` in the second too. -/
def StagesAgree (M M' : StateMindData Ω N n T Λ J) (k : ℕ) (ω : Ω) (σ : WithTop ℝ≥0) : Prop :=
  ∀ j ≤ k, ((M.stage j).time ω ≤ σ → (M'.stage j).time ω = (M.stage j).time ω ∧
      (M'.stage j).hist ω = (M.stage j).hist ω) ∧
    (σ < (M.stage j).time ω → σ < (M'.stage j).time ω)

/-- Coefficients of two staged runs agree through a diagonal whenever their
pieces agree through that map on each interval selected by the shared past.
This is the stage induction used by the identity-map retruncation theorem. -/
theorem stage_coeff_map (M' : StateMindData Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (k : ℕ) {ω : Ω} {σ : WithTop ℝ≥0}
    (hag : StagesAgree M M' k ω σ) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ σ) (hs1 : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω)
    (x : MindState (Fin N) n T Λ)
    (hpiece : ∀ j ≤ k, (M.stage j).time ω < (s : WithTop ℝ≥0) →
      (s : WithTop ℝ≥0) ≤ (M.stage (j + 1)).time ω →
      M'.driftMap (M'.pieceArgs (M.stage j).time (M.stage j).hist (s, ω) (diagonalMap a x)) =
          diagonalMap a (M.driftMap (M.pieceArgs (M.stage j).time (M.stage j).hist (s, ω) x)) ∧
        M'.amp (M'.pieceArgs (M.stage j).time (M.stage j).hist (s, ω) (diagonalMap a x)) =
          diagonalRows a (M.amp (M.pieceArgs (M.stage j).time (M.stage j).hist (s, ω) x))) :
    (M'.stage k).coeff.drift (s, ω) (diagonalMap a x) =
        diagonalMap a ((M.stage k).coeff.drift (s, ω) x) ∧
      (M'.stage k).coeff.amp (s, ω) (diagonalMap a x) =
        diagonalRows a ((M.stage k).coeff.amp (s, ω) x) := by
  induction k with
  | zero =>
    have h0 : (M.stage 0).time ω < (s : WithTop ℝ≥0) := by
      change ((0 : ℝ≥0) : WithTop ℝ≥0) < s
      exact WithTop.coe_lt_coe.mpr hs0
    exact hpiece 0 le_rfl h0 hs1
  | succ k ih =>
    have hagk : StagesAgree M M' k ω σ := fun j hj ↦ hag j (hj.trans k.le_succ)
    obtain ⟨hle1, hlt1⟩ := hag (k + 1) le_rfl
    by_cases hle : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω
    · have hle' : (s : WithTop ℝ≥0) ≤ (M'.stage (k + 1)).time ω := by
        by_cases hθ : (M.stage (k + 1)).time ω ≤ σ
        · rw [(hle1 hθ).1]; exact hle
        · exact hs.trans (hlt1 (not_le.mp hθ)).le
      obtain ⟨h1, h2⟩ := (M.stage k).next_coeff_of_le hle x
      obtain ⟨h1', h2'⟩ := (M'.stage k).next_coeff_of_le hle' (diagonalMap a x)
      change (M'.stage k).next.coeff.drift _ _ = diagonalMap a ((M.stage k).next.coeff.drift _ _) ∧
        (M'.stage k).next.coeff.amp _ _ = diagonalRows a ((M.stage k).next.coeff.amp _ _)
      rw [h1, h2, h1', h2']
      exact ih hagk hle (fun j hj ↦ hpiece j (hj.trans k.le_succ))
    · have hlt : (M.stage (k + 1)).time ω < (s : WithTop ℝ≥0) := not_le.mp hle
      obtain ⟨hθ, hh⟩ := hle1 (hlt.le.trans hs)
      have hlt' : (M'.stage (k + 1)).time ω < (s : WithTop ℝ≥0) := by rw [hθ]; exact hlt
      rw [stage_coeff_piece (k + 1) hlt, stage_coeff_piece (M := M') (k + 1) hlt',
        stage_amp_piece (k + 1) hlt, stage_amp_piece (M := M') (k + 1) hlt',
        pieceArgs_congr (M := M') hθ hh]
      exact hpiece (k + 1) le_rfl hlt hs1

/-- Where the stages agree up to `σ`, inside the smaller ball the two truncations' coefficients
agree at every positive time up to `σ` and the next switch, provided the clamped input versions of
the piece read there agree. -/
theorem stage_coeff_retrunc {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) (k : ℕ) {ω : Ω} {σ : WithTop ℝ≥0}
    (hag : StagesAgree M (M.retrunc r hr U A hA) k ω σ) {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ σ) (hs1 : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω)
    (hin : ∀ j ≤ k, (M.stage j).time ω < (s : WithTop ℝ≥0) →
      (s : WithTop ℝ≥0) ≤ (M.stage (j + 1)).time ω →
      clampBox U (predVersion (pieceInput M.world U (M.stage j).time (M.stage j).hist) (s, ω)) =
        clampBox M.inputBound
          (predVersion (pieceInput M.world M.inputBound (M.stage j).time (M.stage j).hist) (s, ω)))
    {x : MindState (Fin N) n T Λ} (hx : ‖x‖ ≤ M.radius) :
    ((M.retrunc r hr U A hA).stage k).coeff.drift (s, ω) x = (M.stage k).coeff.drift (s, ω) x ∧
      ((M.retrunc r hr U A hA).stage k).coeff.amp (s, ω) x = (M.stage k).coeff.amp (s, ω) x := by
  have h := stage_coeff_map (M := M) (M.retrunc r hr U A hA) (fun _ ↦ 1) k hag hs0 hs hs1 x
    (fun j hj ht hn ↦ by
      simp only [diagonalMap_one, diagonalRows_one]
      rw [pieceArgs_retrunc hMr _ _ _ (hin j hj ht hn) hx]
      exact ⟨rfl, rfl⟩)
  simpa only [diagonalMap_one, diagonalRows_one] using h

/-- Almost surely each stage's state is the final state up to the stage's next switch. -/
theorem stage_state_final (M : StateMindData Ω N n T Λ J) :
    ∀ᵐ ω ∂M.μ, ∀ (k : ℕ) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω →
      (M.stage k).state t ω = M.finalStage.state t ω := by
  filter_upwards [M.ae_agree] with ω hag k t ht
  by_cases hk : k + 1 ≤ M.stages
  · exact (stage_state_eq hag hk t ht).symm
  · have htop : ∀ m, M.stages ≤ m → (M.stage m).time ω = ⊤ := fun m hm ↦
      top_le_iff.mp ((finalStage_time hag).symm.le.trans (M.stage_time_mono hm ω))
    have hge : ∀ m, M.stages ≤ m → (M.stage m).state t ω = M.finalStage.state t ω := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        rw [hag m t (by rw [htop (m + 1) (by omega)]; exact le_top), ih]
    exact hge k (by omega)

/-- One stage of two experiments on the same ground agrees through a diagonal
up to a predictable exit when its coefficients do there. The image solution is
derived by commuting the stochastic integrals and the reflection with the map. -/
theorem stage_state_agree_on_map (M' : StateMindData Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ha : ∀ i, a i ≠ 0)
    (hμ : M'.μ = M.μ) (hfil : M'.filtration = M.filtration)
    (hsources : M'.sources = M.sources) (hH : M'.horizon = M.horizon)
    (hranges : M'.ranges = M.ranges)
    (hstart : (fun ω ↦ (M'.start ω).val) = fun ω ↦ diagonalMap a (M.start ω).val)
    (hR : ∀ (p : ℝ≥0 → MindState (Fin N) n T Λ), Continuous p → ∀ t,
      reflectPath M.ranges.pathReflection M.horizon (fun s ↦ diagonalMap a (p s)) t =
        diagonalMap a (reflectPath M.ranges.pathReflection M.horizon p t))
    (k : ℕ) (ς : Ω → WithTop ℝ≥0)
    (hS : MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet ς))
    (hcoeff : ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s →
      (s : WithTop ℝ≥0) ≤ ς ω →
      (M'.stage k).coeff.drift (s, ω) (diagonalMap a ((M.stage k).state s ω)) =
          diagonalMap a ((M.stage k).coeff.drift (s, ω) ((M.stage k).state s ω)) ∧
        (M'.stage k).coeff.amp (s, ω) (diagonalMap a ((M.stage k).state s ω)) =
          diagonalRows a ((M.stage k).coeff.amp (s, ω) ((M.stage k).state s ω))) :
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ς ω →
      (M'.stage k).state t ω = diagonalMap a ((M.stage k).state t ω) := by
  let := M.probability
  let C : ItoFiltration.LocalCoeff M.filtration (CoordinateIndex (Fin N) n T Λ) J :=
    hfil ▸ (M'.stage k).coeff
  have hsol : C.IsSolution (μ := M.μ) (T := M.horizon) M.sources M.ranges.pathReflection
      (fun ω ↦ diagonalMap a (M.start ω).val) (M'.stage k).state := by
    apply (ItoFiltration.LocalCoeff.cast_isSolution hfil _ _ _ _).mpr
    simpa only [hμ, hsources, hH, hranges, hstart] using (M'.stage k).sol
  have hmap := (M.stage k).coeff.isSolution_diagonal_of_commutes M.brownian a ha
    M.ranges.pathReflection hR (M.stage k).sol
  have h := ((M.stage k).coeff.diagonal a).eq_of_agree_on M.brownian
    M.ranges.pathReflection hS C hmap hsol (by
      filter_upwards [hcoeff] with ω hω
      filter_upwards [hω] with s hs hs0 hsς
      obtain ⟨hd, ha'⟩ := hs hs0 hsς
      have hinv : diagonalMap (fun i ↦ (a i)⁻¹)
          (diagonalMap a ((M.stage k).state s ω)) = (M.stage k).state s ω := by
        ext i
        simp [ha]
      simpa only [C, ItoFiltration.LocalCoeff.cast_drift, ItoFiltration.LocalCoeff.cast_amp,
        ItoFiltration.LocalCoeff.diagonal, hinv] using And.intro hd.symm ha'.symm)
  filter_upwards [h] with ω hω t ht
  exact (hω t ht).symm

/-- Two staged runs on one ground agree through an invertible diagonal up
to a predictable exit. Native tests and orders, the reflection, and each
stage's coefficients are compared through the map. The original retruncation
theorem below is the identity-map case. -/
theorem state_agree_until_map (M' : StateMindData Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ha : ∀ i, a i ≠ 0)
    (hμ : M'.μ = M.μ) (hfil : M'.filtration = M.filtration)
    (hsources : M'.sources = M.sources) (hH : M'.horizon = M.horizon)
    (hpause : M'.pause = M.pause) (hranges : M'.ranges = M.ranges)
    (hstart : (fun ω ↦ (M'.start ω).val) = fun ω ↦ diagonalMap a (M.start ω).val)
    (hR : ∀ (p : ℝ≥0 → MindState (Fin N) n T Λ), Continuous p → ∀ t,
      reflectPath M.ranges.pathReflection M.horizon (fun s ↦ diagonalMap a (p s)) t =
        diagonalMap a (reflectPath M.ranges.pathReflection M.horizon p t))
    (hg : ∀ c x i, 0 ≤ M.reads.guards c (physicalRetract x) i ↔
      0 ≤ M'.reads.guards c (physicalRetract (diagonalMap a x)) i)
    (hv : ∀ c x i j,
      M.reads.scores c (physicalRetract x) i ≤ M.reads.scores c (physicalRetract x) j ↔
      M'.reads.scores c (physicalRetract (diagonalMap a x)) i ≤
        M'.reads.scores c (physicalRetract (diagonalMap a x)) j)
    (ς : Ω → WithTop ℝ≥0)
    (hS : MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet ς))
    (hcoeff : ∀ k, (∀ᵐ ω ∂M.μ, StagesAgree M M' k ω (ς ω)) →
      ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s →
        (s : WithTop ℝ≥0) ≤ min (ς ω) ((M.stage (k + 1)).time ω) →
        (M'.stage k).coeff.drift (s, ω) (diagonalMap a ((M.stage k).state s ω)) =
            diagonalMap a ((M.stage k).coeff.drift (s, ω) ((M.stage k).state s ω)) ∧
          (M'.stage k).coeff.amp (s, ω) (diagonalMap a ((M.stage k).state s ω)) =
            diagonalRows a ((M.stage k).coeff.amp (s, ω) ((M.stage k).state s ω))) :
    ∀ᵐ ω ∂M.μ, (∀ k, StagesAgree M M' k ω (ς ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ς ω →
        M'.finalStage.state t ω = diagonalMap a (M.finalStage.state t ω) := by
  let F := diagonalEquiv a ha
  have hcap : M'.cap = M.cap := by simp only [cap, hH, hpause]
  have hstages : M'.stages = M.stages := by simp only [stages, hcap]
  have hrec {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
      (hX : ∀ ω, Continuous fun t ↦ X t ω) (ω : Ω) :
      procRecords M'.reads M'.pause M'.pause_pos hX M'.horizon ω =
        procRecords M.reads M.pause M.pause_pos
          (fun ω ↦ F.symm.continuous.comp (hX ω)) M.horizon ω := by
    exact (procRecords_parameters M'.reads M.pause M.pause_pos M'.pause M'.pause_pos
      hpause hX M.horizon M'.horizon hH ω).trans
        (procRecords_equiv M.reads M.pause M.pause_pos M'.reads F hg hv hX M.horizon ω)
  have hfirst {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
      (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω)
      {ω : Ω} {σ : WithTop ℝ≥0}
      (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X' t ω = diagonalMap a (X t ω))
      (h : ClockHistories N) :
      (firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h ≤ σ →
        firstNew M.cap (procRecords M'.reads M'.pause M'.pause_pos hX' M'.horizon ω) h =
          firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h) ∧
      (σ < firstNew M.cap (procRecords M.reads M.pause M.pause_pos hX M.horizon ω) h →
        σ < firstNew M.cap (procRecords M'.reads M'.pause M'.pause_pos hX' M'.horizon ω) h) := by
    rw [hrec hX' ω]
    apply M.firstNew_of_agree hX (fun ω ↦ F.symm.continuous.comp (hX' ω))
    intro t ht
    change F.symm (X' t ω) = X t ω
    rw [hag t ht]
    exact F.symm_apply_apply (X t ω)
  have hcensor {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
      (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω)
      {ω : Ω} {σ θ : WithTop ℝ≥0}
      (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → X' t ω = diagonalMap a (X t ω))
      (hθ : θ ≤ σ) (c : Bool) :
      censorHistory θ (procRecord M'.reads M'.pause M'.pause_pos hX' M'.horizon ω c) =
        censorHistory θ (procRecord M.reads M.pause M.pause_pos hX M.horizon ω c) := by
    have hr := congrArg (fun h : ClockHistories N ↦ (h c).val) (hrec hX' ω)
    change procRecord M'.reads M'.pause M'.pause_pos hX' M'.horizon ω c = _ at hr
    rw [hr]
    apply M.censor_eq_of_agree hX (fun ω ↦ F.symm.continuous.comp (hX' ω)) _ hθ c
    intro t ht
    change F.symm (X' t ω) = X t ω
    rw [hag t ht]
    exact F.symm_apply_apply (X t ω)
  -- the states of one stage agree up to the exit and the next switch
  have hstep : ∀ k, (∀ᵐ ω ∂M.μ, StagesAgree M M' k ω (ς ω)) →
      ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ min (ς ω) ((M.stage (k + 1)).time ω) →
        (M'.stage k).state t ω = diagonalMap a ((M.stage k).state t ω) := by
    intro k hk
    have hρ : MeasurableSet[M.filtration.predictable]
        (ItoFiltration.stopSet fun ω ↦ min (ς ω) ((M.stage (k + 1)).time ω)) := by
      have he : ItoFiltration.stopSet (fun ω ↦ min (ς ω) ((M.stage (k + 1)).time ω)) =
          ItoFiltration.stopSet ς ∩ ItoFiltration.stopSet (M.stage k).nextTime := by
        ext z
        change (z.1 : WithTop ℝ≥0) ≤ min (ς z.2) ((M.stage k).nextTime z.2) ↔
          (z.1 : WithTop ℝ≥0) ≤ ς z.2 ∧ (z.1 : WithTop ℝ≥0) ≤ (M.stage k).nextTime z.2
        exact le_min_iff
      rw [he]
      exact hS.inter (ItoFiltration.measurableSet_stopSet (M.stage k).nextTime_stop)
    exact stage_state_agree_on_map M' a ha hμ hfil hsources hH hranges hstart hR k
      (fun ω ↦ min (ς ω) ((M.stage (k + 1)).time ω)) hρ (hcoeff k hk)
  -- so the next switch agrees
  have hnext : ∀ k, (∀ᵐ ω ∂M.μ, StagesAgree M M' k ω (ς ω)) →
      ∀ᵐ ω ∂M.μ, StagesAgree M M' (k + 1) ω (ς ω) := by
    intro k hk
    filter_upwards [hk, hstep k hk] with ω hA hst j hj
    rcases Nat.lt_or_eq_of_le hj with hjk | rfl
    · exact hA j (Nat.lt_succ_iff.mp hjk)
    set θ := (M.stage k).time ω
    set F := firstNew M.cap (procRecords M.reads M.pause M.pause_pos (M.stage k).cont M.horizon ω)
      ((M.stage k).hist ω)
    have hθ1 : (M.stage (k + 1)).time ω = max θ F := rfl
    have hθ1' : (M'.stage (k + 1)).time ω = max ((M'.stage k).time ω)
        (firstNew M.cap (procRecords M'.reads M'.pause M'.pause_pos (M'.stage k).cont M'.horizon ω)
          ((M'.stage k).hist ω)) := by simp only [stage, Stage.next, Stage.nextTime, stepTime, hcap]
    obtain ⟨hAk1, hAk2⟩ := hA k le_rfl
    by_cases hcase : max θ F ≤ ς ω
    · obtain ⟨hθ', hh'⟩ := hAk1 ((le_max_left _ _).trans hcase)
      have hagk : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ max θ F →
          (M'.stage k).state t ω = diagonalMap a ((M.stage k).state t ω) := fun t ht ↦
        hst t (le_min (ht.trans hcase) (hθ1 ▸ ht))
      have hF := (hfirst (M.stage k).cont (M'.stage k).cont hagk
        ((M.stage k).hist ω)).1 (le_max_right _ _)
      have heq : (M'.stage (k + 1)).time ω = (M.stage (k + 1)).time ω := by
        rw [hθ1', hθ1, hθ', hh', hF]
      refine ⟨fun _ ↦ ⟨heq, ?_⟩, fun hlt ↦ absurd (hθ1 ▸ hcase) (not_le.mpr hlt)⟩
      funext c
      refine Subtype.ext ?_
      change censorHistory ((M'.stage (k + 1)).time ω)
          (procRecord M'.reads M'.pause M'.pause_pos (M'.stage k).cont M'.horizon ω c) =
        censorHistory ((M.stage (k + 1)).time ω)
          (procRecord M.reads M.pause M.pause_pos (M.stage k).cont M.horizon ω c)
      rw [heq]
      exact hcensor (M.stage k).cont (M'.stage k).cont hagk (hθ1 ▸ le_rfl) c
    · have hlt : ς ω < max θ F := not_le.mp hcase
      refine ⟨fun hle ↦ absurd hle (not_le.mpr (hθ1 ▸ hlt)), fun _ ↦ ?_⟩
      rw [hθ1']
      by_cases hθτ : ς ω < θ
      · exact (hAk2 hθτ).trans_le (le_max_left _ _)
      · obtain ⟨hθ', hh'⟩ := hAk1 (not_lt.mp hθτ)
        have hFτ : ς ω < F := by
          rcases lt_max_iff.mp hlt with h | h
          · exact absurd h hθτ
          · exact h
        have hagk : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ς ω →
            (M'.stage k).state t ω = diagonalMap a ((M.stage k).state t ω) := fun t ht ↦
          hst t (le_min ht (ht.trans (hθ1 ▸ hlt.le)))
        have hF := (hfirst (M.stage k).cont (M'.stage k).cont hagk
          ((M.stage k).hist ω)).2 hFτ
        rw [hh']
        exact hF.trans_le (le_max_right _ _)
  have hall : ∀ k, ∀ᵐ ω ∂M.μ, StagesAgree M M' k ω (ς ω) := by
    intro k
    induction k with
    | zero =>
      refine Eventually.of_forall fun ω j hj ↦ ?_
      rw [Nat.le_zero.mp hj]
      exact ⟨fun _ ↦ ⟨rfl, rfl⟩, id⟩
    | succ k ih => exact hnext k ih
  filter_upwards [ae_all_iff.mpr hall, hstep M.stages (hall M.stages), M.ae_agree]
    with ω hA hω hag
  refine ⟨hA, fun t ht ↦ ?_⟩
  have htop : (M.stage (M.stages + 1)).time ω = ⊤ :=
    top_le_iff.mp ((finalStage_time hag).symm.le.trans (M.stage_time_mono (Nat.le_succ _) ω))
  change (M'.stage M'.stages).state t ω = diagonalMap a ((M.stage M.stages).state t ω)
  rw [hstages]
  exact hω t (le_min ht (htop ▸ le_top))

/-- The common validity time of two state clamps: the original state's exit
from its box and the exit of its image from the second box. Both are stopping
times of the original experiment. -/
def imageExit (M M' : StateMindData Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (exitTime M.finalStage.state M.radius ω)
    (exitTime (fun t ω ↦ diagonalMap a (M.finalStage.state t ω)) M'.radius ω)

/-- Two state clamps with the same input clamp agree through a diagonal up
to the original state's exit from either its own box or the inverse image of
the second box. The coefficients and native rules are compared at all real
arguments; their stage comparison is derived, not assumed. -/
theorem state_box_map (M' : StateMindData Ω N n T Λ J)
    (a : CoordinateIndex (Fin N) n T Λ → ℝ) (ha : ∀ i, a i ≠ 0)
    (hμ : M'.μ = M.μ) (hfil : M'.filtration = M.filtration)
    (hsources : M'.sources = M.sources) (hH : M'.horizon = M.horizon)
    (hpause : M'.pause = M.pause) (hranges : M'.ranges = M.ranges)
    (hworld : M'.world = M.world) (hclamp : M'.inputBound = M.inputBound)
    (hstart : (fun ω ↦ (M'.start ω).val) = fun ω ↦ diagonalMap a (M.start ω).val)
    (hR : ∀ (p : ℝ≥0 → MindState (Fin N) n T Λ), Continuous p → ∀ t,
      reflectPath M.ranges.pathReflection M.horizon (fun s ↦ diagonalMap a (p s)) t =
        diagonalMap a (reflectPath M.ranges.pathReflection M.horizon p t))
    (hg : ∀ c x i, 0 ≤ M.reads.guards c (physicalRetract x) i ↔
      0 ≤ M'.reads.guards c (physicalRetract (diagonalMap a x)) i)
    (hv : ∀ c x i j,
      M.reads.scores c (physicalRetract x) i ≤ M.reads.scores c (physicalRetract x) j ↔
      M'.reads.scores c (physicalRetract (diagonalMap a x)) i ≤
        M'.reads.scores c (physicalRetract (diagonalMap a x)) j)
    (hb : ∀ u q x, M'.driftMap (u, q, diagonalMap a x) = diagonalMap a (M.driftMap (u, q, x)))
    (hamp : ∀ u q x, M'.amp (u, q, diagonalMap a x) = diagonalRows a (M.amp (u, q, x))) :
    ∀ᵐ ω ∂M.μ, (∀ k, StagesAgree M M' k ω (imageExit M M' a ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ imageExit M M' a ω →
        M'.finalStage.state t ω = diagonalMap a (M.finalStage.state t ω) := by
  have hcont : ∀ ω, Continuous fun t ↦ diagonalMap a (M.finalStage.state t ω) :=
    fun ω ↦ (diagonalMap a).continuous.comp (M.finalStage.cont ω)
  have hadapt : StronglyAdapted M.filtration
      (fun t ω ↦ diagonalMap a (M.finalStage.state t ω)) :=
    fun t ↦ (diagonalMap a).continuous.comp_stronglyMeasurable (M.finalStage.adapted t)
  have hτ : IsStoppingTime M.filtration (imageExit M M' a) :=
    (isStoppingTime_exitTime M.finalStage.adapted M.finalStage.cont M.radius).min
      (isStoppingTime_exitTime hadapt hcont M'.radius)
  apply state_agree_until_map M' a ha hμ hfil hsources hH hpause hranges hstart hR hg hv
    (imageExit M M' a) (ItoFiltration.measurableSet_stopSet hτ)
  intro k hk
  filter_upwards [hk, M.stage_state_final] with ω hag hf
  refine Eventually.of_forall fun s hs0 hs ↦ ?_
  have hsτ := hs.trans (min_le_left _ _)
  have hsnext := hs.trans (min_le_right _ _)
  have hx : ‖(M.stage k).state s ω‖ ≤ M.radius := by
    rw [hf k s hsnext]
    exact norm_le_of_le_exitTime (M.finalStage.cont ω) hs0 (hsτ.trans (min_le_left _ _))
  have hy : ‖diagonalMap a ((M.stage k).state s ω)‖ ≤ M'.radius := by
    rw [hf k s hsnext]
    exact norm_le_of_le_exitTime (hcont ω) hs0 (hsτ.trans (min_le_right _ _))
  apply stage_coeff_map M' a k hag hs0 hsτ hsnext ((M.stage k).state s ω)
  intro j _ _ _
  simp only [pieceArgs, hworld, hpause, hclamp,
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hx),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hy)]
  exact ⟨hb _ _ _, hamp _ _ _⟩

/-- **02.12: two truncations agree up to a predictable exit.** For the same mind truncated again
(another radius, clamp and allowances), let `[0, ς]` be predictable and suppose that, wherever the
stages agree up to `ς`, the two truncations' coefficients of each stage agree along the first's
state at almost every positive time up to `ς` and that stage's next switch. Then almost surely the
stages agree up to `ς` and the two final states agree at every time up to `ς`: stage by stage, the
states agree up to `ς` and the next switch (`eq_of_agree_on`), so the next switches agree. -/
theorem state_agree_until {r U : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (ς : Ω → WithTop ℝ≥0) (hS : MeasurableSet[M.filtration.predictable] (ItoFiltration.stopSet ς))
    (hcoeff : ∀ k, (∀ᵐ ω ∂M.μ, StagesAgree M (M.retrunc r hr U A hA) k ω (ς ω)) →
      ∀ᵐ ω ∂M.μ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s →
        (s : WithTop ℝ≥0) ≤ min (ς ω) ((M.stage (k + 1)).time ω) →
        ((M.retrunc r hr U A hA).stage k).coeff.drift (s, ω) ((M.stage k).state s ω) =
            (M.stage k).coeff.drift (s, ω) ((M.stage k).state s ω) ∧
          ((M.retrunc r hr U A hA).stage k).coeff.amp (s, ω) ((M.stage k).state s ω) =
            (M.stage k).coeff.amp (s, ω) ((M.stage k).state s ω)) :
    ∀ᵐ ω ∂M.μ, (∀ k, StagesAgree M (M.retrunc r hr U A hA) k ω (ς ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ς ω →
        (M.retrunc r hr U A hA).finalStage.state t ω = M.finalStage.state t ω := by
  have h := state_agree_until_map (M := M) (M.retrunc r hr U A hA) (fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) rfl rfl rfl rfl rfl rfl
    (by simp only [diagonalMap_one]; rfl)
    (fun _ _ _ ↦ by simp only [diagonalMap_one])
    (fun _ _ _ ↦ by simp only [diagonalMap_one]; rfl)
    (fun _ _ _ _ ↦ by simp only [diagonalMap_one]; rfl) ς hS
    (fun k hk ↦ by simpa only [diagonalMap_one, diagonalRows_one] using hcoeff k hk)
  simpa only [diagonalMap_one] using h

/-- **02.12: one state for every truncation radius, up to the exit.** For the same mind truncated
at a radius `r` no smaller, with the same clamp and any allowances, almost surely the two final
states agree at every time up to the first time the first reaches its radius (a stopping time): the
stages agree switch by switch, the coefficients agree inside the smaller ball, and the solutions
agree up to that time (`state_agree_until`). -/
theorem state_retrunc {r : ℝ≥0} {hr : 0 < r}
    {A : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ} {hA : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < A a i}
    (hMr : M.radius ≤ r) :
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime M.finalStage.state M.radius ω →
      (M.retrunc r hr M.inputBound A hA).finalStage.state t ω = M.finalStage.state t ω := by
  have hτ : IsStoppingTime M.filtration (exitTime M.finalStage.state M.radius) :=
    isStoppingTime_exitTime M.finalStage.adapted M.finalStage.cont M.radius
  have h := state_agree_until (hr := hr) (U := M.inputBound) (A := A) (hA := hA)
    (exitTime M.finalStage.state M.radius) (ItoFiltration.measurableSet_stopSet hτ) fun k hk ↦ by
      filter_upwards [hk, M.stage_state_final] with ω hA hf
      refine Eventually.of_forall fun s hs0 hs ↦ ?_
      have hx : ‖(M.stage k).state s ω‖ ≤ M.radius := by
        rw [hf k s (hs.trans (min_le_right _ _))]
        exact norm_le_of_le_exitTime (M.finalStage.cont ω) hs0 (hs.trans (min_le_left _ _))
      exact stage_coeff_retrunc hMr k hA hs0 (hs.trans (min_le_left _ _))
        (hs.trans (min_le_right _ _)) (fun _ _ _ _ ↦ rfl) hx
  filter_upwards [h] with ω hω
  exact hω.2

end StateMindData


namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- **02.12: the draws on which the run is on its own noise while it stays in `B` with its input in
`V`**: up to every time within the horizon before which the run stays in `B` and its world input in
`V`, the run is the mind's run on its own noise. -/
def OwnDraws (B : Set (MindState (Fin N) n T Λ)) (V : Set (Fin N → ℝ)) : Set Ω :=
  {ω | ∀ t ≤ E.horizon,
    (∀ s ≤ t, ((E.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val ∈ B ∧
      (E.toNoise.data.toPhysicalNoiseData.globalData ω).input s ∈ V) → E.OnOwnNoise ω t}

/-- The same experiment truncated at another radius, with the loading bounds and allowances read
through it. -/
def withRadius (r : ℝ≥0) (hr : 0 < r) (allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i)
    (bound : CoordinateIndex (Fin N) n T Λ → ℝ) (bound_pos : ∀ c, 0 < bound c)
    (amp_bound : ∀ c, ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ r → ‖z.2.1‖ ≤ E.inputBound →
      ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ bound c ^ 2) : StateExperiment Ω N n T Λ J :=
  { E with
    radius := r
    radius_pos := hr
    allow := allow
    allow_pos := allow_pos
    bound := bound
    bound_pos := bound_pos
    amp_bound := amp_bound }

theorem withRadius_bridge (r : ℝ≥0) (hr : 0 < r)
    (allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i)
    (bound : CoordinateIndex (Fin N) n T Λ → ℝ) (bound_pos : ∀ c, 0 < bound c)
    (amp_bound : ∀ c, ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ r → ‖z.2.1‖ ≤ E.inputBound →
      ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ bound c ^ 2) :
    (E.withRadius r hr allow allow_pos bound bound_pos amp_bound).bridge =
      E.bridge.retrunc r hr E.inputBound allow allow_pos := rfl

/-- **02.12: the run on its own noise does not depend on the truncation radius.** For the same
experiment truncated at a radius `r` no smaller: almost surely the two states agree up to the first
time the first reaches its radius (a stopping time); and up to any time before which the first stays
strictly inside its ball and both runs are on their own noise, the two runs agree. -/
theorem run_withRadius {r : ℝ≥0} {hr : 0 < r} {allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ}
    {allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i}
    {bound : CoordinateIndex (Fin N) n T Λ → ℝ} {bound_pos : ∀ c, 0 < bound c}
    {amp_bound : ∀ c, ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ r → ‖z.2.1‖ ≤ E.inputBound →
      ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ bound c ^ 2} (hEr : E.radius ≤ r) :
    ∀ᵐ ω ∂E.ground.μ,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTime E.bridge.finalStage.state E.radius ω →
        (E.withRadius r hr allow allow_pos bound bound_pos amp_bound).bridge.finalStage.state t ω =
          E.bridge.finalStage.state t ω) ∧
      ∀ t : ℝ≥0, (∀ s ≤ t, ‖E.bridge.finalStage.state s ω‖ < E.radius) → E.OnOwnNoise ω t →
        (E.withRadius r hr allow allow_pos bound bound_pos amp_bound).OnOwnNoise ω t →
        ∀ s ≤ t, ((PhysicalNoiseData.globalData (E.withRadius r hr allow allow_pos bound bound_pos
          amp_bound).toNoise.data.toPhysicalNoiseData ω).path s).val =
            ((E.toNoise.data.toPhysicalNoiseData.globalData ω).path s).val := by
  have h : ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ exitTime E.bridge.finalStage.state E.radius ω →
        (E.bridge.retrunc r hr E.inputBound allow allow_pos).finalStage.state t ω =
          E.bridge.finalStage.state t ω :=
    StateMindData.state_retrunc (M := E.bridge) hEr
  rw [← withRadius_bridge E r hr allow allow_pos bound bound_pos amp_bound] at h
  filter_upwards [h] with ω hω
  refine ⟨hω, fun t hin hown hown' s hs ↦ ?_⟩
  have hexit : (t : WithTop ℝ≥0) ≤ exitTime E.bridge.finalStage.state E.radius ω := by
    by_contra hlt
    obtain ⟨u, hu, hR⟩ := (exitTime_le_iff (E.bridge.finalStage.cont ω) t).mp (not_le.mp hlt).le
    exact absurd hR (not_le.mpr (hin u hu))
  rw [(hown'.1 s hs).2, (hown.1 s hs).2]
  exact hω s ((WithTop.coe_le_coe.mpr hs).trans hexit)

end StateExperiment


/-! ### The learning corridor's event closes the exit -/

namespace StateLearning

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (C : StateLearning Ω N n T Λ J)

/-- 04.20, 05.26: **the truncation contains the learning corridor**: its radius is at least `B + C`
(the reference's bound and its clearance), its clamp at least the control's input bound `U`, and its
horizon at least the control's. -/
def Contained : Prop :=
  C.control.B + C.control.C ≤ C.experiment.radius ∧ C.control.U ≤ C.experiment.inputBound ∧
    C.horizon ≤ C.experiment.horizon

/-- **04.20, 05.26: on the learning corridor's event, within the world event, the run is on its own
noise.** When the truncation contains the corridor, almost surely, on the corridor's event and the
control's world event, the run is the mind's run on its own noise through the control's horizon:
there the run stays within `B + C` (strictly, since the error is below the clearance) and its input
within `U` (the world event), so `onOwnNoise_of_run` applies. -/
theorem onOwnNoise_of_good (hC : C.Contained) :
    ∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → z ∈ C.control.world →
      C.experiment.OnOwnNoise z C.horizon := by
  obtain ⟨hR, hU, hH⟩ := hC
  have : IsProbabilityMeasure C.experiment.data.toPhysicalNoiseData.μ :=
    C.experiment.ground.probability
  have hB : ∀ x ∈ {x : MindState (Fin N) n T Λ | ‖x‖ < C.control.B + C.control.C},
      ‖x‖ < C.experiment.radius := fun x hx ↦ lt_of_lt_of_le hx hR
  have hV : ∀ u ∈ Metric.closedBall (0 : Fin N → ℝ) C.control.U, ‖u‖ ≤ C.experiment.inputBound :=
    fun u hu ↦ (mem_closedBall_zero_iff.mp hu).trans hU
  filter_upwards [C.experiment.onOwnNoise_of_run hB hV] with z hz hzg hzw
  refine (hz C.horizon hH fun s hs ↦ ⟨?_, ?_⟩).1
  · have hsI : (s : ℝ) ∈ Icc 0 (C.horizon : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs⟩
    obtain ⟨hd, -⟩ := (learning_good_spec C.control).2.2 z hzg s hsI
    have href : ‖(C.reference z).path.IccExtend C.horizon.coe_nonneg s‖ ≤ C.control.B := by
      rw [show (C.reference z).path.IccExtend C.horizon.coe_nonneg s = (C.reference z).path ⟨s, hsI⟩
        from Set.IccExtend_of_mem _ _ hsI]
      exact C.control.reference_bound z _
    have hstate : (C.experiment.data.toPhysicalNoiseData.globalData z).state s =
        ((C.experiment.data.toPhysicalNoiseData.globalData z).path s).val := by
      simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk,
        Real.toNNReal_coe]
    have h1 := norm_le_norm_sub_add
      ((C.experiment.data.toPhysicalNoiseData.globalData z).state s)
      ((C.reference z).path.IccExtend C.horizon.coe_nonneg s)
    have he : C.control.error < C.control.C := C.control.closure
    change _ ≤ C.control.error at hd
    rw [hstate] at h1 hd
    change ‖((C.experiment.data.toPhysicalNoiseData.globalData z).path s).val‖ <
      C.control.B + C.control.C
    linarith
  · exact mem_closedBall_zero_iff.mpr (C.control.input_bound z hzw s
      ⟨s.coe_nonneg, by exact_mod_cast hs⟩)

/-- **05.14–05.23: with no input exit, the corridor's event alone puts the run on its own noise.**
When the control's input-exit allowance `ε_u` is zero (02.20: a known uniform input bound gives
`ε_u = 0`), its world event has full mass; so, when the truncation contains the corridor, almost
surely, on the corridor's event, the run is the mind's run on its own noise through the control's
horizon (`onOwnNoise_of_good`), and no failure beyond the corridor's is charged. -/
theorem onOwnNoise_of_good_of_exit (hC : C.Contained) (hεu : C.control.εu = 0) :
    ∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon := by
  have hc := probReal_add_probReal_compl (μ := C.run.data.μ) C.control.world_measurable
  have hm : 1 - C.control.εu ≤ C.run.data.μ.real C.control.world := C.control.world_mass
  have h0 : C.run.data.μ.real C.control.worldᶜ = 0 :=
    le_antisymm (by rw [hεu] at hm; linarith) measureReal_nonneg
  have hw : ∀ᵐ z ∂C.run.data.μ, z ∈ C.control.world :=
    mem_ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h0)
  filter_upwards [C.onOwnNoise_of_good hC, hw] with z h hz hg using h hg hz

end StateLearning


/-! ### The allowances on the mind's own noise, with the loading bounded on a region -/

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

open Classical in
/-- **02.20 (RP6) on the mind's own noise, with the loading bounded only where the state goes.** Let
every coordinate `c` have an allowance `ϖ_c > 0` and a number `G_c`, `E_u` be a measurable event of
mass at least `1 − ε_u`, `H` within the horizon, and `Q` a property of almost every draw. Then on
one measurable event inside `E_u`, of mass at least
`1 − min(1, ε_u + Σ_{G_c ≠ 0} 2 exp(−ϖ_c²/(2G_c²H)))`, every draw is well constructed and has `Q`,
and up to every time `t ≤ H` up to which every row's loading along the state is at most its `G_c`
at almost every time, every coordinate of the noise stays below its allowance: the noise is the
cut where the loading is within `G_c` (`driverPath_eq_cutDriver`), whose tails are exponential
(`cutDriver_tail`). No bound on the loading outside that region is used. -/
theorem local_allowance_event {H : ℝ≥0} (hH : H ≤ E.horizon) {εu : ℝ}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c) (Eu : Set Ω)
    (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ E.ground.μ.real Eu) {Q : Ω → Prop}
    (hQ : ∀ᵐ z ∂E.ground.μ, Q z) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
      (∀ z ∈ good, Q z ∧ E.toNoise.data.toPhysicalNoiseData.Good z) ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ t ≤ H, (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → ∀ c,
        ∑ k, (E.toNoise.noise.coeff.amp (s, z) (E.bridge.finalStage.state s z) c k) ^ 2 ≤
          Gd c ^ 2) →
        ∀ s ≤ t, ∀ c, |E.toNoise.noise.driverPath s z c| < ϖ c := by
  have : IsProbabilityMeasure E.toNoise.ground.μ := E.ground.probability
  set μ := E.ground.μ with hμ
  have : IsProbabilityMeasure μ := E.ground.probability
  set S := E.toNoise.noise.toStateNoise
  set P := E.toNoise.data.toPhysicalNoiseData
  -- each row's excursion of its cut
  set Exc : Set Ω := {z | ∃ c, ∃ t ≤ H, ϖ c ≤ |S.cutDriver c (Gd c) t z|} with hExc
  have hrow : ∀ c, μ.real {z | ∃ t ≤ H, ϖ c ≤ |S.cutDriver c (Gd c) t z|} ≤
      if Gd c = 0 then 0 else 2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H))) := by
    intro c
    split_ifs with h0
    · have hz : ∀ᵐ ω ∂μ, ∀ t, S.cutDriver c (Gd c) t ω = 0 := by
        rw [h0]; exact S.cutDriver_zero c
      have hnull : μ {z | ∃ t ≤ H, ϖ c ≤ |S.cutDriver c (Gd c) t z|} = 0 := by
        refine measure_mono_null (fun z hz' ↦ ?_) (ae_iff.mp hz)
        obtain ⟨t, -, ht⟩ := hz'
        intro hall
        rw [hall t, abs_zero] at ht
        exact absurd ht (not_le.mpr (hϖ c))
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    · refine (S.cutDriver_tail c h0 H (hϖ c)).trans (le_of_eq ?_)
      congr 2
      ring
  have hExcμ : μ.real Exc ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
      2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H))) := by
    have hsub : Exc ⊆ ⋃ c, {z | ∃ t ≤ H, ϖ c ≤ |S.cutDriver c (Gd c) t z|} := by
      rintro z ⟨c, t, ht, hc⟩
      exact Set.mem_iUnion.mpr ⟨c, t, ht, hc⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun c _ ↦ hrow c).trans (le_of_eq ?_)))
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp_all
  -- the draws where the cut is the noise, and `Q`
  have hcut : ∀ᵐ z ∂μ, Q z ∧ ∀ c, ∀ t ≤ S.horizon, (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ∑ k, (S.coeff.amp (s, z) (S.state s z) c k) ^ 2 ≤ Gd c ^ 2) →
      ∀ s ≤ t, S.driverPath s z c = S.cutDriver c (Gd c) s z :=
    hQ.and (ae_all_iff.mpr fun c ↦ S.driverPath_eq_cutDriver c (Gd c))
  set bad := toMeasurable μ (Exc ∪ {z | ¬ (Q z ∧ ∀ c, ∀ t ≤ S.horizon,
    (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ∑ k, (S.coeff.amp (s, z) (S.state s z) c k) ^ 2 ≤ Gd c ^ 2) →
      ∀ s ≤ t, S.driverPath s z c = S.cutDriver c (Gd c) s z)})
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbadμ : μ.real bad ≤ μ.real Exc := by
    rw [measureReal_def, measure_toMeasurable, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_union_le _ _).trans ?_)
    rw [ae_iff.mp hcut, add_zero]
  have hgm : MeasurableSet {z | P.Good z} :=
    (P.filtration.le 0) _ (physicalBrownian_good_measurable P)
  have hgood_ae : μ {z | ¬ P.Good z} = 0 := ae_iff.mp (physicalBrownian_good_ae P)
  set good := (Eu ∩ {z | P.Good z}) \ bad
  have hgoodm : MeasurableSet good := (hEu.inter hgm).diff hbad
  refine ⟨good, hgoodm, fun z hz ↦ hz.1.1, fun z hz ↦ ?_, ?_, fun z hz t ht hload s hs c ↦ ?_⟩
  · have hnb : z ∉ Exc ∪ _ := fun h ↦ hz.2 (subset_toMeasurable μ _ h)
    exact ⟨(not_not.mp fun h ↦ hnb (Or.inr h)).1, hz.1.2⟩
  · have hc : μ.real goodᶜ ≤ εu + μ.real Exc := by
      have hsub : goodᶜ ⊆ Euᶜ ∪ {z | ¬ P.Good z} ∪ bad := by
        intro z hz
        by_contra hn
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hn
        exact hz ⟨⟨hn.1.1, hn.1.2⟩, hn.2⟩
      have h1 := measureReal_mono hsub (μ := μ)
      have h2 := measureReal_union_le (μ := μ) (Euᶜ ∪ {z | ¬ P.Good z}) bad
      have h3 := measureReal_union_le (μ := μ) Euᶜ {z | ¬ P.Good z}
      have h4 : μ.real {z | ¬ P.Good z} = 0 := by rw [measureReal_def, hgood_ae]; rfl
      have h5 : μ.real Euᶜ ≤ εu := by
        have := probReal_add_probReal_compl (μ := μ) hEu
        linarith
      linarith
    have hcomp := probReal_add_probReal_compl (μ := μ) hgoodm
    by_cases hmin : 1 ≤ εu + ∑ c ∈ Finset.univ.filter (fun c ↦ Gd c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))
    · rw [min_eq_left hmin, sub_self]; exact measureReal_nonneg
    · rw [min_eq_right (le_of_not_ge hmin)]
      linarith
  · have hnb : z ∉ Exc ∪ _ := fun h ↦ hz.2 (subset_toMeasurable μ _ h)
    have hq := not_not.mp fun h ↦ hnb (Or.inr h)
    have hne : z ∉ Exc := fun h ↦ hnb (Or.inl h)
    have heq := hq.2 c t (ht.trans hH) (by
      filter_upwards [hload] with r hr hrI using hr hrI c) s hs
    change |S.driverPath s z c| < ϖ c
    rw [heq]
    by_contra hge
    exact hne ⟨c, s, hs.trans ht, not_lt.mp hge⟩

end StateExperiment

end
end MindFormal
