import MindFormal.Run.ClampExit
import MindFormal.Tools.IntegralPathAgreement
set_option linter.style.header false

/-!
02.12: **the run on its own noise on every draw.** The truncations at level `k` (radius and clamp
each `k` beyond the mind's) agree two by two up to the smaller one's exit, and their exits are
nondecreasing (`level_agree`). On almost every draw some level's exit is beyond the horizon
(`level_exit_eventually`): otherwise every level's exit falls before the horizon; the records
accepted before the exits are finitely many, so after some level they stop growing, and from then
on the world input along each level's own record, up to its exit and a little beyond (a record has
a gap after every time, `record_gap`), is the world's input at one fixed history, bounded on the
horizon by the world's bound; a clamp above that bound is then never left before the radius is
reached, so the state reaches every radius before the horizon, and comparing with the truncations
at that fixed clamp (which agree with the levels up to their own exits) every truncation at that
clamp reaches its radius before the horizon, an event of chance zero (`exit_tendsto_zero`). So the
chance that a level's exit falls before the horizon tends to zero (`level_exit_tendsto`). All of
this holds at the bridge's declared ranges, and the levels' states have one limit, the global state
(`globalState`): adapted, and almost surely continuous, a level's state through the horizon and
within every declared floor and cap (`global_state`). At the activity floor the run on the mind's
own driver is the global state (`StateExperiment.own_globalState`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] (M : StateMindData Ω N n T Λ J)

/-! ### Records leave a gap after every time -/

/-- **A state's records leave a gap after every time**: there is `δ > 0` such that no record of
either clock falls in `(a, a + δ)`; the full slots are within the count cap. -/
theorem record_gap (ω : Ω) (a : ℝ≥0) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c j,
    SlotFull ((M.finalStage.records ω c).val j) →
    (a : WithTop ℝ≥0) < slotTime ((M.finalStage.records ω c).val j) →
    ((a + δ : ℝ≥0) : WithTop ℝ≥0) ≤ slotTime ((M.finalStage.records ω c).val j) := by
  classical
  set g : Bool × ℕ → ℝ≥0 := fun cj ↦
    if a < ((M.finalStage.records ω cj.1).val cj.2).1.toNNReal then
      ((M.finalStage.records ω cj.1).val cj.2).1.toNNReal - a else 1 with hgdef
  have hg : ∀ cj, 0 < g cj := by
    intro cj
    simp only [hgdef]
    split_ifs with h
    · exact tsub_pos_of_lt h
    · exact one_pos
  have hne : (Finset.univ ×ˢ Finset.range M.cap).Nonempty := ⟨(false, 0), by simp [cap]⟩
  refine ⟨(Finset.univ ×ˢ Finset.range M.cap).inf' hne g, ?_, fun c j hf hlt ↦ ?_⟩
  · obtain ⟨cj, -, h⟩ := Finset.exists_mem_eq_inf' hne g
    rw [h]
    exact hg cj
  · have hj : j < M.cap := (pathRecord_full_index _ _ _ _ _ c j hf).trans_lt (M.lt_cap c)
    have h1 := Finset.inf'_le g (show (c, j) ∈ Finset.univ ×ˢ Finset.range M.cap by simp [hj])
    have hlt' : a < ((M.finalStage.records ω c).val j).1.toNNReal := WithTop.coe_lt_coe.mp hlt
    have h2 : g (c, j) = ((M.finalStage.records ω c).val j).1.toNNReal - a := by
      simp only [hgdef, hlt', ite_true]
    change ((a + _ : ℝ≥0) : WithTop ℝ≥0) ≤ (((M.finalStage.records ω c).val j).1.toNNReal : _)
    rw [WithTop.coe_le_coe]
    calc a + (Finset.univ ×ˢ Finset.range M.cap).inf' hne g
        ≤ a + (((M.finalStage.records ω c).val j).1.toNNReal - a) := add_le_add le_rfl (h2 ▸ h1)
      _ = _ := add_tsub_cancel_of_le hlt'.le

/-- **Two states agreeing up to `b` have the same strict past a little beyond `b`**: if neither
records anything in `(b, b + δ)`, their action records have the same strict past at every time up
to `b + δ`. -/
theorem actionPast_eq_beyond {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hX' : ∀ ω, Continuous fun t ↦ X' t ω) {ω : Ω}
    {b δ : ℝ≥0} (hag : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ b → X' t ω = X t ω)
    (hgap : ∀ j, SlotFull ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω false).val j) →
      (b : WithTop ℝ≥0) <
        slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω false).val j) →
      ((b + δ : ℝ≥0) : WithTop ℝ≥0) ≤
        slotTime ((procRecord M.reads M.pause M.pause_pos hX M.horizon ω false).val j))
    (hgap' : ∀ j, SlotFull ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω false).val j) →
      (b : WithTop ℝ≥0) <
        slotTime ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω false).val j) →
      ((b + δ : ℝ≥0) : WithTop ℝ≥0) ≤
        slotTime ((procRecord M.reads M.pause M.pause_pos hX' M.horizon ω false).val j))
    {v : ℝ≥0} (hv : v ≤ b + δ) :
    actionPast v (procRecord M.reads M.pause M.pause_pos hX' M.horizon ω false) =
      actionPast v (procRecord M.reads M.pause M.pause_pos hX M.horizon ω false) := by
  classical
  have key : ∀ {Y : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hY : ∀ ω, Continuous fun t ↦ Y t ω),
      (∀ j, SlotFull ((procRecord M.reads M.pause M.pause_pos hY M.horizon ω false).val j) →
        (b : WithTop ℝ≥0) <
          slotTime ((procRecord M.reads M.pause M.pause_pos hY M.horizon ω false).val j) →
        ((b + δ : ℝ≥0) : WithTop ℝ≥0) ≤
          slotTime ((procRecord M.reads M.pause M.pause_pos hY M.horizon ω false).val j)) →
      actionPast v (censorHistory b (procRecord M.reads M.pause M.pause_pos hY M.horizon ω false))
        = actionPast v (procRecord M.reads M.pause M.pause_pos hY M.horizon ω false) := by
    intro Y hY hgY
    refine actionPast_eq_of_accept
      (censorHistory_chronological _ (pathRecord_chronological _ _ _ _ _ _))
      (pathRecord_chronological _ _ _ _ _ _) (b := ((b + δ : ℝ≥0) : WithTop ℝ≥0)) (fun j hf ↦ ?_)
      (fun j hf hlt ↦ ?_) (WithTop.coe_le_coe.mpr hv)
    · rw [censorHistory_val] at hf ⊢
      split_ifs at hf ⊢ with hle
      · rfl
      · exact absurd hf (by simp [SlotFull, emptyActionSlot])
    · have hle :
          slotTime ((procRecord M.reads M.pause M.pause_pos hY M.horizon ω false).val j) ≤ b := by
        by_contra hgt
        exact absurd (hgY j hf (not_le.mp hgt)) (not_le.mpr hlt)
      rw [censorHistory_val]
      split_ifs with h
      · exact hf
      · exact absurd hle h
  rw [← key hX' hgap', ← key hX hgap]
  exact congrArg (actionPast v) (M.censor_eq_of_agree hX hX' hag le_rfl false)

/-! ### The truncation levels -/

/-- 02.12: **the truncation at level `k`**: radius and clamp each `k` beyond the mind's. -/
def level (k : ℕ) : StateMindData Ω N n T Λ J :=
  M.retrunc (M.radius + k) (add_pos_of_pos_of_nonneg M.radius_pos (Nat.cast_nonneg k))
    (M.inputBound + k) M.allow M.allow_pos

/-- 02.12: the truncation at a clamp `U`, at the mind's radius. -/
def clampAt (U : ℕ) : StateMindData Ω N n T Λ J :=
  M.retrunc M.radius M.radius_pos U M.allow M.allow_pos

/-- **Two levels agree up to the lower one's exit**: almost surely, up to the exit of level `k`,
level `k' ≥ k` has the same state, the same world input along its own action record and the same
final amplitude along the state, and its exit is no earlier. -/
theorem level_agree {k k' : ℕ} (hkk : k ≤ k') :
    ∀ᵐ ω ∂M.μ, (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
        (M.level k').finalStage.state t ω = (M.level k).finalStage.state t ω) ∧
      (∀ v : ℝ≥0, (v : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
        strictPastInput M.world v ((M.level k').finalStage.records ω false) ω =
          strictPastInput M.world v ((M.level k).finalStage.records ω false) ω) ∧
      (M.level k).ownExit ω ≤ (M.level k').ownExit ω ∧
      ∀ᵐ s : ℝ≥0 ∂timeMeasure, 0 < s → (s : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
        (M.level k').finalStage.coeff.amp (s, ω) ((M.level k).finalStage.state s ω) =
          (M.level k).finalStage.coeff.amp (s, ω) ((M.level k).finalStage.state s ω) := by
  have hMr : (M.level k).radius ≤ M.radius + k' := add_le_add le_rfl (Nat.cast_le.mpr hkk)
  have hMU : (M.level k).inputBound ≤ M.inputBound + k' := add_le_add le_rfl (Nat.cast_le.mpr hkk)
  have hr : 0 < M.radius + (k' : ℝ≥0) := add_pos_of_pos_of_nonneg M.radius_pos (Nat.cast_nonneg k')
  filter_upwards [state_retrunc_exit (M := M.level k) (hr := hr) (A := M.allow)
      (hA := M.allow_pos) hMr hMU,
    ownInput_retrunc (M := M.level k) (hr := hr) (A := M.allow) (hA := M.allow_pos) hMr hMU,
    ownExit_le_retrunc (M := M.level k) (hr := hr) (A := M.allow) (hA := M.allow_pos) hMr hMU,
    amp_retrunc_exit (M := M.level k) (hr := hr) (A := M.allow) (hA := M.allow_pos) hMr hMU]
    with ω h1 h2 h3 h4
  exact ⟨h1.2, h2, h3, h4⟩

/-- **The truncations at a clamp agree with the levels up to their own exits**: almost surely, for
the truncation at clamp `U` and radius `R + 1`, and every level whose radius and clamp are no
smaller, the level's state is the truncation's up to the truncation's exit. -/
theorem clampAt_agree (U R k : ℕ) (hR : (R : ℝ≥0) + 1 ≤ M.radius + k)
    (hU : (U : ℝ≥0) ≤ M.inputBound + k) :
    ∀ᵐ ω ∂M.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ((M.clampAt U).radiusData R).ownExit ω →
      (M.level k).finalStage.state t ω = ((M.clampAt U).radiusData R).finalStage.state t ω := by
  have hr : 0 < M.radius + (k : ℝ≥0) := add_pos_of_pos_of_nonneg M.radius_pos (Nat.cast_nonneg k)
  filter_upwards [state_retrunc_exit (M := (M.clampAt U).radiusData R) (hr := hr) (A := M.allow)
    (hA := M.allow_pos) hR hU] with ω h
  exact h.2

variable {M}

/-- **The levels' exits recede past the horizon, path by path.** On a draw where the levels agree
two by two up to the lower exit, the truncations at each clamp agree with the levels up to their
own exits, and the world input at each fixed history is bounded on every horizon: if every level's
exit falls before the horizon, then at some clamp every truncation reaches its radius before the
horizon. -/
theorem exit_recedes_path {ω : Ω}
    (hlev : ∀ k k', k ≤ k' → (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
        (M.level k').finalStage.state t ω = (M.level k).finalStage.state t ω) ∧
      (M.level k).ownExit ω ≤ (M.level k').ownExit ω)
    (hZ : ∀ U R k : ℕ, (R : ℝ≥0) + 1 ≤ M.radius + k → (U : ℝ≥0) ≤ M.inputBound + k →
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ((M.clampAt U).radiusData R).ownExit ω →
        (M.level k).finalStage.state t ω = ((M.clampAt U).radiusData R).finalStage.state t ω)
    (hbound : ∀ h : FiniteActionHistory (Fin N), ChronologicalHistory h → ∀ H : ℝ, 0 ≤ H →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 H, ‖strictPastInput M.world t h ω‖ ≤ B)
    (hbad : ∀ k, (M.level k).ownExit ω < M.horizon) :
    ∃ U : ℕ, ∀ R : ℕ, exitTime ((M.clampAt U).radiusData R).finalStage.state R ω ≤ M.horizon := by
  classical
  set ς : ℕ → WithTop ℝ≥0 := fun k ↦ (M.level k).ownExit ω with hς
  set rec : ℕ → FiniteActionHistory (Fin N) := fun k ↦ (M.level k).finalStage.records ω false
    with hrec
  have hchron : ∀ k, ChronologicalHistory (rec k) := fun k ↦ pathRecord_chronological _ _ _ _ _ _
  -- the exits' values
  have hfin : ∀ k, ∃ a : ℝ≥0, (a : WithTop ℝ≥0) = ς k := fun k ↦
    WithTop.ne_top_iff_exists.mp (ne_top_of_lt (hbad k))
  choose a ha using hfin
  have haH : ∀ k, a k < M.horizon := fun k ↦ WithTop.coe_lt_coe.mp ((ha k).trans_lt (hbad k))
  -- the records of a lower level are the higher's up to the lower exit
  have hslot : ∀ k k', k ≤ k' → ∀ j, SlotFull ((rec k).val j) → slotTime ((rec k).val j) ≤ ς k →
      (rec k').val j = (rec k).val j := fun k k' hkk j hf ht ↦
    M.records_transfer (M.level k).finalStage.cont (M.level k').finalStage.cont
      (hlev k k' hkk).1 false j hf ht
  -- the accepted records stop growing
  set F : ℕ → Finset ℕ := fun k ↦ (Finset.range M.cap).filter fun j ↦
    SlotFull ((rec k).val j) ∧ slotTime ((rec k).val j) ≤ ς k with hF
  have hFmono : ∀ k k', k ≤ k' → F k ⊆ F k' := by
    intro k k' hkk j hj
    simp only [hF, Finset.mem_filter] at hj ⊢
    rw [hslot k k' hkk j hj.2.1 hj.2.2]
    exact ⟨hj.1, hj.2.1, hj.2.2.trans (hlev k k' hkk).2⟩
  have hbdd : BddAbove (Set.range fun k ↦ (F k).card) :=
    ⟨M.cap, by rintro _ ⟨k, rfl⟩; exact (Finset.card_filter_le _ _).trans (by simp)⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, (F K0).card = sSup (Set.range fun k ↦ (F k).card) :=
    Nat.sSup_mem (Set.range_nonempty _) hbdd
  have hFeq : ∀ k, K0 ≤ k → F k = F K0 := fun k hk ↦
    (Finset.eq_of_subset_of_card_le (hFmono K0 k hk)
      ((le_csSup hbdd ⟨k, rfl⟩).trans hK0.symm.le)).symm
  set hstar := censorHistory (ς K0) (rec K0)
  have hstar_chron : ChronologicalHistory hstar := censorHistory_chronological _ (hchron K0)
  have hcens : ∀ k, K0 ≤ k → censorHistory (ς k) (rec k) = hstar := by
    intro k hk
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [censorHistory_val, censorHistory_val]
    by_cases hj : j ∈ F K0
    · simp only [hF, Finset.mem_filter] at hj
      rw [hslot K0 k hk j hj.2.1 hj.2.2, ite_eq_left (hj.2.2.trans (hlev K0 k hk).2),
        ite_eq_left hj.2.2]
    · have hjk : j ∉ F k := by rw [hFeq k hk]; exact hj
      have hempty : ∀ m, j ∉ F m → (if slotTime ((rec m).val j) ≤ ς m then (rec m).val j
          else emptyActionSlot (Fin N)) = emptyActionSlot (Fin N) := by
        intro m hm
        split_ifs with hle
        · by_contra hne
          have hfull : SlotFull ((rec m).val j) := fun h ↦ hne ((hchron m).2.2.2 j h)
          have hjc : j < M.cap :=
            (pathRecord_full_index _ _ _ _ _ false j hfull).trans_lt (M.lt_cap false)
          exact hm (by
            simp only [hF, Finset.mem_filter]
            exact ⟨Finset.mem_range.mpr hjc, hfull, hle⟩)
        · rfl
      rw [hempty k hjk, hempty K0 hj]
  -- the world input along a late level, up to its exit and a little beyond, is at one history
  obtain ⟨B, hB0, hB⟩ := hbound hstar hstar_chron ((M.horizon : ℝ) + 1) (by positivity)
  have hgapk : ∀ k, ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ ∀ j, SlotFull ((rec k).val j) →
      ((a k : ℝ≥0) : WithTop ℝ≥0) < slotTime ((rec k).val j) →
      ((a k + δ : ℝ≥0) : WithTop ℝ≥0) ≤ slotTime ((rec k).val j) := by
    intro k
    obtain ⟨δ, hδ, hgap⟩ := (M.level k).record_gap ω (a k)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun j hf hlt ↦ ?_⟩
    exact (WithTop.coe_le_coe.mpr (add_le_add le_rfl (min_le_left δ 1))).trans
      (hgap false j hf hlt)
  choose δ hδ hδ1 hgap using hgapk
  have hinput : ∀ k, K0 ≤ k → ∀ v : ℝ≥0, v ≤ a k + δ k →
      ‖strictPastInput M.world v (rec k) ω‖ ≤ B := by
    intro k hk v hv
    have hpast : actionPast v hstar = actionPast v (rec k) := by
      rw [← hcens k hk]
      refine actionPast_eq_of_accept (censorHistory_chronological _ (hchron k)) (hchron k)
        (b := ((a k + δ k : ℝ≥0) : WithTop ℝ≥0)) (fun j hf ↦ ?_) (fun j hf hlt ↦ ?_)
        (WithTop.coe_le_coe.mpr hv)
      · rw [censorHistory_val] at hf ⊢
        split_ifs at hf ⊢ with hle
        · rfl
        · exact absurd hf (by simp [SlotFull, emptyActionSlot])
      · have hle : slotTime ((rec k).val j) ≤ ς k := by
          rw [← ha k]
          by_contra hgt
          exact absurd (hgap k j hf (not_le.mp hgt)) (not_le.mpr hlt)
        rw [censorHistory_val]
        split_ifs
        exact hf
    rw [show strictPastInput M.world v (rec k) ω = strictPastInput M.world v hstar ω from
      strictPastInput_causal _ _ _ _ _ hpast.symm]
    refine hB v ⟨v.coe_nonneg, ?_⟩
    have h1 : (v : ℝ) ≤ a k + δ k := by exact_mod_cast hv
    have h2 : (a k : ℝ) ≤ M.horizon := by exact_mod_cast (haH k).le
    have h3 : (δ k : ℝ) ≤ 1 := by exact_mod_cast hδ1 k
    linarith
  -- the clamp above that bound
  refine ⟨⌈B⌉₊, fun R ↦ ?_⟩
  set k := max K0 (max (R + 1) (⌈B⌉₊ + 1)) with hkdef
  have hK0k : K0 ≤ k := le_max_left _ _
  have hRk : (R : ℝ≥0) + 1 ≤ M.radius + k := by
    have : ((R + 1 : ℕ) : ℝ≥0) ≤ k := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
    push_cast at this
    exact this.trans le_add_self
  have hUk : ((⌈B⌉₊ : ℕ) : ℝ≥0) ≤ M.inputBound + k := by
    have : ((⌈B⌉₊ : ℕ) : ℝ≥0) ≤ k :=
      Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    exact this.trans le_add_self
  have hBk : B < ((M.inputBound + k : ℝ≥0) : ℝ) := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : ((⌈B⌉₊ + 1 : ℕ) : ℝ) ≤ k :=
      Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
    push_cast at h2 ⊢
    linarith [M.inputBound.coe_nonneg]
  -- level `k` leaves its ball, not its clamp, at its exit
  have hclamp : ((a k + δ k : ℝ≥0) : WithTop ℝ≥0) ≤ (M.level k).clampExit ω := by
    refine (M.level k).le_clampExit_iff_input.mpr (Eventually.of_forall fun v hv ↦ ?_)
    exact (hinput k hK0k v hv.2).trans hBk.le
  have hexit : exitTime (M.level k).finalStage.state (M.level k).radius ω = a k := by
    have hmin : min (exitTime (M.level k).finalStage.state (M.level k).radius ω)
        ((M.level k).clampExit ω) = a k := (ha k).symm
    rcases min_choice (exitTime (M.level k).finalStage.state (M.level k).radius ω)
      ((M.level k).clampExit ω) with h | h
    · rw [← h]; exact hmin
    · rw [h] at hmin
      have := hclamp.trans_eq hmin
      rw [WithTop.coe_le_coe] at this
      exact absurd this (not_le.mpr (lt_add_of_pos_right _ (hδ k)))
  obtain ⟨u, hu, hRu⟩ := (exitTime_le_iff ((M.level k).finalStage.cont ω) (a k)).mp hexit.le
  have huH : (u : WithTop ℝ≥0) ≤ M.horizon := WithTop.coe_le_coe.mpr (hu.trans (haH k).le)
  -- compare with the truncation at that clamp and radius `R + 1`
  set Z := (M.clampAt ⌈B⌉₊).radiusData R with hZdef
  have hZk := hZ ⌈B⌉₊ R k hRk hUk
  have hRR : (R : ℝ≥0) < (M.level k).radius := lt_of_lt_of_le (lt_add_one _) hRk
  by_cases hcase : ((a k : ℝ≥0) : WithTop ℝ≥0) ≤ Z.ownExit ω
  · -- the truncation is the level up to the level's exit, so it reaches `R` there
    refine ((exitTime_le_iff (Z.finalStage.cont ω) u).mpr ⟨u, le_rfl, ?_⟩).trans huH
    rw [← hZk u ((WithTop.coe_le_coe.mpr hu).trans hcase)]
    exact (NNReal.coe_lt_coe.mpr hRR).le.trans hRu
  · push Not at hcase
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hcase)
    have hba : b < a k := by rw [← hb] at hcase; exact WithTop.coe_lt_coe.mp hcase
    have hbH : (b : WithTop ℝ≥0) ≤ M.horizon := WithTop.coe_le_coe.mpr (hba.trans (haH k)).le
    rcases min_choice (exitTime Z.finalStage.state Z.radius ω) (Z.clampExit ω) with h | h
    · -- the truncation reaches its radius `R + 1` at its exit
      have hZe : exitTime Z.finalStage.state Z.radius ω = b := by
        rw [← h]; exact hb.symm
      obtain ⟨u', hu', hRu'⟩ := (exitTime_le_iff (Z.finalStage.cont ω) b).mp hZe.le
      refine ((exitTime_le_iff (Z.finalStage.cont ω) u').mpr ⟨u', le_rfl, ?_⟩).trans
        ((WithTop.coe_le_coe.mpr hu').trans hbH)
      exact (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one)).trans hRu'
    · -- the truncation cannot leave its clamp there: its input a little beyond is the level's
      exfalso
      have hZc : Z.clampExit ω = b := by rw [← h]; exact hb.symm
      obtain ⟨δZ, hδZ, hgZ⟩ := Z.record_gap ω b
      obtain ⟨δX, hδX, hgX⟩ := (M.level k).record_gap ω b
      set d : ℝ≥0 := min (min δZ δX) (a k - b) with hd
      have hd0 : 0 < d := lt_min (lt_min hδZ hδX) (tsub_pos_of_lt hba)
      have hagZ : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ b →
          (M.level k).finalStage.state t ω = Z.finalStage.state t ω := fun t ht ↦
        hZk t (ht.trans (le_of_eq hb))
      have hpast : ∀ v : ℝ≥0, v ≤ b + d →
          actionPast v ((M.level k).finalStage.records ω false) =
            actionPast v (Z.finalStage.records ω false) :=
        fun v hv ↦ M.actionPast_eq_beyond Z.finalStage.cont (M.level k).finalStage.cont hagZ
          (fun j hf hlt ↦ (WithTop.coe_le_coe.mpr (add_le_add le_rfl
            ((min_le_left _ _).trans (min_le_left _ _)))).trans (hgZ false j hf hlt))
          (fun j hf hlt ↦ (WithTop.coe_le_coe.mpr (add_le_add le_rfl
            ((min_le_left _ _).trans (min_le_right _ _)))).trans (hgX false j hf hlt)) hv
      have hmore : ((b + d : ℝ≥0) : WithTop ℝ≥0) ≤ Z.clampExit ω := by
        refine Z.le_clampExit_iff_input.mpr ?_
        filter_upwards [Z.le_clampExit_iff_input.mp (le_of_eq hZc.symm)] with v hv hvI
        by_cases hvb : v ≤ b
        · exact hv ⟨hvI.1, hvb⟩
        · have hvk : v ≤ a k + δ k := by
            have : b + d ≤ a k := by
              calc b + d ≤ b + (a k - b) := add_le_add le_rfl (min_le_right _ _)
                _ = a k := add_tsub_cancel_of_le hba.le
            exact hvI.2.trans (this.trans le_self_add)
          have heq : strictPastInput Z.world v (Z.finalStage.records ω false) ω =
              strictPastInput Z.world v ((M.level k).finalStage.records ω false) ω :=
            strictPastInput_causal _ _ _ _ _ (hpast v hvI.2).symm
          have hBU : B ≤ (((⌈B⌉₊ : ℕ) : ℝ≥0) : ℝ) := by
            push_cast
            exact Nat.le_ceil B
          exact (congrArg norm heq).le.trans ((hinput k hK0k v hvk).trans hBU)
      rw [hZc, WithTop.coe_le_coe] at hmore
      exact absurd hmore (not_le.mpr (lt_add_of_pos_right _ hd0))

variable (M)

/-- **02.12: on almost every draw some level's exit is beyond the horizon.** With the activity rows
of the amplitude bounded and the amplitude of linear growth (C1): otherwise, at some clamp every
truncation reaches its radius before the horizon (`exit_recedes_path`), and at each clamp that has
chance zero (`exit_tendsto_zero`). -/
theorem level_exit_eventually {G Ka : ℝ≥0} (hG : ∀ a i k, |M.amp a (.inr (.inl i)) k| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) :
    ∀ᵐ ω ∂M.μ, ∃ k : ℕ, (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω := by
  have hlev : ∀ᵐ ω ∂M.μ, ∀ k k', k ≤ k' → (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
        (M.level k').finalStage.state t ω = (M.level k).finalStage.state t ω) ∧
      (M.level k).ownExit ω ≤ (M.level k').ownExit ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ ?_
    by_cases hkk : k ≤ k'
    · filter_upwards [M.level_agree hkk] with ω h _ using ⟨h.1, h.2.2.1⟩
    · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  have hZ : ∀ᵐ ω ∂M.μ, ∀ U R k : ℕ, (R : ℝ≥0) + 1 ≤ M.radius + k →
      (U : ℝ≥0) ≤ M.inputBound + k → ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) ≤ ((M.clampAt U).radiusData R).ownExit ω →
        (M.level k).finalStage.state t ω = ((M.clampAt U).radiusData R).finalStage.state t ω := by
    refine ae_all_iff.mpr fun U ↦ ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun k ↦ ?_
    by_cases hR : (R : ℝ≥0) + 1 ≤ M.radius + k
    · by_cases hU : (U : ℝ≥0) ≤ M.inputBound + k
      · filter_upwards [M.clampAt_agree U R k hR hU] with ω h _ _ using h
      · exact Eventually.of_forall fun ω _ h ↦ absurd h hU
    · exact Eventually.of_forall fun ω h ↦ absurd h hR
  have hnull : ∀ U : ℕ, M.μ (⋂ R : ℕ, {ω | exitTime ((M.clampAt U).radiusData R).finalStage.state
      R ω ≤ M.horizon}) = 0 := fun U ↦
    le_antisymm (ge_of_tendsto' ((M.clampAt U).exit_tendsto_zero hG hKa) fun R ↦
      measure_mono (iInter_subset _ R)) zero_le
  have hU : ∀ᵐ ω ∂M.μ, ∀ U : ℕ, ω ∉ ⋂ R : ℕ, {ω | exitTime
      ((M.clampAt U).radiusData R).finalStage.state R ω ≤ M.horizon} :=
    ae_all_iff.mpr fun U ↦ measure_eq_zero_iff_ae_notMem.mp (hnull U)
  filter_upwards [hlev, hZ, M.causal.common_bound, hU] with ω h1 h2 h3 h4
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hUR⟩ := exit_recedes_path h1 h2 h3 hcon
  exact h4 U (mem_iInter.mpr hUR)

/-- **02.12: the exit recedes past the horizon as the clamp grows**: the chance that the exit of the
truncation at level `k` falls before the horizon tends to zero. -/
theorem level_exit_tendsto {G Ka : ℝ≥0} (hG : ∀ a i k, |M.amp a (.inr (.inl i)) k| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) :
    Tendsto (fun k : ℕ ↦ M.μ {ω | (M.level k).ownExit ω < M.horizon}) atTop (𝓝 0) := by
  set Bset : ℕ → Set Ω := fun k ↦ {ω | (M.level k).ownExit ω < M.horizon}
  have hmeas : ∀ k, MeasurableSet (Bset k) := by
    intro k
    have he : Bset k = {ω | exitTime (M.level k).finalStage.state (M.level k).radius ω <
        M.horizon} ∪ {ω | runInt (M.level k).clampExcess M.horizon ω ≠ 0} := by
      ext ω
      simp only [Bset, ownExit, Set.mem_ofPred_eq, Set.mem_union, min_lt_iff]
      rw [← not_le (b := (M.level k).clampExit ω), (M.level k).le_clampExit_iff]
    rw [he]
    refine MeasurableSet.union ?_ ?_
    · exact (M.filtration.le _) _ ((isStoppingTime_exitTime (M.level k).finalStage.adapted
        (M.level k).finalStage.cont _).measurableSet_lt M.horizon)
    · exact ((M.filtration.le _) _ ((stronglyAdapted_runInt
        (M.level k).progressive_clampExcess M.horizon).measurable
          (measurableSet_singleton 0))).compl
  set C : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range (k + 1), Bset j
  have hCm : ∀ k, MeasurableSet (C k) := fun k ↦
    Finset.measurableSet_biInter _ fun j _ ↦ hmeas j
  have hCa : Antitone C := by
    intro k k' hkk ω hω
    simp only [C, Set.mem_iInter, Finset.mem_range] at hω ⊢
    exact fun j hj ↦ hω j (by omega)
  have hBC : ∀ k, M.μ (Bset k) ≤ M.μ (C k) := by
    intro k
    refine measure_mono_ae ?_
    have hmono : ∀ᵐ ω ∂M.μ, ∀ j, j ≤ k → (M.level j).ownExit ω ≤ (M.level k).ownExit ω :=
      ae_all_iff.mpr fun j ↦ by
        by_cases hj : j ≤ k
        · filter_upwards [M.level_agree hj] with ω h _ using h.2.2.1
        · exact Eventually.of_forall fun ω h ↦ absurd h hj
    filter_upwards [hmono] with ω hω hB
    simp only [C, Set.mem_iInter, Finset.mem_range]
    exact fun j hj ↦ (hω j (Nat.lt_succ_iff.mp hj)).trans_lt hB
  have hlim := tendsto_measure_iInter_atTop (μ := M.μ) (fun k ↦ (hCm k).nullMeasurableSet) hCa
    ⟨0, measure_ne_top _ _⟩
  have hzero : M.μ (⋂ k, C k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (M.level_exit_eventually hG hKa))
    simp only [Set.mem_iInter, C, Finset.mem_range] at hω
    simp only [Set.mem_ofPred_eq, not_exists, not_le]
    exact fun k ↦ hω k k (Nat.lt_succ_self k)
  rw [hzero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun k ↦ zero_le) hBC

/-! ### The global state at the declared ranges -/

/-- A stage's state after the horizon is its value at the horizon, almost surely. -/
theorem Stage.state_min (st : M.Stage) :
    ∀ᵐ ω ∂M.μ, ∀ t, st.state (min t M.horizon) ω = st.state t ω := by
  filter_upwards [(M.noiseOf st.coeff).state_eq_reflectPath] with ω h t
  change (M.noiseOf st.coeff).state _ ω = (M.noiseOf st.coeff).state t ω
  rw [h, h]
  exact reflectPath_min _ _ _ t

/-- 02.12: **the global state at the declared ranges**: on each draw, the limit of the levels'
states. -/
def globalState (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  limUnder atTop fun k : ℕ ↦ (M.level k).finalStage.state t ω

/-- **The global state is a level's state once that level's exit is at or beyond the horizon**:
almost surely, for every such level, at every time (the higher levels' states agree with it up to
the horizon, and every state is constant after the horizon). -/
theorem globalState_eq : ∀ᵐ ω ∂M.μ, ∀ k : ℕ,
    (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      ∀ t, M.globalState t ω = (M.level k).finalStage.state t ω := by
  have h : ∀ᵐ ω ∂M.μ, ∀ k k' : ℕ, k ≤ k' → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (M.level k).ownExit ω →
      (M.level k').finalStage.state t ω = (M.level k).finalStage.state t ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ ?_
    by_cases hkk : k ≤ k'
    · filter_upwards [M.level_agree hkk] with ω hω _ using hω.1
    · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  have hmin : ∀ᵐ ω ∂M.μ, ∀ m : ℕ, ∀ t, (M.level m).finalStage.state (min t M.horizon) ω =
      (M.level m).finalStage.state t ω :=
    ae_all_iff.mpr fun m ↦ (M.level m).finalStage.state_min
  filter_upwards [h, hmin] with ω hω hm k hk t
  refine Tendsto.limUnder_eq (tendsto_atTop_of_eventually_const (i₀ := k) fun k' hk' ↦ ?_)
  rw [← hm k' t, ← hm k t,
    hω k k' hk' _ ((WithTop.coe_le_coe.mpr (min_le_right t M.horizon)).trans hk)]

/-- **02.12: the global run at the declared ranges.** With the activity rows of the amplitude
bounded and the amplitude of linear growth (C1): the global state is adapted, and almost surely
some level's exit is at or beyond the horizon, the global state is that level's state at every
time, it is continuous, and each coordinate keeps within its declared floor and cap at every
time. -/
theorem global_state {G Ka : ℝ≥0} (hG : ∀ a i k, |M.amp a (.inr (.inl i)) k| ≤ G)
    (hKa : ∀ a, ‖M.amp a‖ ≤ Ka * (1 + ‖a‖)) :
    (∀ t, StronglyMeasurable[M.filtration t] (M.globalState t)) ∧
    ∀ᵐ ω ∂M.μ, ∃ k : ℕ, (M.horizon : WithTop ℝ≥0) ≤ (M.level k).ownExit ω ∧
      (∀ t, M.globalState t ω = (M.level k).finalStage.state t ω) ∧
      (Continuous fun t ↦ M.globalState t ω) ∧
      ∀ t v, (∀ a, M.ranges.lower v = some a → a ≤ M.globalState t ω v) ∧
        (∀ b, M.ranges.upper v = some b → M.globalState t ω v ≤ b) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · have h := fun k : ℕ ↦ (M.level k).finalStage.adapted t
    let : MeasurableSpace Ω := M.filtration t
    exact StronglyMeasurable.limUnder h
  have hmem : ∀ᵐ ω ∂M.μ, ∀ m : ℕ, ∀ t v,
      (∀ a, M.ranges.lower v = some a → a ≤ (M.level m).finalStage.state t ω v) ∧
        (∀ b, M.ranges.upper v = some b → (M.level m).finalStage.state t ω v ≤ b) :=
    ae_all_iff.mpr fun m ↦ by
      filter_upwards [((M.level m).noiseOf (M.level m).finalStage.coeff).state_eq_reflectPath]
        with ω h t v
      change (∀ a, _ → a ≤ ((M.level m).noiseOf (M.level m).finalStage.coeff).state t ω v) ∧
        ∀ b, _ → ((M.level m).noiseOf (M.level m).finalStage.coeff).state t ω v ≤ b
      rw [h t]
      exact M.ranges.reflectPath_mem M.ranges_order _ _ t v
  filter_upwards [M.level_exit_eventually hG hKa, M.globalState_eq, hmem] with ω hk heq hm
  obtain ⟨k, hk⟩ := hk
  have he : (fun t ↦ M.globalState t ω) = fun t ↦ (M.level k).finalStage.state t ω :=
    funext (heq k hk)
  refine ⟨k, hk, heq k hk, he ▸ (M.level k).finalStage.cont ω, fun t v ↦ ?_⟩
  rw [heq k hk t]
  exact hm k t v

end StateMindData

/-! ### The levels as experiments, the mind's own driver and the run on its own noise -/

/-- 02.12: two global data with the same coefficients, start, driver, world reads, pauses and
native reads are equal. -/
theorem PhysicalGlobalData.ext_of {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    {G G' : PhysicalGlobalData N n T Λ} (hd : G.data = G'.data) (hs : G.start = G'.start)
    (hdr : G.driver = G'.driver) (hr : G.read = G'.read) (hp : G.pause = G'.pause)
    (hre : G.reads = G'.reads) : G = G' := by
  cases G
  cases G'
  cases hd
  cases hs
  cases hdr
  cases hr
  cases hp
  cases hre
  rfl

/-- 02.12: the case of noise given by its driver alone. -/
abbrev driverCase (Ω I J : Type*) [MeasurableSpace Ω] : NoiseCase Ω I J where
  Data μ ℱ := NoiseDriver μ ℱ I J
  driver D := D

namespace ItoFiltration.StateNoise

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  [Fintype I] [Fintype J]

/-- A state's driver after its horizon is its value at the horizon, on every path. -/
theorem driverPath_min (S : StateNoise μ ℱ I J) (t : ℝ≥0) (ω : Ω) :
    S.driverPath (min t S.horizon) ω = S.driverPath t ω := by
  have := S.probability
  funext i
  unfold driverPath
  split_ifs
  · rfl
  · exact itoVecCont_min _ _ _ _

end ItoFiltration.StateNoise

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- 02.12: each row's loading bound over a truncation of radius `R` and clamp `U`, from the
admission's linear growth (C1): `(|J| + 1)(K(2 + R + U) + 1)`, `K` the growth constant. -/
def levelBound (R U : ℝ≥0) (_c : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  ((Fintype.card J : ℝ) + 1) * (E.admission.amplitude_growth.choose * (2 + R + U) + 1)

theorem levelBound_pos (R U : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
    0 < E.levelBound R U c := by
  have hK := E.admission.amplitude_growth.choose_spec.1
  have h1 : 0 ≤ E.admission.amplitude_growth.choose * (2 + (R : ℝ) + U) :=
    mul_nonneg hK (by positivity)
  unfold levelBound
  exact mul_pos (by positivity) (by linarith)

/-- The level bound bounds each row of the amplitude over the truncation. -/
theorem levelBound_spec (R U : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) :
    ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ R → ‖z.2.1‖ ≤ U →
      ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ E.levelBound R U c ^ 2 := by
  intro z hz hR hU
  obtain ⟨hK0, hK⟩ := E.admission.amplitude_growth.choose_spec
  set K := E.admission.amplitude_growth.choose
  have hq : ‖z.2.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rcases hz.2.2 i with h | h
    · rw [h]; simp
    · rw [Set.mem_singleton_iff.mp h]; simp
  have hzn : ‖z‖ ≤ 1 + R + U := by
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith [U.coe_nonneg, R.coe_nonneg]
  set M0 := K * (2 + (R : ℝ) + U)
  have hM0 : 0 ≤ M0 := mul_nonneg hK0 (by positivity)
  have hamp : ‖E.mind.amplitude z‖ ≤ M0 :=
    (hK z hz).trans (mul_le_mul_of_nonneg_left (by linarith) hK0)
  have hk : ∀ k, (E.mind.amplitude z c k) ^ 2 ≤ M0 ^ 2 := fun k ↦ by
    have h1 : |E.mind.amplitude z c k| ≤ M0 := by
      rw [← Real.norm_eq_abs]
      exact ((norm_le_pi_norm (E.mind.amplitude z c) k).trans
        (norm_le_pi_norm (E.mind.amplitude z) c)).trans hamp
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hJ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  calc ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ ∑ _k : J, M0 ^ 2 := Finset.sum_le_sum fun k _ ↦ hk k
    _ = (Fintype.card J : ℝ) * M0 ^ 2 := by simp
    _ ≤ ((Fintype.card J : ℝ) + 1) ^ 2 * (M0 + 1) ^ 2 :=
        mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _)
    _ = E.levelBound R U c ^ 2 := by unfold levelBound; ring

/-- 02.12: **the experiment at level `k`**: the truncation at radius and clamp each `k` beyond the
experiment's, with the level bound of each row. -/
def level (k : ℕ) : StateExperiment Ω N n T Λ J :=
  { E with
    radius := E.radius + k
    radius_pos := add_pos_of_pos_of_nonneg E.radius_pos (Nat.cast_nonneg k)
    inputBound := E.inputBound + k
    bound := E.levelBound (E.radius + k) (E.inputBound + k)
    bound_pos := E.levelBound_pos _ _
    amp_bound := E.levelBound_spec _ _ }

/-- **Two levels' drivers agree up to the lower one's exit**: almost surely, at every time up to the
exit of level `k`, the driver of level `k' ≥ k` is the driver of level `k`: their integrands, the
final amplitudes along the two states, agree at almost every earlier time (`level_agree`), so
their integrals do, path by path (`itoVecCont_eq_zero_of_sqIntegral`). -/
theorem level_driver_agree {k k' : ℕ} (hkk : k ≤ k') :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (E.level k').toNoise.noise.driverPath t ω = (E.level k).toNoise.noise.driverPath t ω := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have : IsProbabilityMeasure (E.level k).toNoise.ground.μ := E.ground.probability
  have : IsProbabilityMeasure (E.level k').toNoise.ground.μ := E.ground.probability
  -- both drivers on the experiment's own integrand space
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    (E.level k).toNoise.noise.brownian
  let c : ItoFiltration.LocalCoeff E.ground.filtration (CoordinateIndex (Fin N) n T Λ) J :=
    (E.level k).toNoise.noise.coeff
  let c' : ItoFiltration.LocalCoeff E.ground.filtration (CoordinateIndex (Fin N) n T Λ) J :=
    (E.level k').toNoise.noise.coeff
  let X : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2
      (ItoFiltration.predMeasure E.ground.filtration E.ground.μ E.horizon) :=
    (E.level k).toNoise.noise.stateLp
  let X' : Lp (CoordinateIndex (Fin N) n T Λ → ℝ) 2
      (ItoFiltration.predMeasure E.ground.filtration E.ground.μ E.horizon) :=
    (E.level k').toNoise.noise.stateLp
  let Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ := (E.bridge.level k).finalStage.state
  let Z' : ℝ≥0 → Ω → MindState (Fin N) n T Λ := (E.bridge.level k').finalStage.state
  have hd : ∀ᵐ ω ∂E.ground.μ, ∀ t i, (E.level k).toNoise.noise.driverPath t ω i =
      ItoFiltration.itoVecCont E.ground.brownian E.horizon (c.ampLp X i) t ω :=
    (E.level k).toNoise.noise.driverPath_ae
  have hd' : ∀ᵐ ω ∂E.ground.μ, ∀ t i, (E.level k').toNoise.noise.driverPath t ω i =
      ItoFiltration.itoVecCont E.ground.brownian E.horizon (c'.ampLp X' i) t ω :=
    (E.level k').toNoise.noise.driverPath_ae
  have hX : X =ᵐ[ItoFiltration.predMeasure E.ground.filtration E.ground.μ E.horizon]
      fun z ↦ Z z.1 z.2 := (E.level k).toNoise.noise.memLp_state.coeFn_toLp
  have hX' : X' =ᵐ[ItoFiltration.predMeasure E.ground.filtration E.ground.μ E.horizon]
      fun z ↦ Z' z.1 z.2 := (E.level k').toNoise.noise.memLp_state.coeFn_toLp
  have hZp : StronglyMeasurable[E.ground.filtration.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (E.bridge.level k).finalStage.adapted
      fun ω _ ↦ ((E.bridge.level k).finalStage.cont ω).continuousWithinAt
  have hZp' : StronglyMeasurable[E.ground.filtration.predictable] fun z : ℝ≥0 × Ω ↦ Z' z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous (E.bridge.level k').finalStage.adapted
      fun ω _ ↦ ((E.bridge.level k').finalStage.cont ω).continuousWithinAt
  -- the integrands' difference is the difference of the amplitudes along the two states
  have hdiff : ∀ i, ∀ᵐ ω ∂E.ground.μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 E.horizon)), ∀ j,
      (c'.ampLp X' i j - c.ampLp X i j) (s, ω) =
        c'.amp (s, ω) (Z' s ω) i j - c.amp (s, ω) (Z s ω) i j := by
    intro i
    refine ItoFiltration.ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (μ := E.ground.μ)
      (P := fun z ↦ ∀ j, (c'.ampLp X' i j - c.ampLp X i j) z =
        c'.amp z (Z' z.1 z.2) i j - c.amp z (Z z.1 z.2) i j) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := E.ground.filtration.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ (Lp.stronglyMeasurable _).measurableSet_eq_fun
        ((c'.stronglyMeasurable_amp hZp'.measurable i j).sub
          (c.stronglyMeasurable_amp hZp.measurable i j))
    · filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (c'.ampLp X' i j) (c.ampLp X i j),
        ae_all_iff.mpr fun j ↦ c'.coeFn_ampLp X' i j,
        ae_all_iff.mpr fun j ↦ c.coeFn_ampLp X i j, hX', hX] with z h0 h1 h2 h3 h4 j
      rw [h0 j, Pi.sub_apply, h1 j, h2 j, h3, h4]
  filter_upwards [hd, hd', ae_all_iff.mpr fun i ↦
    ItoFiltration.itoVecCont_eq_of_sub_zero hB E.horizon (c'.ampLp X' i) (c.ampLp X i),
    ae_all_iff.mpr hdiff, E.bridge.level_agree hkk] with ω h1 h2 h3 h4 h5 t ht
  funext i
  rw [h1 t i, h2 t i]
  apply h3 i t
  filter_upwards [h4 i, ae_restrict_of_ae h5.2.2.2,
    ae_restrict_mem measurableSet_Ioc] with s hs ha hsI hst j
  have hsς : (s : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω :=
    (WithTop.coe_le_coe.mpr hst).trans ht
  rw [hs j]
  change (E.bridge.level k').finalStage.coeff.amp (s, ω)
      ((E.bridge.level k').finalStage.state s ω) i j -
    (E.bridge.level k).finalStage.coeff.amp (s, ω)
      ((E.bridge.level k).finalStage.state s ω) i j = 0
  rw [h5.1 s hsς, ha hsI.1 hsς, sub_self]

/-- 02.12: **the mind's own driver**: on each draw, the limit of the levels' drivers. -/
def ownPath (t : ℝ≥0) (ω : Ω) (c : CoordinateIndex (Fin N) n T Λ) : ℝ :=
  limUnder atTop fun k : ℕ ↦ (E.level k).toNoise.noise.driverPath t ω c

/-- **The mind's own driver is a level's driver once that level's exit is beyond the horizon**:
almost surely, for every level whose exit is at or beyond the horizon, the own driver is that
level's driver at every time (the higher levels' drivers agree with it up to the horizon, and every
driver is constant after the horizon). -/
theorem ownPath_eq : ∀ᵐ ω ∂E.ground.μ, ∀ k : ℕ,
    (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      ∀ t c, E.ownPath t ω c = (E.level k).toNoise.noise.driverPath t ω c := by
  have h : ∀ᵐ ω ∂E.ground.μ, ∀ k k' : ℕ, k ≤ k' → ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω →
      (E.level k').toNoise.noise.driverPath t ω = (E.level k).toNoise.noise.driverPath t ω := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ ?_
    by_cases hkk : k ≤ k'
    · filter_upwards [E.level_driver_agree hkk] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  filter_upwards [h] with ω hω k hk t c
  refine Tendsto.limUnder_eq (tendsto_atTop_of_eventually_const (i₀ := k) fun k' hk' ↦ ?_)
  have hmin : ∀ m : ℕ, (E.level m).toNoise.noise.driverPath t ω =
      (E.level m).toNoise.noise.driverPath (min t E.horizon) ω := fun m ↦
    ((E.level m).toNoise.noise.toStateNoise.driverPath_min t ω).symm
  rw [hmin k', hmin k, hω k k' hk' _ ((WithTop.coe_le_coe.mpr (min_le_right t E.horizon)).trans hk)]

theorem ownPath_ae_level : ∀ᵐ ω ∂E.ground.μ, ∃ k : ℕ,
    (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω := by
  obtain ⟨G, hG⟩ := extendedAmplitude_activity_le E.admission
  obtain ⟨Ka, hKa⟩ := extendedAmplitude_growth E.admission
  exact E.bridge.level_exit_eventually hG hKa

/-- **02.12: the exit recedes past the horizon as the clamp grows**: the chance that the exit of the
experiment's level `k` falls before the horizon tends to zero (C1's bound on the activity rows and
linear growth, through the instance's amplitude read at every argument). -/
theorem level_exit_tendsto :
    Tendsto (fun k : ℕ ↦ E.ground.μ {ω | (E.bridge.level k).ownExit ω < E.horizon}) atTop
      (𝓝 0) := by
  obtain ⟨G, hG⟩ := extendedAmplitude_activity_le E.admission
  obtain ⟨Ka, hKa⟩ := extendedAmplitude_growth E.admission
  exact E.bridge.level_exit_tendsto hG hKa

/-- 02.12: **the mind's own driver meets the noise interface**: continuous and zero at the start
almost surely (it is a level's driver), adapted (a limit of adapted drivers); its allowance is one
and its failure the exact chance of straying beyond it. -/
def ownDriver : NoiseDriver E.ground.μ E.ground.filtration (CoordinateIndex (Fin N) n T Λ) J where
  path := E.ownPath
  continuous := by
    filter_upwards [E.ownPath_eq, E.ownPath_ae_level,
      ae_all_iff.mpr fun k ↦ (E.level k).toNoise.noise.driver.continuous] with ω h1 h2 h3
    obtain ⟨k, hk⟩ := h2
    have he : (fun t ↦ E.ownPath t ω) = fun t ↦ (E.level k).toNoise.noise.driverPath t ω :=
      funext fun t ↦ funext fun c ↦ h1 k hk t c
    rw [he]
    exact h3 k
  zero := by
    filter_upwards [E.ownPath_eq, E.ownPath_ae_level,
      ae_all_iff.mpr fun k ↦ (E.level k).toNoise.noise.driver.zero] with ω h1 h2 h3
    obtain ⟨k, hk⟩ := h2
    funext c
    rw [h1 k hk 0 c]
    exact congrFun (h3 k) c
  adapted c t := by
    have h := fun k : ℕ ↦ (E.level k).toNoise.noise.driver.adapted c t
    let : MeasurableSpace Ω := E.ground.filtration t
    exact StronglyMeasurable.limUnder h
  allow _ _ := 1
  failure H _ := E.ground.μ.real {z | ¬ ∀ t, t ≤ H → ∀ i, |E.ownPath t z i| ≤ 1}
  stray _ _ _ := le_rfl

/-- 02.12: **the experiment on the mind's own noise, on every draw**: the admitted instance with its
ground, world and start, driven by the mind's own driver. -/
def own : NoiseExperiment Ω N n T Λ J (driverCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  mind := E.mind
  admission := E.admission
  ground := E.ground
  completed := E.completed
  world := E.world
  start := E.start
  noise := E.ownDriver
  trace_zero t z i l := by
    change E.ownPath t z _ = 0
    have h : (fun k : ℕ ↦ (E.level k).toNoise.noise.driverPath t z (.inr (.inr (.inr (i, l))))) =
        fun _ ↦ 0 := funext fun k ↦ (E.level k).toNoise.trace_zero t z i l
    unfold ownPath
    rw [h]
    exact tendsto_const_nhds.limUnder_eq

/-- **02.12: the run on its own noise, on every draw.** Almost surely some level's exit is at or
beyond the horizon, and then the run of the experiment on the mind's own driver is that level's
run, which through the horizon is the mind's run on its own noise (`OnOwnNoise`): the bridge's
state, physical, its noise the instance's amplitude at its own state, input and focus. -/
theorem own_run : ∀ᵐ ω ∂E.ground.μ, ∃ k : ℕ,
    (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
      E.own.data.toPhysicalNoiseData.globalData ω =
        (E.level k).toNoise.data.toPhysicalNoiseData.globalData ω ∧
      (E.level k).OnOwnNoise ω E.horizon := by
  have hown := fun k ↦ (E.level k).onOwnNoise_of_exit
  filter_upwards [E.ownPath_eq, E.ownPath_ae_level, ae_all_iff.mpr hown] with ω h1 h2 h3
  obtain ⟨k, hk⟩ := h2
  refine ⟨k, hk, ?_, h3 k E.horizon le_rfl hk⟩
  set S := E.own.data.toPhysicalNoiseData
  set S' := (E.level k).toNoise.data.toPhysicalNoiseData
  have hp : (fun t ↦ S.driver.path t ω) = fun t ↦ S'.driver.path t ω :=
    funext fun t ↦ funext fun c ↦ h1 k hk t c
  have h0 : S.driver.path 0 ω = S'.driver.path 0 ω := congrFun hp 0
  have hgood : S.Good ω ↔ S'.Good ω := by
    unfold PhysicalNoiseData.Good
    rw [hp, h0]
    exact Iff.rfl
  refine PhysicalGlobalData.ext_of rfl rfl ?_ ?_ rfl rfl
  · simp only [PhysicalNoiseData.globalData]
    by_cases hg : S'.Good ω
    · simp only [hg, hgood.mpr hg, dite_true]
      ext t : 1
      exact congrFun hp t
    · have hg' : ¬ S.Good ω := fun h ↦ hg (hgood.mp h)
      simp only [hg, hg', dite_false]
  · simp only [PhysicalNoiseData.globalData]
    by_cases hg : S'.Good ω
    · simp only [hg, hgood.mpr hg, ite_true]
      rfl
    · have hg' : ¬ S.Good ω := fun h ↦ hg (hgood.mp h)
      funext t h
      simp only [hg, hg', ite_false]

/-- **02.12: at the activity floor the global state is the run on the mind's own noise**: almost
surely, through the horizon, the run of the experiment on the mind's own driver is the bridge's
global state. -/
theorem own_globalState : ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon,
    ((E.own.data.toPhysicalNoiseData.globalData ω).path t).val = E.bridge.globalState t ω := by
  filter_upwards [E.own_run, E.bridge.globalState_eq] with ω h1 h2 t ht
  obtain ⟨k, hk, hG, hon⟩ := h1
  rw [hG, (hon.1 t ht).2, h2 k hk t]
  rfl

/-- 02.12: on a well-constructed draw, the run's driver is the mind's own driver. -/
theorem own_driver_eq {z : Ω} (hz : E.own.data.toPhysicalNoiseData.Good z) (t : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) :
    (E.own.data.toPhysicalNoiseData.globalData z).driver t c = E.ownPath t z c := by
  simp only [PhysicalNoiseData.globalData, hz, dite_true]
  rfl

/-- A common probability price at every truncation level transfers to
the own run because the probability of exit before the horizon tends to zero. -/
theorem probability_le_of_levels (A : Set Ω) (price : ℝ)
    (h : ∀ k : ℕ, E.ground.μ.real A ≤ price +
      E.ground.μ.real {ω | (E.bridge.level k).ownExit ω < E.horizon}) :
    E.ground.μ.real A ≤ price := by
  have hlim : Tendsto (fun k : ℕ ↦ E.ground.μ.real
      {ω | (E.bridge.level k).ownExit ω < E.horizon}) atTop (𝓝 0) := by
    have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp E.level_exit_tendsto
    simpa only [ENNReal.toReal_zero, measureReal_def, Function.comp_def] using he
  have he := ge_of_tendsto (hlim.const_add price) (Eventually.of_forall h)
  simpa only [add_zero] using he

/-- **The tail of a row of the mind's own driver.** If row `c` of the instance's amplitude has
squared size at most `G²` (`G > 0`) at every admissible argument (C1's global bound on the activity
rows serves), the own driver's coordinate `c` reaches `a > 0` in absolute value by `H` with chance
at most `2 exp(-a²/(2G²H))`: each level's driver has that tail, the own driver is a level's driver
off the event that the level's exit falls before the horizon, and that event's chance tends to zero
(`level_exit_tendsto`). -/
theorem own_tail (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ} (hG : 0 < G)
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ G ^ 2) (H : ℝ≥0)
    {a : ℝ} (ha : 0 < a) :
    E.ground.μ.real {ω | ∃ t ≤ H, a ≤ |E.ownPath t ω c|}
      ≤ 2 * Real.exp (-a ^ 2 / (2 * (G ^ 2 * H))) := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  apply E.probability_le_of_levels
  intro k
  have hsub : {ω | ∃ t ≤ H, a ≤ |E.ownPath t ω c|} ≤ᵐ[E.ground.μ]
        ({ω | ∃ t ≤ H, a ≤ |(E.level k).toNoise.noise.driverPath t ω c|} ∪
          {ω | (E.bridge.level k).ownExit ω < E.horizon} : Set Ω) := by
      filter_upwards [E.ownPath_eq] with ω hω hmem
      obtain ⟨t, ht, hta⟩ := hmem
      by_cases hkH : (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω
      · left
        exact ⟨t, ht, by rw [← hω k hkH t c]; exact hta⟩
      · right
        exact not_le.mp hkH
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans ?_)
  gcongr
  exact (E.level k).driver_tail c hG (fun z hz _ _ ↦ hrow z hz) H ha

end StateExperiment

end
end MindFormal
