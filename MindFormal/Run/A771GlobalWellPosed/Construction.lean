import MindFormal.Run.A771GlobalWellPosed.Levels
set_option linter.style.header false

/-!
02.12, G01: **the global run and its uniqueness.** Each truncation level of the bridge at a start
bound and a horizon solves the equation at every smaller level (`level_final_solves`, by
`final_solvesOwn` and `solvesOwn_of_withLevel`); the installed global state of that bridge is a
level's final state on almost every path (`global_state`), so it solves at every level of horizon
at most its own (`gRun_solves`). Exits recede: on almost every path, for every horizon, a large
enough level's own exit is beyond it (`exits_recede`, the path's bound and the world's common
bound). So two horizons' global states agree up to the smaller (`gRun_consistent`, by
`candidates_agree`); glued over horizons they give one run from each start bound (`mRun`), and
read at each path's start bound, one run from the start itself (`globalRun`), continuous on every
path, adapted and physical. A strong run on the mind's own noise (`IsOwnRun`) is one solving at
every level; the global run is one (`globalRun_isOwnRun`), and any two are indistinguishable
(`isOwnRun_unique`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {G : EquationGround Ω J} (S : EquationStart G N n T Λ)
  {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (hG : CompletedEquationGround G)
  (W : ConstructedWorld I G)

/-- **A truncation level's final state solves the equation at every smaller level.** -/
theorem level_final_solves (m K j H r : ℕ) (hH : H ≤ K) (hr : r ≤ j) :
    SolvesOwn (M := runLevel S A hG W H r) ((bridgeAt S A hG W m K).level j).finalStage.cont
      ((bridgeAt S A hG W m K).level j).finalStage.adapted
      (fun ω ↦ ((truncStart S m).state ω).val) := by
  have h := final_solvesOwn ((bridgeAt S A hG W m K).level j) rfl
  have hR : (0 : ℝ≥0) < 1 + j := by positivity
  exact solvesOwn_of_withLevel (M := runLevel S A hG W H r)
    ((bridgeAt S A hG W m K).level j).finalStage.cont
    ((bridgeAt S A hG W m K).level j).finalStage.adapted rfl (s := (truncStart S m).state)
    (hs := (truncStart S m).measurable) (hs2 := truncStart_sq S m) (H := K) (R := 1 + j)
    (U := 0 + j) (hR := hR) (by change (H : ℝ≥0) ≤ K; exact_mod_cast hH)
    (by change (r : ℝ≥0) + 1 ≤ 1 + j; rw [add_comm]; exact_mod_cast Nat.add_le_add_left hr 1)
    (by change (r : ℝ≥0) ≤ 0 + j; rw [zero_add]; exact_mod_cast hr) h

/-- C1 at the bridge's amplitude, read at every argument. -/
theorem bridgeAt_amp_bounds (m K : ℕ) :
    ∃ G Ka : ℝ≥0, (∀ a i k, |(bridgeAt S A hG W m K).amp a (.inr (.inl i)) k| ≤ G) ∧
      ∀ a, ‖(bridgeAt S A hG W m K).amp a‖ ≤ Ka * (1 + ‖a‖) := by
  obtain ⟨G', hG'⟩ := extendedAmplitude_activity_le A
  obtain ⟨Ka, hKa⟩ := extendedAmplitude_growth A
  exact ⟨G', Ka, hG', hKa⟩

open Classical in
/-- 02.12: **a version continuous on every path**: the process where its path is continuous, zero
elsewhere. -/
def contVersion (Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ) (t : ℝ≥0) (ω : Ω) :
    MindState (Fin N) n T Λ :=
  if Continuous fun s ↦ Z s ω then Z t ω else 0

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
theorem contVersion_continuous (Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ) (ω : Ω) :
    Continuous fun t ↦ contVersion Z t ω := by
  classical
  by_cases h : Continuous fun s ↦ Z s ω
  · simp [contVersion, h]
  · simp only [contVersion, h, ite_false]
    exact continuous_const

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
theorem contVersion_eq {Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ} {ω : Ω}
    (h : Continuous fun s ↦ Z s ω) (t : ℝ≥0) : contVersion Z t ω = Z t ω := by
  classical
  simp [contVersion, h]

omit [Fintype T] [Fintype Λ] [Fintype J] in
include hG in
/-- On the completed ground, the continuous version of an adapted process continuous almost
surely is adapted. -/
theorem contVersion_adapted {Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hZa : StronglyAdapted G.filtration Z) (hZc : ∀ᵐ ω ∂G.μ, Continuous fun s ↦ Z s ω) :
    StronglyAdapted G.filtration (contVersion Z) := by
  classical
  have hC : MeasurableSet[G.filtration 0] {ω | Continuous fun s ↦ Z s ω} := by
    have h0 : G.μ {ω | Continuous fun s ↦ Z s ω}ᶜ = 0 := ae_iff.mp hZc
    exact (hG _ h0).of_compl
  intro t
  have he : contVersion Z t = fun ω ↦ if ω ∈ {ω | Continuous fun s ↦ Z s ω} then Z t ω else 0 := by
    funext ω
    rfl
  rw [he]
  exact StronglyMeasurable.ite ((G.filtration.mono zero_le) _ hC) (hZa t) stronglyMeasurable_const

/-- 02.12: **the global state of the bridge at start bound `m` and horizon `K`**, continuous on
every path. -/
def gRun (m K : ℕ) : ℝ≥0 → Ω → MindState (Fin N) n T Λ :=
  contVersion (bridgeAt S A hG W m K).globalState

theorem gRun_continuous (m K : ℕ) (ω : Ω) : Continuous fun t ↦ gRun S A hG W m K t ω :=
  contVersion_continuous _ ω

theorem gRun_spec (m K : ℕ) :
    StronglyAdapted G.filtration (gRun S A hG W m K) ∧
      ∀ᵐ ω ∂G.μ, ∀ k : ℕ, (K : WithTop ℝ≥0) ≤ ((bridgeAt S A hG W m K).level k).ownExit ω →
        ∀ t, gRun S A hG W m K t ω = ((bridgeAt S A hG W m K).level k).finalStage.state t ω := by
  obtain ⟨G', Ka, hG', hKa⟩ := bridgeAt_amp_bounds S A hG W m K
  obtain ⟨hadp, hae⟩ := (bridgeAt S A hG W m K).global_state hG' hKa
  have hcont : ∀ᵐ ω ∂G.μ, Continuous fun s ↦ (bridgeAt S A hG W m K).globalState s ω := by
    filter_upwards [hae] with ω ⟨_, _, _, hc, _⟩ using hc
  refine ⟨contVersion_adapted hG hadp hcont, ?_⟩
  filter_upwards [hcont, (bridgeAt S A hG W m K).globalState_eq] with ω hc heq k hk t
  rw [gRun, contVersion_eq hc]
  exact heq k hk t

/-- **The global state at horizon `K` solves the equation at every level of horizon at most
`K`**, from the start bound. -/
theorem gRun_solves (m K H r : ℕ) (hH : H ≤ K) :
    SolvesOwn (M := runLevel S A hG W H r) (gRun_continuous S A hG W m K)
      (gRun_spec S A hG W m K).1 (fun ω ↦ ((truncStart S m).state ω).val) := by
  obtain ⟨G', Ka, hG', hKa⟩ := bridgeAt_amp_bounds S A hG W m K
  set B := bridgeAt S A hG W m K
  have hex := (B.global_state hG' hKa).2
  have hmono : ∀ᵐ ω ∂G.μ, ∀ k k' : ℕ, k ≤ k' →
      (B.level k).ownExit ω ≤ (B.level k').ownExit ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun k' ↦ by
      by_cases hkk : k ≤ k'
      · filter_upwards [B.level_agree hkk] with ω h _ using h.2.2.1
      · exact Eventually.of_forall fun ω h ↦ absurd h hkk
  refine solvesOwn_of_cover (M := runLevel S A hG W H r) (gRun_continuous S A hG W m K)
    (gRun_spec S A hG W m K).1
    (A := fun j ↦ {ω | ∀ t, gRun S A hG W m K t ω = (B.level (j + r)).finalStage.state t ω})
    ?_ fun j ↦ ?_
  · filter_upwards [hex, hmono, (gRun_spec S A hG W m K).2] with ω ⟨k, hk, _⟩ hm hg
    exact ⟨k, hg (k + r) (hk.trans (hm k (k + r) (Nat.le_add_right k r)))⟩
  · exact solvesOwn_on (M := runLevel S A hG W H r) (gRun_continuous S A hG W m K)
      (gRun_spec S A hG W m K).1 (B.level (j + r)).finalStage.cont
      (B.level (j + r)).finalStage.adapted (fun ω hω t _ ↦ hω t) (fun _ _ ↦ rfl)
      (level_final_solves S A hG W m K (j + r) H r hH (Nat.le_add_left r j))

/-- **The exits recede**: almost surely, for every horizon, at every large enough level the own
exit of a process continuous on every path is at or beyond the horizon: its path is bounded there,
and its world input along its own action record is bounded there by the world's common bound. -/
theorem exits_recede {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) :
    ∀ᵐ ω ∂G.μ, ∀ H : ℕ, ∃ r₀ : ℕ, ∀ r, r₀ ≤ r →
      (H : WithTop ℝ≥0) ≤ ownExit (runLevel S A hG W H r) hX ω := by
  filter_upwards [W.causal.common_bound] with ω hb H
  set L0 := runLevel S A hG W H 0
  obtain ⟨U, -, hU⟩ := hb (procRecord L0.reads L0.pause L0.pause_pos hX (H : ℝ≥0) ω false)
    (pathRecord_chronological _ _ _ _ _ _) H (Nat.cast_nonneg H)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (H : ℝ≥0))).exists_bound_of_continuousOn
    (hX ω).continuousOn
  refine ⟨max ⌈U⌉₊ ⌈C⌉₊, fun r hr ↦ le_min ?_ ?_⟩
  · change (H : WithTop ℝ≥0) ≤ exitTime X ((r : ℝ≥0) + 1) ω
    by_contra hlt
    have hne : exitTime X ((r : ℝ≥0) + 1) ω ≠ ⊤ := ne_top_of_lt (not_le.mp hlt)
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt' : e < (H : ℝ≥0) := by
      have := not_le.mp hlt
      rw [← he] at this
      exact WithTop.coe_lt_coe.mp this
    obtain ⟨s, hs, hR⟩ := (exitTime_le_iff (hX ω) e).mp (le_of_eq he.symm)
    have hb' := hC s ⟨zero_le, (hs.trans hlt'.le)⟩
    have hCr : C ≤ r := (Nat.le_ceil C).trans (by exact_mod_cast le_of_max_le_right hr)
    push_cast at hR
    linarith
  · refine (le_clampExit_iff_input _ hX).mpr (Eventually.of_forall fun s hs ↦ ?_)
    have hsH : (s : ℝ) ∈ Icc (0 : ℝ) H := ⟨s.coe_nonneg, by exact_mod_cast hs.2⟩
    have hUr : U ≤ r := (Nat.le_ceil U).trans (by exact_mod_cast le_of_max_le_left hr)
    exact (hU s hsH).trans hUr

/-- **The global states at two horizons agree up to the smaller.** -/
theorem gRun_consistent (m K K' : ℕ) (hKK : K ≤ K') :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ (K : ℝ≥0), gRun S A hG W m K t ω = gRun S A hG W m K' t ω := by
  have h : ∀ r : ℕ, ∀ᵐ ω ∂G.μ, ‖((truncStart S m).state ω).val‖ ≤ (r : ℝ≥0) + 1 →
      ∀ t : ℝ≥0, t ≤ (K : ℝ≥0) → (t : WithTop ℝ≥0) ≤
        min (ownExit (runLevel S A hG W K r) (gRun_continuous S A hG W m K) ω)
          (ownExit (runLevel S A hG W K r) (gRun_continuous S A hG W m K') ω) →
        gRun S A hG W m K t ω = gRun S A hG W m K' t ω := fun r ↦
    candidates_agree (M := runLevel S A hG W K r) (gRun_continuous S A hG W m K)
      (gRun_spec S A hG W m K).1 (gRun_continuous S A hG W m K') (gRun_spec S A hG W m K').1
      (truncStart S m).measurable.stronglyMeasurable (gRun_solves S A hG W m K K r le_rfl)
      (gRun_solves S A hG W m K' K r hKK)
  filter_upwards [ae_all_iff.mpr h, exits_recede S A hG W (gRun_continuous S A hG W m K),
    exits_recede S A hG W (gRun_continuous S A hG W m K')] with ω hω e1 e2 t ht
  obtain ⟨r1, hr1⟩ := e1 K
  obtain ⟨r2, hr2⟩ := e2 K
  set r := max (max r1 r2) m
  have hnorm : ‖((truncStart S m).state ω).val‖ ≤ (r : ℝ≥0) + 1 := by
    refine (norm_truncStart_le S m ω).trans ?_
    have : (m : ℝ) ≤ r := by exact_mod_cast le_max_right _ _
    push_cast
    linarith
  exact hω r hnorm t ht (le_min ((WithTop.coe_le_coe.mpr ht).trans
    (hr1 r ((le_max_left _ _).trans (le_max_left _ _))))
    ((WithTop.coe_le_coe.mpr ht).trans (hr2 r ((le_max_right _ _).trans (le_max_left _ _)))))

/-- 02.12: **the run from start bound `m` on all times**: at time `t`, the global state at horizon
`⌊t⌋ + 1`, continuous on every path. -/
def mRun (m : ℕ) : ℝ≥0 → Ω → MindState (Fin N) n T Λ :=
  contVersion fun t ω ↦ gRun S A hG W m (⌊t⌋₊ + 1) t ω

theorem mRun_continuous (m : ℕ) (ω : Ω) : Continuous fun t ↦ mRun S A hG W m t ω :=
  contVersion_continuous _ ω

theorem mRun_spec (m : ℕ) :
    StronglyAdapted G.filtration (mRun S A hG W m) ∧
      ∀ᵐ ω ∂G.μ, ∀ K : ℕ, ∀ t ≤ (K : ℝ≥0), mRun S A hG W m t ω = gRun S A hG W m K t ω := by
  have hcons : ∀ᵐ ω ∂G.μ, ∀ K K' : ℕ, K ≤ K' → ∀ t ≤ (K : ℝ≥0),
      gRun S A hG W m K t ω = gRun S A hG W m K' t ω :=
    ae_all_iff.mpr fun K ↦ ae_all_iff.mpr fun K' ↦ by
      by_cases hKK : K ≤ K'
      · filter_upwards [gRun_consistent S A hG W m K K' hKK] with ω h _ using h
      · exact Eventually.of_forall fun ω h ↦ absurd h hKK
  set g : ℝ≥0 → Ω → MindState (Fin N) n T Λ := fun t ω ↦ gRun S A hG W m (⌊t⌋₊ + 1) t ω
  have heq : ∀ᵐ ω ∂G.μ, ∀ K : ℕ, ∀ t ≤ (K : ℝ≥0), g t ω = gRun S A hG W m K t ω := by
    filter_upwards [hcons] with ω hω K t ht
    have ht0 : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ≥0) := by
      push_cast
      exact (Nat.lt_floor_add_one t).le
    rcases le_total (⌊t⌋₊ + 1) K with h | h
    · exact hω _ _ h t ht0
    · exact (hω _ _ h t ht).symm
  have hcont : ∀ᵐ ω ∂G.μ, Continuous fun t ↦ g t ω := by
    filter_upwards [heq] with ω hω
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    have hK : t₀ < ((⌊t₀⌋₊ + 2 : ℕ) : ℝ≥0) := by
      push_cast
      linarith [Nat.lt_floor_add_one t₀]
    refine ((gRun_continuous S A hG W m (⌊t₀⌋₊ + 2) ω).continuousAt).congr ?_
    filter_upwards [Iio_mem_nhds hK] with t ht
    exact (hω _ t ht.le).symm
  have hadp : StronglyAdapted G.filtration g := fun t ↦ (gRun_spec S A hG W m (⌊t⌋₊ + 1)).1 t
  refine ⟨contVersion_adapted hG hadp hcont, ?_⟩
  filter_upwards [heq, hcont] with ω hω hc K t ht
  rw [mRun, contVersion_eq hc]
  exact hω K t ht

theorem mRun_solves (m H r : ℕ) :
    SolvesOwn (M := runLevel S A hG W H r) (mRun_continuous S A hG W m) (mRun_spec S A hG W m).1
      (fun ω ↦ ((truncStart S m).state ω).val) := by
  refine solvesOwn_of_cover (M := runLevel S A hG W H r) (mRun_continuous S A hG W m)
    (mRun_spec S A hG W m).1
    (A := fun _ ↦ {ω | ∀ t ≤ (H : ℝ≥0), mRun S A hG W m t ω = gRun S A hG W m H t ω})
    ?_ fun _ ↦ ?_
  · filter_upwards [(mRun_spec S A hG W m).2] with ω hω using ⟨0, hω H⟩
  · exact solvesOwn_on (M := runLevel S A hG W H r) (mRun_continuous S A hG W m)
      (mRun_spec S A hG W m).1 (gRun_continuous S A hG W m H) (gRun_spec S A hG W m H).1
      (fun ω hω t ht ↦ hω t ht) (fun _ _ ↦ rfl) (gRun_solves S A hG W m H H r le_rfl)

/-- 02.12: the start bound of a path: the ceiling of its start's size. -/
def startBound (ω : Ω) : ℕ := ⌈‖(S.state ω).val‖⌉₊

/-- **02.12, G01: the global run**: on each path, the run from its start bound. -/
def globalRun (t : ℝ≥0) (ω : Ω) : MindState (Fin N) n T Λ :=
  mRun S A hG W (startBound S ω) t ω

theorem globalRun_continuous (ω : Ω) : Continuous fun t ↦ globalRun S A hG W t ω :=
  mRun_continuous S A hG W _ ω

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- A function read at a measurable index of countably many measurable functions is measurable. -/
theorem measurable_comp_index {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) {g : α → ℕ} (hg : Measurable g) :
    Measurable fun x ↦ f (g x) x :=
  (measurable_from_prod_countable_left (f := fun p : α × ℕ ↦ f p.2 p.1) fun k ↦ hf k).comp
    (measurable_id.prodMk hg)

theorem globalRun_adapted : StronglyAdapted G.filtration (globalRun S A hG W) := by
  intro t
  have hb : Measurable[G.filtration t] (startBound S) :=
    (Nat.measurable_ceil.comp (continuous_norm.measurable.comp S.measurable)).mono
      (G.filtration.mono zero_le) le_rfl
  exact (measurable_comp_index (mα := G.filtration t) (f := fun k ↦ mRun S A hG W k t)
    (fun k ↦ ((mRun_spec S A hG W k).1 t).measurable) hb).stronglyMeasurable

theorem globalRun_solves (H r : ℕ) :
    SolvesOwn (M := runLevel S A hG W H r) (globalRun_continuous S A hG W)
      (globalRun_adapted S A hG W) (fun ω ↦ (S.state ω).val) := by
  refine solvesOwn_of_cover (M := runLevel S A hG W H r) (globalRun_continuous S A hG W)
    (globalRun_adapted S A hG W) (A := fun k ↦ {ω | startBound S ω = k})
    (Eventually.of_forall fun ω ↦ ⟨_, rfl⟩) fun k ↦ ?_
  refine solvesOwn_on (M := runLevel S A hG W H r) (globalRun_continuous S A hG W)
    (globalRun_adapted S A hG W) (mRun_continuous S A hG W k) (mRun_spec S A hG W k).1
    (fun ω hω t _ ↦ ?_) (fun ω hω ↦ ?_) (mRun_solves S A hG W k H r)
  · change mRun S A hG W (startBound S ω) t ω = _
    rw [show startBound S ω = k from hω]
  · have hk : ‖(S.state ω).val‖ ≤ k := by
      rw [← show startBound S ω = k from hω]
      exact Nat.le_ceil _
    change (S.state ω).val = ((truncStart S k).state ω).val
    rw [truncStart_eq S hk]

/-- **02.12, G01: a strong run of the admitted mind on its own noise**, from the start: a process
with continuous paths, adapted to the ground's filtration, solving the mind's equation on its own
records at every level (`SolvesOwn` at `runLevel H r`: horizon `H`, radius `r + 1`, clamp `r`):
starting at the start, and up to its own exit from the level's ball and clamp and the level's
horizon, the activity-floor reflection of the start plus the drift integral plus the integral
against the ground's sources of the mind's drift and amplitude read at its own state, its world
input along its own action record and its own focus pulse. The drift and amplitude are the
instance's as the installed bridge reads them at every argument (`assembledDrift` on real
coordinates, `EquationInstance.extendedAmplitude`); on physical states, nonnegative inputs and
binary focus they are the instance's own, so every physical solution of the equations is such a
run, and the class may contain more. -/
structure IsOwnRun (X : ℝ≥0 → Ω → MindState (Fin N) n T Λ) : Prop where
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  adapted : StronglyAdapted G.filtration X
  solves : ∀ H r : ℕ, SolvesOwn (M := runLevel S A hG W H r) continuous adapted
    fun ω ↦ (S.state ω).val

theorem globalRun_isOwnRun : IsOwnRun S A hG W (globalRun S A hG W) :=
  ⟨globalRun_continuous S A hG W, globalRun_adapted S A hG W, globalRun_solves S A hG W⟩

/-- **02.12, G01: strong uniqueness**: two strong runs on the mind's own noise from the start are
indistinguishable. -/
theorem isOwnRun_unique {X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (h : IsOwnRun S A hG W X)
    (h' : IsOwnRun S A hG W X') : ∀ᵐ ω ∂G.μ, ∀ t, X t ω = X' t ω := by
  have hag : ∀ H r : ℕ, ∀ᵐ ω ∂G.μ, ‖(S.state ω).val‖ ≤ (r : ℝ≥0) + 1 → ∀ t : ℝ≥0,
      t ≤ (H : ℝ≥0) → (t : WithTop ℝ≥0) ≤ min (ownExit (runLevel S A hG W H r) h.continuous ω)
        (ownExit (runLevel S A hG W H r) h'.continuous ω) → X t ω = X' t ω := fun H r ↦
    candidates_agree (M := runLevel S A hG W H r) h.continuous h.adapted h'.continuous h'.adapted
      S.measurable.stronglyMeasurable (h.solves H r) (h'.solves H r)
  filter_upwards [ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun r ↦ hag H r,
    exits_recede S A hG W h.continuous, exits_recede S A hG W h'.continuous] with ω hω e1 e2 t
  set H := ⌈t⌉₊
  have htH : t ≤ (H : ℝ≥0) := Nat.le_ceil t
  obtain ⟨r1, hr1⟩ := e1 H
  obtain ⟨r2, hr2⟩ := e2 H
  set r := max (max r1 r2) ⌈‖(S.state ω).val‖⌉₊
  have hnorm : ‖(S.state ω).val‖ ≤ (r : ℝ≥0) + 1 := by
    have h1 : ‖(S.state ω).val‖ ≤ (⌈‖(S.state ω).val‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈‖(S.state ω).val‖⌉₊ : ℝ) ≤ r := by exact_mod_cast le_max_right _ _
    push_cast
    linarith
  exact hω H r hnorm t htH (le_min ((WithTop.coe_le_coe.mpr htH).trans
    (hr1 r ((le_max_left _ _).trans (le_max_left _ _))))
    ((WithTop.coe_le_coe.mpr htH).trans (hr2 r ((le_max_right _ _).trans (le_max_left _ _)))))

/-- **The global run is physical**: almost surely its activity and traces are nonnegative at
every time. -/
theorem globalRun_physical : ∀ᵐ ω ∂G.μ, ∀ t, PhysicalMindState (globalRun S A hG W t ω) := by
  have hphys : ∀ m K : ℕ, ∀ᵐ ω ∂G.μ, ∀ t ≤ (K : ℝ≥0),
      PhysicalMindState (gRun S A hG W m K t ω) := by
    intro m K
    obtain ⟨G', Ka, hG', hKa⟩ := bridgeAt_amp_bounds S A hG W m K
    set B := bridgeAt S A hG W m K
    have hlev : ∀ᵐ ω ∂G.μ, ∀ j : ℕ, ∀ a ≤ (B.level j).horizon,
        (a : WithTop ℝ≥0) ≤ (B.level j).ownExit ω → ∀ t ≤ a,
          PhysicalMindState ((B.level j).finalStage.state t ω) :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [(B.level j).run_is_state_exit rfl] with ω hω a ha hae t ht
        exact (hω a ha hae t ht).1
    filter_upwards [(B.global_state hG' hKa).2, (gRun_spec S A hG W m K).2, hlev]
      with ω ⟨k, hk, _⟩ hg hl t ht
    rw [hg k hk t]
    exact hl k K le_rfl hk t ht
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun K ↦ hphys m K,
    ae_all_iff.mpr fun m ↦ (mRun_spec S A hG W m).2] with ω hp hm t
  change PhysicalMindState (mRun S A hG W (startBound S ω) t ω)
  rw [hm (startBound S ω) ⌈t⌉₊ t (Nat.le_ceil t)]
  exact hp _ _ t (Nat.le_ceil t)

end
end MindFormal.A771GlobalWellPosed
