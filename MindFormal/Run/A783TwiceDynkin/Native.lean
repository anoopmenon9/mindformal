import MindFormal.Run.A783TwiceDynkin.Merge
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Run.A674GeneralNoise.Continuation
set_option linter.style.header false

/-! **The native complete experiment as a semimartingale on a window.** A stopped native
equation of member `a` is the start, plus the drift integral and the floor push (one continuous
finite-variation part), plus the integrals of its native rows against the original sources: the
installed C² Itô objects of the complete continuation (`A595Trade.windowState`,
`A595Trade.windowFV`), assembled as a `Semimartingale`. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The coordinates of member `a`. -/
abbrev Coord (N n : A → ℕ) (V Λ : A → Type*) (a : A) :=
  CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)

/-- **A native window of member `a` as a semimartingale.** -/
def windowSemimartingale (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) {T : ℝ≥0}
    (w : E.observed.EquationWindow hB T) (a : A) :
    Semimartingale (I := Coord N n V Λ a) hB T where
  X := A595Trade.windowState E w a
  adapted := A595Trade.windowState_adapted E w a
  continuous := A595Trade.windowState_continuous E w a
  start := E.observed.path a 0
  start_measurable := ((E.observed.adapted a 0).mono (ℱ.le 0)).measurable
  fv := fun i ↦ A595Trade.windowFV E w a i
  fv_adapted := A595Trade.windowFV_adapted E w hnull a
  fv_continuous := A595Trade.windowFV_continuous E w a
  fv_bv := A595Trade.windowFV_variation E w a
  rows := w.rows a
  decomposition := A595Trade.window_decomposition E w a

omit [Countable J] in
theorem windowSemimartingale_X (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
    {T : ℝ≥0} (w : E.observed.EquationWindow hB T) (a : A) (s : ℝ≥0) (ω : Ω) :
    (windowSemimartingale E hnull w a).X s ω = E.observed.path a (min s (w.time ω)) ω := by
  change E.observed.path a (min (min s T) (w.time ω)) ω = _
  rw [min_assoc, min_eq_right (w.time_le ω)]

section focus
variable {r : ObservedContinuation μ ℱ A N n V Λ J} (a : A)
  {U : Set (MindState (Fin (N a)) (n a) (V a) (Λ a))}

omit [Countable J] [IsProbabilityMeasure μ] in
/-- **No focus record while every focus guard is negative**: a focus record at a time when the
path is physical and in `U`, where every focus guard is negative, is impossible. -/
theorem no_focus_record
    (hguard : ∀ x : PhysicalState (N a) (n a) (V a) (Λ a), x.val ∈ U →
      ∀ i, (r.member a).reads.guards true x i < 0)
    {H : ℝ≥0} {ω : Ω} (k : ℕ) (i : Fin (N a))
    (hk : ((r.records H ω a true).val.val k).2 = Sum.inl i)
    (hU : r.path a (((r.records H ω a true).val.val k).1).toNNReal ω ∈ U)
    (hph : PhysicalMindState (r.path a (((r.records H ω a true).val.val k).1).toNNReal ω)) :
    False := by
  rw [r.native_record_slot] at hk hU hph
  cases he : (r.nativeSearch H ω a true k).event with
  | none => simp [he, emptyActionSlot] at hk
  | some p =>
    simp only [he, Sum.inl.injEq] at hk hU hph
    have ht := (r.nativeSearch H ω a true k).attained p.1 p.2 he
    have h0 : 0 ≤ p.1 := (r.release a ω true).coe_nonneg.trans ((le_max_right _ _).trans ht.1)
    have hg := ht.2.2
    simp only [ObservedContinuation.nativeGuard] at hg
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨h0, ht.2.1⟩] at hg
    have hx : (retractPath (processPath (r.continuous a) H ω)) ⟨p.1, h0, ht.2.1⟩ =
        ⟨r.path a p.1.toNNReal ω, hph⟩ := Subtype.ext (physicalRetract_of_physical hph)
    rw [hx, hk] at hg
    exact absurd hg (not_le.mpr (hguard _ hU i))

omit [Countable J] [IsProbabilityMeasure μ] in
/-- **The focus pulse on a window with negative focus guards is the pulse of the records up to the
cut.** While the path is physical and in `U` on `[c, t]`, no focus record falls in `(c, t]`, so the
pulse at `t` is read from the records at the cut alone. -/
theorem rawMode_window
    (hguard : ∀ x : PhysicalState (N a) (n a) (V a) (Λ a), x.val ∈ U →
      ∀ i, (r.member a).reads.guards true x i < 0)
    {ω : Ω} {c t : ℝ≥0} (hct : c ≤ t)
    (hU : ∀ s, c ≤ s → s ≤ t → r.path a s ω ∈ U ∧ PhysicalMindState (r.path a s ω)) :
    r.rawMode t ω a = residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
      (r.records c ω a true).val t := by
  set H : ℝ≥0 := (⌈t⌉₊ : ℝ≥0)
  have htH : t ≤ H := Nat.le_ceil t
  change residualPulse (r.pulseRemaining a ω) ((r.member a).pause true)
    (r.records ⌈t⌉₊ ω a true).val t = _
  rw [r.records_prefix (hct.trans htH) ω a]
  set h := (r.records H ω a true).val
  have hch : ChronologicalHistory h := (r.records H ω a true).property
  have hp : historyPulse ((r.member a).pause true) (censorHistory c h) t =
      historyPulse ((r.member a).pause true) h t := by
    funext i
    have hiff : (∃ k, ((censorHistory c h).val k).2 = Sum.inl i ∧
        ((censorHistory c h).val k).1 ≤ t ∧
          (t : ℝ) < ((censorHistory c h).val k).1 + (r.member a).pause true) ↔
        (∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧
          (t : ℝ) < (h.val k).1 + (r.member a).pause true) := by
      constructor
      · rintro ⟨k, h1, h2, h3⟩
        rw [censorHistory_val] at h1 h2 h3
        split_ifs at h1 h2 h3 with hle
        · exact ⟨k, h1, h2, h3⟩
        · simp [emptyActionSlot] at h1
      · rintro ⟨k, h1, h2, h3⟩
        refine ⟨k, ?_⟩
        have h0 : 0 ≤ (h.val k).1 := hch.1 k i h1
        have hle : slotTime (h.val k) ≤ (c : WithTop ℝ≥0) := by
          by_contra hgt
          push Not at hgt
          have hgt' : c < (h.val k).1.toNNReal := WithTop.coe_lt_coe.mp hgt
          have hst : (h.val k).1.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr h2
          obtain ⟨hUk, hph⟩ := hU _ hgt'.le hst
          exact no_focus_record a hguard k i h1 hUk hph
        rw [censorHistory_val, ite_eq_left hle]
        exact ⟨h1, h2, h3⟩
    unfold historyPulse
    split_ifs with H1 H2 H2
    · rfl
    · exact absurd (hiff.mp H1) H2
    · exact absurd (hiff.mpr H2) H1
    · rfl
  change residualPulse _ _ h t = residualPulse _ _ (censorHistory c h) t
  unfold residualPulse
  rw [hp]

end focus

section cut
variable (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) {T : ℝ≥0}
  (w : E.observed.EquationWindow hB T) (a : A)

/-- The move of the state from the cut, frozen before it. -/
def stateMove (c : ℝ≥0) (s : ℝ≥0) (ω : Ω) : Coord N n V Λ a → ℝ :=
  fun i ↦ (windowSemimartingale E hnull w a).X (max s c) ω i -
    (windowSemimartingale E hnull w a).X c ω i

/-- The move of the noise part from the cut, frozen before it. -/
def noiseMove (c : ℝ≥0) (s : ℝ≥0) (ω : Ω) : Coord N n V Λ a → ℝ :=
  fun i ↦ stateMove E hnull w a c s ω i -
    ((windowSemimartingale E hnull w a).fv i (max s c) ω -
      (windowSemimartingale E hnull w a).fv i c ω)

omit [Countable J] in
theorem stateMove_continuous (c : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ stateMove E hnull w a c s ω := by
  have h := (windowSemimartingale E hnull w a).continuous ω
  exact continuous_pi fun i ↦ (((continuous_apply i).comp h).comp
    (continuous_id.max continuous_const)).sub continuous_const

omit [Countable J] in
theorem noiseMove_continuous (c : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ noiseMove E hnull w a c s ω := by
  have hf := fun i ↦ (windowSemimartingale E hnull w a).fv_continuous i ω
  refine continuous_pi fun i ↦ ?_
  exact ((continuous_apply i).comp (stateMove_continuous E hnull w a c ω)).sub
    (((hf i).comp (continuous_id.max continuous_const)).sub continuous_const)

omit [Countable J] in
theorem stateMove_adapted (c : ℝ≥0) : StronglyAdapted ℱ (stateMove E hnull w a c) := by
  intro s
  by_cases hsc : s ≤ c
  · have h0 : stateMove E hnull w a c s = fun _ ↦ 0 := by
      funext ω i
      simp only [stateMove, max_eq_right hsc, sub_self, Pi.zero_apply]
    rw [h0]
    exact stronglyMeasurable_const
  · push Not at hsc
    have h1 := (windowSemimartingale E hnull w a).adapted s
    have h2 := ((windowSemimartingale E hnull w a).adapted c).mono (ℱ.mono hsc.le)
    have he : stateMove E hnull w a c s = fun ω ↦
        (windowSemimartingale E hnull w a).X s ω - (windowSemimartingale E hnull w a).X c ω := by
      funext ω i
      simp only [stateMove, max_eq_left hsc.le, Pi.sub_apply]
    rw [he]
    exact h1.sub h2

omit [Countable J] in
theorem noiseMove_adapted (c : ℝ≥0) : StronglyAdapted ℱ (noiseMove E hnull w a c) := by
  intro s
  by_cases hsc : s ≤ c
  · have h0 : noiseMove E hnull w a c s = fun _ ↦ 0 := by
      funext ω i
      simp only [noiseMove, stateMove, max_eq_right hsc, sub_self, Pi.zero_apply]
    rw [h0]
    exact stronglyMeasurable_const
  · push Not at hsc
    have hX := stateMove_adapted E hnull w a c s
    have hf : StronglyMeasurable[ℱ s] fun ω (i : Coord N n V Λ a) ↦
        (windowSemimartingale E hnull w a).fv i (max s c) ω -
          (windowSemimartingale E hnull w a).fv i c ω := by
      have hm : Measurable[ℱ s] fun ω (i : Coord N n V Λ a) ↦
          (windowSemimartingale E hnull w a).fv i (max s c) ω -
            (windowSemimartingale E hnull w a).fv i c ω := by
        refine @Measurable.of_eval Ω (Coord N n V Λ a) (fun _ ↦ ℝ) (ℱ s) _ _ fun i ↦ ?_
        rw [max_eq_left hsc.le]
        exact (((windowSemimartingale E hnull w a).fv_adapted i s).sub
          (((windowSemimartingale E hnull w a).fv_adapted i c).mono (ℱ.mono hsc.le))).measurable
      exact hm.stronglyMeasurable
    exact hX.sub hf

theorem coe_untopD_of_ne_top {x : WithTop ℝ≥0} (h : x ≠ ⊤) (d : ℝ≥0) :
    ((x.untopD d : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd rfl h
  | coe y => rw [WithTop.untopD_coe]

/-- The first of the state's `δ`-move, the noise part's `b`-move, the native window's end and
`c + m`, after the cut (a value in `WithTop`, always finite). -/
def firstExit (c m δ b : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min (min (exitTime (stateMove E hnull w a c) δ ω) (exitTime (noiseMove E hnull w a c) b ω))
    ((min (w.time ω) (c + m) : ℝ≥0) : WithTop ℝ≥0)

omit [Countable J] in
theorem firstExit_ne_top (c m δ b : ℝ≥0) (ω : Ω) : firstExit E hnull w a c m δ b ω ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)

omit [Countable J] in
theorem firstExit_stopping (c m δ b : ℝ≥0) :
    IsStoppingTime ℱ (firstExit E hnull w a c m δ b) := by
  have h1 := isStoppingTime_exitTime (stateMove_adapted E hnull w a c)
    (stateMove_continuous E hnull w a c) δ
  have h2 := isStoppingTime_exitTime (noiseMove_adapted E hnull w a c)
    (noiseMove_continuous E hnull w a c) b
  have h3 : IsStoppingTime ℱ (fun ω ↦ ((min (w.time ω) (c + m) : ℝ≥0) : WithTop ℝ≥0)) := by
    have := w.stopping.min (const_stopping (Ω := Ω) (ℱ := ℱ) (c + m))
    convert this using 1
  exact (h1.min h2).min h3

/-- **The window's end**: on the preparation event `P`, the first exit after the cut (at least
the cut); the cut itself elsewhere. -/
def cutEnd (c m δ b : ℝ≥0) (P : Set Ω) (ω : Ω) : ℝ≥0 := by
  classical
  exact if ω ∈ P then max c ((firstExit E hnull w a c m δ b ω).untopD (c + m)) else c

omit [Countable J] in
theorem cutEnd_stopping (c m δ b : ℝ≥0) {P : Set Ω} (hP : MeasurableSet[ℱ c] P) :
    IsStoppingTime ℱ (fun ω ↦ (cutEnd E hnull w a c m δ b P ω : WithTop ℝ≥0)) := by
  classical
  intro s
  by_cases hsc : (s : WithTop ℝ≥0) < c
  · have he : {ω | (cutEnd E hnull w a c m δ b P ω : WithTop ℝ≥0) ≤ s} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      refine lt_of_lt_of_le hsc (WithTop.coe_le_coe.mpr ?_)
      unfold cutEnd
      split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    rw [he]
    exact @MeasurableSet.empty Ω (ℱ s)
  · push Not at hsc
    have hcs : c ≤ s := WithTop.coe_le_coe.mp hsc
    have he : {ω | (cutEnd E hnull w a c m δ b P ω : WithTop ℝ≥0) ≤ s} =
        Pᶜ ∪ (P ∩ {ω | firstExit E hnull w a c m δ b ω ≤ s}) := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
      unfold cutEnd
      by_cases hω : ω ∈ P
      · simp only [hω, ite_true, not_true_eq_false, true_and, false_or, WithTop.coe_le_coe,
          max_le_iff, hcs]
        rw [← WithTop.coe_le_coe, coe_untopD_of_ne_top (firstExit_ne_top E hnull w a c m δ b ω)]
      · simp only [hω, ite_false, not_false_eq_true, true_or, iff_true, WithTop.coe_le_coe]
        exact hcs
    rw [he]
    exact (ℱ.mono hcs P hP).compl.union ((ℱ.mono hcs P hP).inter
      (firstExit_stopping E hnull w a c m δ b s))

end cut

/-- **The local protocol of member `a` after the cut `c`, for `m` units of time**: the world's
response to every history is one constant input there; the preparation event `P`, known at the
cut, holds the state in the compact `K` and the focus pulse of the records up to the cut at the
binary `mode` throughout; `U` holds the `δ`-neighborhood of `K`, is compact and physical, and
every focus guard is negative on it. -/
structure Protocol (a : A) (c m : ℝ≥0) where
  input : Fin (N a) → ℝ
  input_nonneg : 0 ≤ input
  input_const : ∀ t, c ≤ t → t ≤ c + m → ∀ h ω, E.receipts.emit t h ω a = input
  mode : Fin (N a) → ℝ
  mode_binary : ∀ i, mode i ∈ ({0, 1} : Set ℝ)
  P : Set Ω
  P_measurable : MeasurableSet[ℱ c] P
  K : Set (MindState (Fin (N a)) (n a) (V a) (Λ a))
  U : Set (MindState (Fin (N a)) (n a) (V a) (Λ a))
  δ : ℝ≥0
  δ_pos : 0 < δ
  K_compact : IsCompact K
  U_compact : IsCompact U
  margin : ∀ x ∈ K, ∀ y, dist y x ≤ δ → y ∈ U
  physical : ∀ x ∈ U, PhysicalMindState x
  guard : ∀ x : PhysicalState (N a) (n a) (V a) (Λ a), x.val ∈ U →
    ∀ i, (E.observed.member a).reads.guards true x i < 0
  prep_state : ∀ ω ∈ P, E.observed.path a c ω ∈ K
  prep_pulse : ∀ ω ∈ P, ∀ t, c ≤ t → t ≤ c + m →
    residualPulse (E.observed.pulseRemaining a ω) ((E.observed.member a).pause true)
      (E.observed.records c ω a true).val t = mode

variable {E} {a : A} {c m : ℝ≥0}

/-- The window drift: the member's assembled drift at the protocol's input and mode. -/
def Protocol.drift (Q : Protocol E a c m) (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) :
    Coord N n V Λ a → ℝ :=
  assembledDrift (E.observed.member a).drift Q.input Q.mode x

/-- The window covariance: the member's loading at the protocol's input and mode, squared. -/
def Protocol.cov [Fintype J] (Q : Protocol E a c m)
    (x : MindState (Fin (N a)) (n a) (V a) (Λ a)) (i k : Coord N n V Λ a) : ℝ :=
  ∑ j, (E.observed.member a).amplitude (x, Q.input, Q.mode) i j *
    (E.observed.member a).amplitude (x, Q.input, Q.mode) k j

/-- The activity coordinates, the only reflected ones. -/
def activityCoords (a : A) : Set (Coord N n V Λ a) := range fun i ↦ .inr (.inl i)

omit [Countable J] in
theorem Protocol.input_eq (Q : Protocol E a c m) {r : ℝ≥0} (h1 : c ≤ r) (h2 : r ≤ c + m)
    (ω : Ω) : E.observed.input r ω a = Q.input := by
  rw [E.receipts.actual r ω]
  exact Q.input_const r h1 h2 _ ω

omit [Countable J] in
theorem Protocol.mode_eq (Q : Protocol E a c m) {ω : Ω} (hω : ω ∈ Q.P) {r : ℝ≥0} (h1 : c ≤ r)
    (h2 : r ≤ c + m) (hU : ∀ s, c ≤ s → s ≤ r → E.observed.path a s ω ∈ Q.U) :
    E.observed.rawMode r ω a = Q.mode := by
  rw [rawMode_window a Q.guard h1 fun s hs1 hs2 ↦ ⟨hU s hs1 hs2, Q.physical _ (hU s hs1 hs2)⟩]
  exact Q.prep_pulse ω hω r h1 h2

section window
variable (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S) (Q : Protocol E a c m)
  {T : ℝ≥0} (w : E.observed.EquationWindow hB T) (b : ℝ≥0)

omit [Countable J] in
theorem cutEnd_ge (ω : Ω) : c ≤ cutEnd E hnull w a c m Q.δ b Q.P ω := by
  unfold cutEnd
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

omit [Countable J] in
theorem cutEnd_le (ω : Ω) : cutEnd E hnull w a c m Q.δ b Q.P ω ≤ c + m := by
  unfold cutEnd
  split_ifs
  · refine max_le le_self_add ?_
    rw [← WithTop.coe_le_coe, coe_untopD_of_ne_top (firstExit_ne_top E hnull w a c m Q.δ b ω)]
    exact (min_le_right _ _).trans (WithTop.coe_le_coe.mpr (min_le_right _ _))
  · exact le_self_add

omit [Countable J] in
/-- On a nondegenerate window the end is the first exit, on the preparation event. -/
theorem cutEnd_of_lt {ω : Ω} (h : c < cutEnd E hnull w a c m Q.δ b Q.P ω) :
    ω ∈ Q.P ∧ (cutEnd E hnull w a c m Q.δ b Q.P ω : WithTop ℝ≥0) =
      firstExit E hnull w a c m Q.δ b ω := by
  unfold cutEnd at h ⊢
  by_cases hω : ω ∈ Q.P
  · refine ⟨hω, ?_⟩
    simp only [hω, ite_true] at h ⊢
    rw [max_eq_right (le_of_lt (lt_max_iff.mp h |>.resolve_left (lt_irrefl c))),
      coe_untopD_of_ne_top (firstExit_ne_top E hnull w a c m Q.δ b ω)]
  · simp only [hω, ite_false] at h
    exact absurd h (lt_irrefl c)

omit [Countable J] in
theorem cutEnd_le_time {ω : Ω} (h : c < cutEnd E hnull w a c m Q.δ b Q.P ω) :
    cutEnd E hnull w a c m Q.δ b Q.P ω ≤ w.time ω := by
  have h1 := (cutEnd_of_lt hnull Q w b h).2
  have h2 : firstExit E hnull w a c m Q.δ b ω ≤ (w.time ω : WithTop ℝ≥0) :=
    (min_le_right _ _).trans (WithTop.coe_le_coe.mpr (min_le_left _ _))
  rw [← h1] at h2
  exact WithTop.coe_le_coe.mp h2

omit [Countable J] in
theorem cutEnd_le_exits {ω : Ω} (h : c < cutEnd E hnull w a c m Q.δ b Q.P ω) :
    (cutEnd E hnull w a c m Q.δ b Q.P ω : WithTop ℝ≥0) ≤
        exitTime (stateMove E hnull w a c) Q.δ ω ∧
      (cutEnd E hnull w a c m Q.δ b Q.P ω : WithTop ℝ≥0) ≤
        exitTime (noiseMove E hnull w a c) b ω := by
  rw [(cutEnd_of_lt hnull Q w b h).2]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩

omit [Countable J] in
/-- **On a nondegenerate window the state stays within `δ` of its value at the cut, so in `U`.** -/
theorem cutEnd_inside {ω : Ω} (h : c < cutEnd E hnull w a c m Q.δ b Q.P ω) {s : ℝ≥0}
    (hcs : c ≤ s) (hs : s ≤ cutEnd E hnull w a c m Q.δ b Q.P ω) :
    dist ((windowSemimartingale E hnull w a).X s ω) ((windowSemimartingale E hnull w a).X c ω)
        ≤ Q.δ ∧ (windowSemimartingale E hnull w a).X s ω ∈ Q.U := by
  have hP := (cutEnd_of_lt hnull Q w b h).1
  have htime := cutEnd_le_time hnull Q w b h
  have hXc : (windowSemimartingale E hnull w a).X c ω = E.observed.path a c ω := by
    rw [windowSemimartingale_X, min_eq_left (h.le.trans htime)]
  have hd : dist ((windowSemimartingale E hnull w a).X s ω)
      ((windowSemimartingale E hnull w a).X c ω) ≤ Q.δ := by
    rcases eq_or_lt_of_le hcs with he | hlt
    · rw [← he, dist_self]; exact Q.δ.coe_nonneg
    · have hn := norm_le_of_le_exitTime (stateMove_continuous E hnull w a c ω)
        (lt_of_le_of_lt (zero_le) hlt)
        ((WithTop.coe_le_coe.mpr hs).trans (cutEnd_le_exits hnull Q w b h).1)
      rw [dist_eq_norm]
      convert hn using 2
      funext i
      simp only [stateMove, max_eq_left hlt.le, Pi.sub_apply]
  refine ⟨hd, Q.margin _ (Q.prep_state ω hP) _ ?_⟩
  rw [← hXc]
  exact hd

omit [Countable J] in
/-- Along a nondegenerate window, the native input and focus pulse are the protocol's. -/
theorem cut_args {ω : Ω} (h : c < cutEnd E hnull w a c m Q.δ b Q.P ω) {r : ℝ≥0} (hcr : c ≤ r)
    (hr : r ≤ cutEnd E hnull w a c m Q.δ b Q.P ω) :
    E.observed.input r ω a = Q.input ∧ E.observed.rawMode r ω a = Q.mode ∧
      E.observed.path a r ω = (windowSemimartingale E hnull w a).X r ω := by
  have hP := (cutEnd_of_lt hnull Q w b h).1
  have htime := cutEnd_le_time hnull Q w b h
  have hm := cutEnd_le hnull Q w b ω
  refine ⟨Q.input_eq hcr (hr.trans hm) ω, Q.mode_eq hP hcr (hr.trans hm) fun s hs1 hs2 ↦ ?_, ?_⟩
  · have := (cutEnd_inside hnull Q w b h hs1 (hs2.trans hr)).2
    rwa [windowSemimartingale_X, min_eq_left ((hs2.trans hr).trans htime)] at this
  · rw [windowSemimartingale_X, min_eq_left (hr.trans htime)]

/-- The floor push of member `a` stopped at the native window's end. -/
def cutPush (i : Coord N n V Λ a) (s : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.push a (min s (w.time ω)) ω i

omit [Countable J] in
theorem cutPush_continuous (i : Coord N n V Λ a) (ω : Ω) :
    Continuous fun s ↦ cutPush (a := a) w i s ω :=
  ((continuous_apply i).comp (E.observed.push_continuous a ω)).comp
    (continuous_id.min continuous_const)

omit [Countable J] in
/-- **The native window's local identities on the cut window.** -/
theorem cut_local (floor : A674GeneralNoise.FloorOnly E) (hT : c + m ≤ T) :
    ∀ᵐ ω ∂μ,
    (c < cutEnd E hnull w a c m Q.δ b Q.P ω → ∀ s, c ≤ s → s ≤ cutEnd E hnull w a c m Q.δ b Q.P ω →
      (windowSemimartingale E hnull w a).X s ω ∈ Q.U) ∧
    (∀ i s, c ≤ s → s ≤ cutEnd E hnull w a c m Q.δ b Q.P ω →
      (windowSemimartingale E hnull w a).fv i s ω - (windowSemimartingale E hnull w a).fv i c ω =
        (∫ r in Ioc c s, Q.drift ((windowSemimartingale E hnull w a).X r ω) i ∂timeMeasure) +
          (cutPush (a := a) w i s ω - cutPush (a := a) w i c ω)) ∧
    (∀ i, MonotoneOn (fun s ↦ cutPush (a := a) w i s ω)
      (Icc c (cutEnd E hnull w a c m Q.δ b Q.P ω))) ∧
    (∀ i ∉ activityCoords a, ∀ s, c ≤ s → s ≤ cutEnd E hnull w a c m Q.δ b Q.P ω →
      cutPush (a := a) w i s ω = cutPush (a := a) w i c ω) ∧
    (∀ i ∈ activityCoords a, ∀ u v, c ≤ u → u ≤ v → v ≤ cutEnd E hnull w a c m Q.δ b Q.P ω →
      (∀ r ∈ Icc u v, 0 < (windowSemimartingale E hnull w a).X r ω i) →
        cutPush (a := a) w i u ω = cutPush (a := a) w i v ω) := by
  have hpatch := continuousPatch_ae (A595Trade.window_drift_continuous E w a)
  have hint := ae_integrableOn_section ((w.drift_square a).integrable one_le_two)
  have hn' := fun ω (hn : ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a',
      w.drift a' (t, ω) = if t ≤ w.time ω then assembledDrift (E.observed.member a').drift
        (E.observed.input t ω a') (E.observed.rawMode t ω a') (E.observed.path a' t ω) else 0) ↦
    (ae_restrict_iff' measurableSet_Ioc).mp hn
  filter_upwards [hpatch, hint, w.drift_native, E.normal.net, E.normal.lower_monotone,
    E.normal.upper_absent, E.normal.lower_absent, E.normal.lower_support, E.normal.trace_zero]
    with ω hp hi hn hnet hlm hua hla hls htz
  have hpush : ∀ t i, E.observed.push a t ω i = E.normal.lower a t ω i := by
    intro t i
    rw [congrFun (hnet a t) i, Pi.sub_apply, hua a i (floor.upper a i) t, sub_zero]
  refine ⟨fun h s h1 h2 ↦ (cutEnd_inside hnull Q w b h h1 h2).2, ?_, ?_, ?_, ?_⟩
  · intro i s hcs hsτ
    have hsT : s ≤ T := hsτ.trans ((cutEnd_le hnull Q w b ω).trans hT)
    have hcT : c ≤ T := hcs.trans hsT
    change continuousPatch (driftPath (w.drift a) T) s ω i +
        E.observed.push a (min (min s T) (w.time ω)) ω i -
      (continuousPatch (driftPath (w.drift a) T) c ω i +
        E.observed.push a (min (min c T) (w.time ω)) ω i) = _
    rw [hp s, hp c, min_eq_left hsT, min_eq_left hcT]
    have hd : driftPath (w.drift a) T s ω - driftPath (w.drift a) T c ω =
        ∫ r in Ioc c s, w.drift a (r, ω) ∂timeMeasure := by
      simp only [driftPath, min_eq_left hsT, min_eq_left hcT]
      rw [← Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ c) hcs, setIntegral_union
        (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set (Ioc_subset_Ioc_right hcT)) (hi.mono_set (Ioc_subset_Ioc
          (zero_le : (0 : ℝ≥0) ≤ c) hsT))]
      ring
    have hdi : driftPath (w.drift a) T s ω i - driftPath (w.drift a) T c ω i =
        ∫ r in Ioc c s, w.drift a (r, ω) i ∂timeMeasure := by
      have h := congrFun hd i
      rw [Pi.sub_apply] at h
      rw [h]
      exact ((ContinuousLinearMap.proj i : MindState (Fin (N a)) (n a) (V a) (Λ a) →L[ℝ] ℝ
        ).integral_comp_comm (hi.mono_set (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ c) hsT))).symm
    have hcongr : (∫ r in Ioc c s, w.drift a (r, ω) i ∂timeMeasure) =
        ∫ r in Ioc c s, Q.drift ((windowSemimartingale E hnull w a).X r ω) i ∂timeMeasure := by
      rcases eq_or_lt_of_le hcs with he | hlt
      · rw [← he, Ioc_self, Measure.restrict_empty, integral_zero_measure, integral_zero_measure]
      · have hτc : c < cutEnd E hnull w a c m Q.δ b Q.P ω := hlt.trans_le hsτ
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [hn' ω hn] with r hr hrm
        have hr' := hr ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ c) hrm.1, hrm.2.trans hsT⟩ a
        obtain ⟨hin, hmo, hpa⟩ := cut_args hnull Q w b hτc hrm.1.le (hrm.2.trans hsτ)
        rw [hr', ite_yes (hrm.2.trans (hsτ.trans (cutEnd_le_time hnull Q w b hτc))), hin, hmo,
          hpa]
        rfl
    simp only [cutPush]
    rw [← hcongr, ← hdi]
    ring
  · intro i u hu v hv huv
    simp only [cutPush, hpush]
    exact hlm a i (min_le_min_right _ huv)
  · intro i hi' s _ _
    simp only [cutPush]
    rcases i with ⟨j, k⟩ | (j | (⟨j, bb, vv⟩ | ⟨j, l⟩))
    · rw [hpush, hpush, hla a _ (floor.links a j k), hla a _ (floor.links a j k)]
    · exact absurd ⟨j, rfl⟩ hi'
    · rw [hpush, hpush, hla a _ (floor.values a j bb vv), hla a _ (floor.values a j bb vv)]
    · rw [htz a _ j l, htz a _ j l]
  · rintro _ ⟨j, rfl⟩ u v hcu huv hvτ hpos
    simp only [cutPush, hpush]
    rcases eq_or_lt_of_le (hcu.trans (huv.trans hvτ)) with he | hτc
    · have hu : u = c := le_antisymm (he ▸ huv.trans hvτ) hcu
      have hv : v = c := le_antisymm (he ▸ hvτ) (hcu.trans huv)
      rw [hu, hv]
    · have htime := cutEnd_le_time hnull Q w b hτc
      rw [min_eq_left ((huv.trans hvτ).trans htime), min_eq_left (hvτ.trans htime)]
      refine hls a _ 0 (floor.activity a j) u v huv fun r hr ↦ ?_
      have := hpos r hr
      rwa [windowSemimartingale_X, min_eq_left ((hr.2.trans hvτ).trans htime)] at this

omit [Countable J] in
/-- **The native rows' covariance on the cut window is the protocol's.** -/
theorem cut_cov [Fintype J] :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), c < s →
      s ≤ cutEnd E hnull w a c m Q.δ b Q.P ω → ∀ i k,
        rowCovDensity (w.rows a i) (w.rows a k) (s, ω) =
          Q.cov ((windowSemimartingale E hnull w a).X s ω) i k := by
  filter_upwards [w.rows_native] with ω hn
  filter_upwards [hn] with s hs hcs hsτ i k
  have hτc : c < cutEnd E hnull w a c m Q.δ b Q.P ω := hcs.trans_le hsτ
  have htime := cutEnd_le_time hnull Q w b hτc
  obtain ⟨hin, hmo, hpa⟩ := cut_args hnull Q w b hτc hcs.le hsτ
  simp only [rowCovDensity, tsum_fintype, Protocol.cov]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs a i j, hs a k j, ite_yes (hsτ.trans htime), ite_yes (hsτ.trans htime), hin, hmo, hpa]

omit mΩ [Fintype A] [Countable J] in
theorem exitTime_gt_cut {Z : ℝ≥0 → Ω → Coord N n V Λ a → ℝ} {R : ℝ≥0} (hR : 0 < R)
    {ω : Ω} (hc : Continuous fun t ↦ Z t ω) (h0 : ∀ s ≤ c, Z s ω = 0) :
    (c : WithTop ℝ≥0) < exitTime Z R ω := by
  by_contra hle
  push Not at hle
  obtain ⟨s, hs, hR'⟩ := (exitTime_le_iff hc c).mp hle
  rw [h0 s hs, norm_zero] at hR'
  exact absurd hR' (not_le.mpr (by exact_mod_cast hR))

omit [Countable J] in
/-- **The noise part stays within `b` of its value at the cut on the window.** -/
theorem cut_noise_le (ω : Ω) (u : ℝ≥0) (i : Coord N n V Λ a) (hcu : c ≤ u)
    (hu : u ≤ cutEnd E hnull w a c m Q.δ b Q.P ω) :
    |((windowSemimartingale E hnull w a).X u ω i - (windowSemimartingale E hnull w a).X c ω i) -
      ((windowSemimartingale E hnull w a).fv i u ω -
        (windowSemimartingale E hnull w a).fv i c ω)| ≤ b := by
  rcases eq_or_lt_of_le hcu with he | hlt
  · rw [← he]; simp
  · have hτc : c < cutEnd E hnull w a c m Q.δ b Q.P ω := hlt.trans_le hu
    have hn := norm_le_of_le_exitTime (noiseMove_continuous E hnull w a c ω)
      (lt_of_le_of_lt (zero_le) hlt) ((WithTop.coe_le_coe.mpr hu).trans
        (cutEnd_le_exits hnull Q w b hτc).2)
    have hi := (norm_le_pi_norm (noiseMove E hnull w a c u ω) i).trans hn
    rw [Real.norm_eq_abs] at hi
    simpa only [noiseMove, stateMove, max_eq_left hlt.le] using hi

omit [Countable J] in
/-- **The window ends early only by the native window's end, a `δ`-move or a `b`-move.** -/
theorem cut_exit (hb : 0 < b) (hm : 0 < m) {t : ℝ≥0} (ht0 : 0 < t) (htm : t ≤ m) {ω : Ω}
    (hP : ω ∈ Q.P) (hlt : cutEnd E hnull w a c m Q.δ b Q.P ω < c + t) :
    w.time ω < c + t ∨
      (Q.δ : ℝ) ≤ dist ((windowSemimartingale E hnull w a).X (cutEnd E hnull w a c m Q.δ b Q.P ω) ω)
        ((windowSemimartingale E hnull w a).X c ω) ∨
      ∃ i, (b : ℝ) ≤
        |((windowSemimartingale E hnull w a).X (cutEnd E hnull w a c m Q.δ b Q.P ω) ω i -
          (windowSemimartingale E hnull w a).X c ω i) -
        ((windowSemimartingale E hnull w a).fv i (cutEnd E hnull w a c m Q.δ b Q.P ω) ω -
          (windowSemimartingale E hnull w a).fv i c ω)| := by
  have hX0 : ∀ s ≤ c, stateMove E hnull w a c s ω = 0 := fun s hs ↦ by
    funext i; simp only [stateMove, max_eq_right hs, sub_self, Pi.zero_apply]
  have hN0 : ∀ s ≤ c, noiseMove E hnull w a c s ω = 0 := fun s hs ↦ by
    funext i; simp only [noiseMove, stateMove, max_eq_right hs, sub_self, Pi.zero_apply]
  have heX := exitTime_gt_cut Q.δ_pos (stateMove_continuous E hnull w a c ω) hX0
  have heN := exitTime_gt_cut hb (noiseMove_continuous E hnull w a c ω) hN0
  rcases eq_or_lt_of_le (cutEnd_ge hnull Q w b ω) with he | hτc
  · -- a degenerate window: the native window ended by the cut
    left
    have hfe : firstExit E hnull w a c m Q.δ b ω ≤ c := by
      have h1 : (firstExit E hnull w a c m Q.δ b ω).untopD (c + m) ≤ c := by
        have : cutEnd E hnull w a c m Q.δ b Q.P ω =
            max c ((firstExit E hnull w a c m Q.δ b ω).untopD (c + m)) := by
          simp only [cutEnd, hP, ite_true]
        rw [← he] at this
        exact (le_max_right _ _).trans this.symm.le
      rw [← coe_untopD_of_ne_top (firstExit_ne_top E hnull w a c m Q.δ b ω) (c + m)]
      exact WithTop.coe_le_coe.mpr h1
    unfold firstExit at hfe
    rcases min_le_iff.mp hfe with h1 | h1
    · rcases min_le_iff.mp h1 with h2 | h2
      · exact absurd h2 (not_le.mpr heX)
      · exact absurd h2 (not_le.mpr heN)
    · have h2 : min (w.time ω) (c + m) ≤ c := WithTop.coe_le_coe.mp h1
      rcases min_le_iff.mp h2 with h3 | h3
      · exact h3.trans_lt (lt_add_of_pos_right c ht0)
      · exact absurd h3 (not_le.mpr (lt_add_of_pos_right c hm))
  · have hfe := (cutEnd_of_lt hnull Q w b hτc).2
    have hτm : (cutEnd E hnull w a c m Q.δ b Q.P ω) < c + m := hlt.trans_le (add_le_add le_rfl htm)
    have hmax : max (cutEnd E hnull w a c m Q.δ b Q.P ω) c =
        cutEnd E hnull w a c m Q.δ b Q.P ω := max_eq_left hτc.le
    unfold firstExit at hfe
    rcases min_choice (min (exitTime (stateMove E hnull w a c) Q.δ ω)
      (exitTime (noiseMove E hnull w a c) b ω))
      ((min (w.time ω) (c + m) : ℝ≥0) : WithTop ℝ≥0) with h1 | h1 <;> rw [h1] at hfe
    · rcases min_choice (exitTime (stateMove E hnull w a c) Q.δ ω)
        (exitTime (noiseMove E hnull w a c) b ω) with h2 | h2 <;> rw [h2] at hfe
      · right; left
        have hatt := exitTime_attained (stateMove_continuous E hnull w a c ω) hfe.symm
        rw [dist_eq_norm]
        convert hatt using 2
        funext i
        simp only [stateMove, hmax, Pi.sub_apply]
      · right; right
        have hatt := exitTime_attained (noiseMove_continuous E hnull w a c ω) hfe.symm
        by_contra hno
        push Not at hno
        have : ‖noiseMove E hnull w a c (cutEnd E hnull w a c m Q.δ b Q.P ω) ω‖ < b := by
          refine (pi_norm_lt_iff (by exact_mod_cast hb)).mpr fun i ↦ ?_
          rw [Real.norm_eq_abs]
          simpa only [noiseMove, stateMove, hmax] using hno i
        exact absurd hatt (not_le.mpr this)
    · left
      have h3 : (cutEnd E hnull w a c m Q.δ b Q.P ω) = min (w.time ω) (c + m) :=
        WithTop.coe_injective hfe
      rcases min_choice (w.time ω) (c + m) with h4 | h4 <;> rw [h4] at h3
      · rw [← h3]; exact hlt
      · exact absurd (h3 ▸ hτm) (lt_irrefl _)

/-- **The native window of member `a` after the cut, as a tools-layer window.** -/
def cutWindow [Fintype J] (floor : A674GeneralNoise.FloorOnly E) (hT : c + m ≤ T) :
    Window (windowSemimartingale E hnull w a) c (cutEnd E hnull w a c m Q.δ b Q.P) Q.U
      Q.drift Q.cov (activityCoords a) where
  stopping := cutEnd_stopping E hnull w a c m Q.δ b Q.P_measurable
  cut_le := cutEnd_ge hnull Q w b
  le_horizon ω := (cutEnd_le hnull Q w b ω).trans hT
  push := fun i ↦ cutPush (a := a) w i
  push_continuous := cutPush_continuous w
  local_ae := cut_local hnull Q w b floor hT
  cov := cut_cov hnull Q w b

end window

end
end MindFormal.A783TwiceDynkin
