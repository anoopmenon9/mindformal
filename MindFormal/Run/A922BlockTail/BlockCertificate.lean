import MindFormal.Run.A909EvocationLaws.StoppedErrors
import MindFormal.Tools.A922BlockTail.BlockSurvival
set_option linter.style.header false
set_option linter.style.longLine false

/-! A conditional native-act certificate for a whole block. At the history of
a block start, one verified noiseless full-writer reference over a window,
with the same conditional allowance, writer, row and box bounds as one act's
certificate, and read margins on 32 refractory-spaced windows for the
reference ensemble's 32 labels, derives the block's 32 native acts as those
labels outside the block failure. The block chance is the reference ensemble's
conditional chance of 32 correct labels less that failure. -/

namespace MindFormal.A922BlockTail
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open A909EvocationLaws
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) (a : A)

/-- The block's choices all correct. -/
def blockCorrect (answer : Ω → ℕ → Fin (N a)) (k : ℕ) : Set Ω :=
  {ω | ∀ i < 32, ω ∈ correct E.observed a answer (k + i)}

/-- The conditional native-act certificate of the block of 32 choices
starting at the `k`-th. -/
structure BlockCertificate (answer : Ω → ℕ → Fin (N a)) (k : ℕ) where
  h : ℝ≥0
  h_pos : 0 < h
  ε : ℝ
  ε_nonneg : 0 ≤ ε
  enclosure : Set Ω
  enclosure_measurable : MeasurableSet enclosure
  enclosure_mass : ∀ S, MeasurableSet[trialFiltration E.observed a k] S →
    S ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤} →
    (1 - ε) * μ.real S ≤ μ.real (S ∩ enclosure)
  path : Ω → C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a))
  input : Ω → ℝ≥0 → Fin (N a) → ℝ
  mode : Ω → ℝ≥0 → Fin (N a) → ℝ
  normal : ∀ ω, NormalPath h.coe_nonneg (E.normal.range a).lower (E.normal.range a).upper
    (onHorizon (H := h) (path ω))
  integrable : ∀ ω, IntervalIntegrable
    (referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω)) volume 0 h
  equation : ∀ ω (s : HorizonTime h), path ω ⟨s, s.property.1⟩ = path ω 0 +
    (∫ u in (0 : ℝ)..(s : ℝ),
      referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω) u) +
    (normal ω).correction s
  d0 : ℝ
  L : ℝ
  Δ : ℝ
  ρ : ℝ≥0
  budget : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  rowBound : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ
  budget_pos : ∀ c, 0 < budget c
  rowBound_pos : ∀ c, 0 < rowBound c
  d0_nonneg : 0 ≤ d0
  L_nonneg : 0 ≤ L
  Δ_nonneg : 0 ≤ Δ
  forcing : Ω → ℝ → ℝ
  forcing_integrable : ∀ ω ∈ enclosure, IntervalIntegrable (forcing ω) volume 0 h
  forcing_budget : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    (∫ u in (0 : ℝ)..(s : ℝ), forcing ω u) ≤ Δ
  start : ∀ ω ∈ enclosure,
    ‖E.observed.path a (startAt E a k ω) ω - path ω 0‖ ≤ d0
  writer : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    ‖E.observed.path a (startAt E a k ω + ⟨s, s.property.1⟩) ω -
      E.observed.path a (startAt E a k ω) ω‖ ≤ ρ →
    ‖nativeWriter E a ω ((startAt E a k ω : ℝ) + s) -
      referenceWriter a (E.observed.member a).drift (path ω) (input ω) (mode ω) s‖ ≤
      L * ‖E.observed.path a (startAt E a k ω + ⟨s, s.property.1⟩) ω -
        path ω ⟨s, s.property.1⟩‖ + forcing ω s
  row : ∀ ω ∈ enclosure, ∀ t : ℝ≥0, startAt E a k ω < t → t ≤ startAt E a k ω + h →
    ‖E.observed.path a t ω - E.observed.path a (startAt E a k ω) ω‖ ≤ ρ → ∀ c,
      ∑ j, ((E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j) ^ 2 ≤
          rowBound c ^ 2
  box : ∀ ω ∈ enclosure, ∀ s : HorizonTime h,
    ‖path ω ⟨s, s.property.1⟩ - path ω 0‖ + d0 + corridorError h d0 ‖budget‖ L Δ < ρ
  guardL : Fin (N a) → ℝ
  scoreL : Fin (N a) → ℝ
  guardL_nonneg : ∀ i, 0 ≤ guardL i
  scoreL_nonneg : ∀ i, 0 ≤ scoreL i
  readGuard : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, ∀ z,
    ‖z - path ω ⟨s, s.property.1⟩‖ ≤ corridorError h d0 ‖budget‖ L Δ → ∀ i,
    |(E.observed.member a).reads.guards false (physicalRetract z) i -
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) i| ≤
      guardL i * ‖z - path ω ⟨s, s.property.1⟩‖
  readScore : ∀ ω ∈ enclosure, ∀ s : HorizonTime h, ∀ z,
    ‖z - path ω ⟨s, s.property.1⟩‖ ≤ corridorError h d0 ‖budget‖ L Δ → ∀ i,
    |(E.observed.member a).reads.scores false (physicalRetract z) i -
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) i| ≤
      scoreL i * ‖z - path ω ⟨s, s.property.1⟩‖
  /-- The reference ensemble's labels of the block's 32 choices. -/
  label : Ω → ℕ → Fin (N a)
  /-- Their refractory-spaced windows, relative to the block start. -/
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  lower_nonneg : ∀ i < 32, 0 ≤ lower i
  lower_upper : ∀ i < 32, lower i ≤ upper i
  upper_le : ∀ i < 32, upper i ≤ h
  pause_le : k ≠ 0 → (E.observed.member a).pause false ≤ upper 0
  entering : ∀ ω ∈ enclosure,
    ((E.observed.release a ω false : ℝ≥0) : ℝ) ≤ (startAt E a k ω : ℝ) + upper 0
  next : ∀ i, i + 1 < 32 → upper i + (E.observed.member a).pause false ≤ upper (i + 1)
  quiet : ∀ ω ∈ enclosure, ∀ i < 32, ∀ s : HorizonTime h,
    (if i = 0 then (if k = 0 then 0 else (E.observed.member a).pause false)
      else lower (i - 1) + (E.observed.member a).pause false) ≤ (s : ℝ) →
    (s : ℝ) < lower i →
    ∀ j, (E.observed.member a).reads.guards false
      (physicalRetract (path ω ⟨s, s.property.1⟩)) j <
      -guardL j * corridorError h d0 ‖budget‖ L Δ
  qualifies : ∀ ω ∈ enclosure, ∀ i < 32, ∀ s : HorizonTime h, (s : ℝ) = upper i →
    guardL (label ω i) * corridorError h d0 ‖budget‖ L Δ ≤
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (label ω i)
  rivals : ∀ ω ∈ enclosure, ∀ i < 32, ∀ s : HorizonTime h,
    lower i ≤ (s : ℝ) → (s : ℝ) ≤ upper i → ∀ j, j ≠ label ω i →
    -guardL j * corridorError h d0 ‖budget‖ L Δ ≤ (E.observed.member a).reads.guards false
      (physicalRetract (path ω ⟨s, s.property.1⟩)) j →
    guardL (label ω i) * corridorError h d0 ‖budget‖ L Δ ≤
      (E.observed.member a).reads.guards false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (label ω i) ∧
    (scoreL j + scoreL (label ω i)) * corridorError h d0 ‖budget‖ L Δ <
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) (label ω i) -
      (E.observed.member a).reads.scores false
        (physicalRetract (path ω ⟨s, s.property.1⟩)) j
  /-- The reference ensemble's conditional chance that its 32 labels are the
  correct answers, at every unresolved history of the block start. -/
  refChance : ℝ
  ref_chance : ∀ S, MeasurableSet[trialFiltration E.observed a k] S →
    S ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤} →
    refChance * μ.real S ≤ μ.real (S ∩ {ω | ∀ i < 32, label ω i = answer ω (k + i)})

namespace BlockCertificate
variable {E a} {answer : Ω → ℕ → Fin (N a)} {k : ℕ}

/-- The block failure: the conditional enclosure allowance and every
coordinate's conditional innovation price over the window. -/
def failure (T : BlockCertificate E a answer k) : ℝ :=
  T.ε + windowPrice T.budget T.rowBound T.h

/-- The corridor half of the block certificate, read as one act's
certificate of its first label (its allowance is not used). -/
def corridor (T : BlockCertificate E a answer k) :
    ChoiceCertificate E a (fun ω _ ↦ T.label ω 0) k where
  h := T.h
  h_pos := T.h_pos
  ε := 1
  ε_nonneg := zero_le_one
  enclosure := T.enclosure
  enclosure_mass _ _ _ := by rw [sub_self, zero_mul]; exact measureReal_nonneg
  path := T.path
  input := T.input
  mode := T.mode
  normal := T.normal
  integrable := T.integrable
  equation := T.equation
  d0 := T.d0
  L := T.L
  Δ := T.Δ
  ρ := T.ρ
  budget := T.budget
  rowBound := T.rowBound
  budget_pos := T.budget_pos
  rowBound_pos := T.rowBound_pos
  d0_nonneg := T.d0_nonneg
  L_nonneg := T.L_nonneg
  Δ_nonneg := T.Δ_nonneg
  forcing := T.forcing
  forcing_integrable := T.forcing_integrable
  forcing_budget := T.forcing_budget
  start := T.start
  writer := T.writer
  row := T.row
  box := T.box
  guardL := T.guardL
  scoreL := T.scoreL
  guardL_nonneg := T.guardL_nonneg
  scoreL_nonneg := T.scoreL_nonneg
  readGuard := T.readGuard
  readScore := T.readScore
  lower := T.lower 0
  upper := T.upper 0
  lower_nonneg := T.lower_nonneg 0 (by norm_num)
  lower_upper := T.lower_upper 0 (by norm_num)
  upper_le := T.upper_le 0 (by norm_num)
  pause_le := T.pause_le
  entering := T.entering
  quiet ω he s h1 h2 := T.quiet ω he 0 (by norm_num) s (by simpa using h1) h2
  qualifies ω he s hs := T.qualifies ω he 0 (by norm_num) s hs
  rivals ω he s h1 h2 := T.rivals ω he 0 (by norm_num) s h1 h2

theorem corridor_error (T : BlockCertificate E a answer k) :
    T.corridor.error = corridorError T.h T.d0 ‖T.budget‖ T.L T.Δ := rfl

/-- On the corridor, the block's 32 native acts are the reference
ensemble's labels, each in its window. -/
theorem acts (T : BlockCertificate E a answer k) {ω : Ω}
    (he : ω ∈ T.enclosure) (hact : trialStart E.observed a k ω < ⊤)
    (hquiet : ∀ c, ω ∉ excursion T.corridor c) (hrep : ∀ H : ℕ, NativeRep E a (H : ℝ≥0) ω) :
    ∀ i < 32, ω ∈ correct E.observed a (fun ω j ↦ T.label ω (j - k)) (k + i) := by
  set τ₀ := startAt E a k ω with hτ₀
  let Hn : ℕ := ⌈(τ₀ : ℝ) + T.h⌉₊
  have hHn : (τ₀ : ℝ) + T.h ≤ Hn := Nat.le_ceil _
  have htube := T.corridor.tube he hact hquiet Hn hHn (hrep Hn)
  have hHnR : ((Hn : ℝ≥0) : ℝ) = (Hn : ℝ) := NNReal.coe_natCast Hn
  have hτH : τ₀ ≤ (Hn : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, hHnR]; linarith [T.h.coe_nonneg]
  obtain ⟨hrel, hreleq⟩ := release_window (E := E) (a := a) hact hτH
  set err := corridorError T.h T.d0 ‖T.budget‖ T.L T.Δ with herrdef
  have hpause := (E.observed.pause_positive a false).le
  -- reads at actual times inside the window
  have hwin (t : ℝ) (ht0 : (τ₀ : ℝ) ≤ t) (ht1 : t ≤ τ₀ + T.h) :
      ∃ s : HorizonTime T.h, (s : ℝ) = t - τ₀ ∧
        (∀ i, |E.observed.nativeGuard (Hn : ℝ≥0) ω a false t i -
          (E.observed.member a).reads.guards false
            (physicalRetract (T.path ω ⟨s, s.property.1⟩)) i| ≤ T.guardL i * err) ∧
        (∀ i, |E.observed.nativeScore (Hn : ℝ≥0) ω a false t i -
          (E.observed.member a).reads.scores false
            (physicalRetract (T.path ω ⟨s, s.property.1⟩)) i| ≤ T.scoreL i * err) := by
    have hs0 : 0 ≤ t - τ₀ := by linarith
    have hs1 : t - τ₀ ≤ T.h := by linarith
    refine ⟨⟨t - τ₀, hs0, hs1⟩, rfl, ?_, ?_⟩
    all_goals
      have htH : t ∈ Icc 0 ((Hn : ℝ≥0) : ℝ) :=
        ⟨le_trans τ₀.coe_nonneg ht0, by rw [hHnR]; linarith⟩
      have hpt : t.toNNReal = τ₀ + ⟨t - τ₀, hs0⟩ := by
        ext
        rw [Real.coe_toNNReal _ htH.1]
        change t = τ₀ + (t - τ₀)
        ring
      have hcl := htube ⟨t - τ₀, hs0, hs1⟩
      intro i
    · rw [CorridorControl.native_guard_at (E := E) (a := a) (H := (Hn : ℝ≥0)) false htH, hpt]
      exact (T.readGuard ω he ⟨t - τ₀, hs0, hs1⟩ _ hcl i).trans
        (mul_le_mul_of_nonneg_left hcl (T.guardL_nonneg i))
    · rw [CorridorControl.native_score_at (E := E) (a := a) (H := (Hn : ℝ≥0)) false htH, hpt]
      exact (T.readScore ω he ⟨t - τ₀, hs0, hs1⟩ _ hcl i).trans
        (mul_le_mul_of_nonneg_left hcl (T.scoreL_nonneg i))
  have hup0 : ∀ i, i < 32 → T.upper 0 ≤ T.upper i := by
    intro i hi
    induction i with
    | zero => exact le_rfl
    | succ i ihi =>
      exact (ihi (by omega)).trans (le_trans (le_add_of_nonneg_right hpause) (T.next i hi))
  -- the margins of the i-th window give the i-th act, given its carried release
  have hmark (i : ℕ) (hi : i < 32)
      (hrlo : τ₀ + (if i = 0 then (if k = 0 then 0 else (E.observed.member a).pause false)
        else T.lower (i - 1) + (E.observed.member a).pause false) ≤
          E.observed.nativeRelease (Hn : ℝ≥0) ω a false (k + i))
      (hrhi : E.observed.nativeRelease (Hn : ℝ≥0) ω a false (k + i) ≤ τ₀ + T.upper i) :
      ∃ t ∈ Icc (τ₀ + T.lower i) (τ₀ + T.upper i),
        (E.observed.records (Hn : ℝ≥0) ω a false).val.val (k + i) = (t, Sum.inl (T.label ω i)) := by
    have hqs : 0 ≤ (if i = 0 then (if k = 0 then 0 else (E.observed.member a).pause false)
        else T.lower (i - 1) + (E.observed.member a).pause false) := by
      split_ifs
      · exact le_rfl
      · exact hpause
      · linarith [T.lower_nonneg (i - 1) (by omega)]
    have hrace : E.observed.RaceMargin (Hn : ℝ≥0) ω a false (k + i) (T.label ω i)
        (τ₀ + T.lower i) (τ₀ + T.upper i) := by
      refine ⟨hrhi, ?_, ?_, ?_, ?_⟩
      · rw [hHnR]; linarith [T.upper_le i hi]
      · intro t hrt htl j
        obtain ⟨s, hs, hg, -⟩ := hwin t (by linarith)
          (by linarith [T.lower_upper i hi, T.upper_le i hi])
        have hq := T.quiet ω he i hi s (by rw [hs]; linarith) (by rw [hs]; linarith) j
        have hgj := (abs_le.mp (hg j)).2
        linarith
      · obtain ⟨s, hs, hg, -⟩ := hwin (τ₀ + T.upper i)
          (by linarith [T.lower_nonneg i hi, T.lower_upper i hi]) (by linarith [T.upper_le i hi])
        have hq := T.qualifies ω he i hi s (by rw [hs]; ring)
        have hgw := (abs_le.mp (hg (T.label ω i))).1
        linarith
      · intro t ht j hj hgt
        obtain ⟨s, hs, hg, hsc⟩ := hwin t (by linarith [ht.1, T.lower_nonneg i hi])
          (by linarith [ht.2, T.upper_le i hi])
        have hgj := abs_le.mp (hg j)
        have hgw := abs_le.mp (hg (T.label ω i))
        have hsj := abs_le.mp (hsc j)
        have hsw := abs_le.mp (hsc (T.label ω i))
        obtain ⟨h1, h2⟩ := T.rivals ω he i hi s (by rw [hs]; linarith [ht.1])
          (by rw [hs]; linarith [ht.2]) j hj (by linarith [hgj.2])
        constructor
        · linarith [hgw.1]
        · nlinarith [hsj.1, hsj.2, hsw.1, hsw.2]
    obtain ⟨t, ht, hslot⟩ := hrace.native_mark
    exact ⟨t, ht, hslot⟩
  -- induction over the block
  have hall : ∀ i < 32, ∃ t ∈ Icc (τ₀ + T.lower i) (τ₀ + T.upper i),
      (E.observed.records (Hn : ℝ≥0) ω a false).val.val (k + i) = (t, Sum.inl (T.label ω i)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine hmark 0 hi (by simpa using hrel) ?_
      rw [Nat.add_zero, hreleq]
      refine max_le ?_ (T.entering ω he)
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte, add_zero]
        have : startAt E a 0 ω = τ₀ := by rw [hτ₀, hk]
        rw [this]
        linarith [T.lower_nonneg 0 hi, T.lower_upper 0 hi]
      · simp only [hk, ↓reduceIte]
        linarith [T.pause_le hk]
    | succ i ih =>
      intro hi
      obtain ⟨ti, hti, hslot⟩ := ih (by omega)
      have hrec := E.observed.native_record_slot (Hn : ℝ≥0) ω a false (k + i)
      have hev : ((E.observed.nativeSchedule (Hn : ℝ≥0) ω a false).search (k + i)).event =
          (E.observed.nativeSearch (Hn : ℝ≥0) ω a false (k + i)).event := rfl
      cases hse : (E.observed.nativeSearch (Hn : ℝ≥0) ω a false (k + i)).event with
      | none =>
        rw [hse, hslot] at hrec
        simp [emptyActionSlot] at hrec
      | some p =>
        rw [hse, hslot] at hrec
        rw [hse] at hev
        have hp : p = (ti, T.label ω i) := by
          obtain ⟨h1, h2⟩ := Prod.mk.inj hrec
          exact Prod.ext h1.symm (Sum.inl.inj h2).symm
        subst hp
        have hnext := (E.observed.nativeSchedule (Hn : ℝ≥0) ω a false).next_release (k + i) ti
          (T.label ω i) hev
        have hrel' : E.observed.nativeRelease (Hn : ℝ≥0) ω a false (k + (i + 1)) =
            max (ti + (E.observed.member a).pause false)
              ((E.observed.release a ω false : ℝ≥0) : ℝ) := by
          unfold ObservedContinuation.nativeRelease
          rw [show k + (i + 1) = k + i + 1 by ring, hnext]
        refine hmark (i + 1) hi ?_ ?_
        · rw [hrel']
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          linarith [hti.1, le_max_left (ti + (E.observed.member a).pause false)
            ((E.observed.release a ω false : ℝ≥0) : ℝ)]
        · rw [hrel']
          refine max_le ?_ ((T.entering ω he).trans (by linarith [hup0 (i + 1) hi]))
          linarith [hti.2, T.next i hi]
  intro i hi
  obtain ⟨t, -, hslot⟩ := hall i hi
  refine mem_iUnion.mpr ⟨Hn, ?_⟩
  change (horizonSlot E.observed (Hn : ℝ≥0) a false (k + i) ω).2 =
    Sum.inl (T.label ω (k + i - k))
  unfold horizonSlot
  rw [hslot, Nat.add_sub_cancel_left]

/-- **The block chance at every unresolved history of the block start.**
The block's 32 choices are all correct with conditional chance at least the
reference ensemble's conditional chance of 32 correct labels less the block
failure. -/
theorem block_step (T : BlockCertificate E a answer k) {S : Set Ω}
    (hS : MeasurableSet[trialFiltration E.observed a k] S)
    (hsub : S ⊆ (criterionFinished (correct E.observed a answer) 32 k)ᶜ ∩
      {ω | trialStart E.observed a k ω < ⊤}) :
    (T.refChance - T.failure) * μ.real S ≤ μ.real (S ∩ blockCorrect E a answer k) := by
  have hact : S ⊆ {ω | trialStart E.observed a k ω < ⊤} := hsub.trans inter_subset_right
  let R : Set Ω := {ω | ∀ i < 32, T.label ω i = answer ω (k + i)}
  let G : Set Ω := {ω | ∀ H : ℕ, NativeRep E a (H : ℝ≥0) ω}
  have hG : μ Gᶜ = 0 := ae_iff.mp (nativeRep_ae E a)
  have hcover : S ∩ R ∩ T.enclosure ⊆ (S ∩ blockCorrect E a answer k ∪
      ⋃ c, S ∩ T.corridor.enclosure ∩ excursion T.corridor c) ∪ Gᶜ := by
    rintro ω ⟨⟨hS', hR⟩, he⟩
    by_cases hg : ω ∈ G
    · by_cases hq : ∀ c, ω ∉ excursion T.corridor c
      · refine Or.inl (Or.inl ⟨hS', fun i hi ↦ ?_⟩)
        have hc := T.acts he (hact hS') hq hg i hi
        have hlab : (fun ω j ↦ T.label ω (j - k)) ω (k + i) = answer ω (k + i) := by
          simp only [Nat.add_sub_cancel_left]; exact hR i hi
        obtain ⟨H, hH⟩ := mem_iUnion.mp hc
        exact mem_iUnion.mpr ⟨H, by
          change (horizonSlot E.observed H a false (k + i) ω).2 = Sum.inl (answer ω (k + i))
          rw [← hlab]; exact hH⟩
      · push Not at hq
        obtain ⟨c, hc⟩ := hq
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨c, ⟨hS', he⟩, hc⟩))
    · exact Or.inr hg
  have h1 : μ.real (S ∩ R ∩ T.enclosure) ≤ μ.real (S ∩ blockCorrect E a answer k) +
      ∑ c, μ.real (S ∩ T.corridor.enclosure ∩ excursion T.corridor c) := by
    refine (measureReal_mono hcover).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    have hz : μ.real Gᶜ = 0 := by rw [measureReal_def, hG, ENNReal.toReal_zero]
    rw [hz, add_zero]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
  have h2 : ∑ c, μ.real (S ∩ T.corridor.enclosure ∩ excursion T.corridor c) ≤
      windowPrice T.budget T.rowBound T.h * μ.real S := by
    unfold windowPrice
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ ↦ excursion_price T.corridor c hS hact
  have hmass := T.enclosure_mass S hS hsub
  have href := T.ref_chance S hS hsub
  have h3 : μ.real (S ∩ R) - μ.real (S \ T.enclosure) ≤ μ.real (S ∩ R ∩ T.enclosure) := by
    have hd : S ∩ R ⊆ (S ∩ R ∩ T.enclosure) ∪ (S \ T.enclosure) := by
      rintro ω ⟨hs, hr⟩
      by_cases he : ω ∈ T.enclosure
      · exact Or.inl ⟨⟨hs, hr⟩, he⟩
      · exact Or.inr ⟨hs, he⟩
    linarith [(measureReal_mono hd (measure_ne_top μ _)).trans (measureReal_union_le _ _)]
  have h4 : μ.real (S \ T.enclosure) = μ.real S - μ.real (S ∩ T.enclosure) := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := S) T.enclosure_measurable
      (measure_ne_top μ S)
    linarith
  have hS0 : 0 ≤ μ.real S := measureReal_nonneg
  unfold BlockCertificate.failure
  nlinarith

end BlockCertificate
end
end MindFormal.A922BlockTail
