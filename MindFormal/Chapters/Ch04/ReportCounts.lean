import MindFormal.Chapters.Ch04.LearningWindows
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 4's report counts on a verified continuing-learning reference (04.21 (S2)–(S4)): the
native count of an output's acts in a window; its lower bound when the report read returns to
the bar within a set time after every act; its upper bound when the read stays below the bar
for a set time after every act; and the mean step (C8) for each bound.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.21 (S3): the native count of output b's acts with time in [L,U], over the run's first
1+⌊H/θ⌋ action slots; no later slot can act by the horizon. -/
def LearningRun.reportCount (C : LearningRun Ω N n T Λ J 𝒩) (b : Fin N) (L U : ℝ) (z : Ω) :
    ℝ :=
  ∑ k ∈ Finset.range (1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊),
    (C.act k b L U).indicator (fun _ ↦ (1 : ℝ)) z

/-- 04.22 (T1): the event that native slot k is label i at a time in [L,U] is measurable: the
slot record is measurable from primitive data. -/
theorem learningRun_act_measurable (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (L U : ℝ) : MeasurableSet (C.act k i L U) := by
  have h : C.act k i L U = C.record k ⁻¹' (Icc L U ×ˢ (Sum.inl '' {i})) := by
    ext z
    simp only [LearningRun.act, mem_ofPred_eq, mem_preimage, mem_prod, image_singleton,
      mem_singleton_iff]
    exact And.comm
  rw [h]
  exact learningRun_record_measurable C k
    (measurableSet_Icc.prod (MeasurableSet.inl_image (measurableSet_singleton i)))

/-- 04.21 (S3): a slot's record shows label i at t exactly when its native event is i at t. -/
theorem learningRun_record_inl (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) (t : ℝ)
    (i : Fin N) : C.record k z = (t, .inl i) ↔ ((C.schedule z).search k).event = some (t, i) := by
  rw [learningRun_record_eq]
  cases he : ((C.schedule z).search k).event with
  | none => simp [emptyActionSlot]
  | some p =>
    obtain ⟨s, j⟩ := p
    simp [Prod.ext_iff]

/-- 04.21 (S3), 04.24 (P7a): in any native schedule, slot k's event, if any, is at or after
k pauses. -/
theorem nativeSchedule_slot_time {M : ℕ} {guard score : ℝ → Fin M → ℝ} {H pause : ℝ}
    (s : NativeSchedule guard score H pause) :
    ∀ k t i, (s.search k).event = some (t, i) → (k : ℝ) * pause ≤ t := by
  intro k
  induction k with
  | zero =>
    intro t i he
    have h := ((s.search 0).attained t i he).1
    rw [s.initial_release] at h
    simpa using h
  | succ k ih =>
    intro t i he
    cases hk : (s.search k).event with
    | none =>
      rw [s.terminal k hk] at he
      exact absurd he (by simp)
    | some p =>
      obtain ⟨u, j⟩ := p
      have h1 := ih u j hk
      have h2 := ((s.search (k + 1)).attained t i he).1
      rw [s.next_release k u j hk] at h2
      push_cast
      linarith

/-- 04.21 (S3): slot k's native act, if any, is at or after k pauses. -/
theorem learningRun_slot_time (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) :
    ∀ k t i, ((C.schedule z).search k).event = some (t, i) →
      (k : ℝ) * C.data.pause false ≤ t :=
  nativeSchedule_slot_time (C.schedule z)

/-- 04.21 (S3): an act in a later slot comes at least one pause after an earlier act. -/
theorem learningRun_slot_spacing (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) {j : ℕ} {t : ℝ}
    {i : Fin N} (hj : ((C.schedule z).search j).event = some (t, i)) :
    ∀ k, j < k → ∀ s l, ((C.schedule z).search k).event = some (s, l) →
      t + C.data.pause false ≤ s := by
  have hp : (C.data.toPhysicalNoiseData.globalData z).pause false = C.data.pause false := rfl
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  intro k hjk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  clear hjk
  induction d with
  | zero =>
    intro s l he
    have h2 := (((C.schedule z).search (j + 0 + 1)).attained s l he).1
    rw [(C.schedule z).next_release j t i hj, hp] at h2
    exact h2
  | succ d ih =>
    intro s l he
    cases hk : ((C.schedule z).search (j + d + 1)).event with
    | none =>
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by omega, (C.schedule z).terminal _ hk] at he
      exact absurd he (by simp)
    | some p =>
      obtain ⟨s', l'⟩ := p
      have h1 := ih s' l' hk
      have h2 := (((C.schedule z).search (j + (d + 1) + 1)).attained s l he).1
      rw [show j + (d + 1) + 1 = j + d + 1 + 1 by omega,
        (C.schedule z).next_release _ s' l' hk, hp] at h2
      linarith

/-- 04.21 (S3): a slot that acts is among the run's first 1+⌊H/θ⌋. -/
theorem learningRun_slot_index (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) {k : ℕ} {t : ℝ}
    {i : Fin N} (he : ((C.schedule z).search k).event = some (t, i)) :
    k < 1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊ := by
  have h1 := learningRun_slot_time C z k t i he
  have h2 := (((C.schedule z).search k).attained t i he).2.1
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  have : k ≤ ⌊(C.horizon : ℝ) / C.data.pause false⌋₊ :=
    Nat.le_floor (by rw [le_div_iff₀ hθ]; linarith)
  omega

/-- 04.21 (S3): on the corridor event, a native act of label j at t is an output whose reference
score is at least the action bar minus the score error there. -/
theorem learningRun_event_score (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    {k : ℕ} {t : ℝ} {j : Fin N} (he : ((C.schedule z).search k).event = some (t, j)) :
    C.data.reads.outputs j = true ∧ C.data.reads.actionBar - C.error ≤ C.score z j t := by
  have hat := ((C.schedule z).search k).attained t j he
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hθ.le).trans
    (learningRun_slot_time C z k t j he)
  have hout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simp [PhysicalNativeReads.guards, hf] at ha
    norm_num at ha
  have hqual : C.data.reads.actionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simpa [PhysicalNativeReads.guards, hout, learningScoreActual] using ha
  have hdt := (abs_le.mp (learning_score_distance C.control _ C.output_regular
    z hz j t ⟨ht0, hat.2.1⟩)).2
  refine ⟨hout, ?_⟩
  change _ - C.control.scoreError C.data.reads.output C.output_regular ≤
    learningScoreReference C.reference C.data.reads.output z j t
  linarith

/-- 04.21 (S3): on the corridor event, an output whose reference score is at the action bar
plus the score error at t∈[0,H] qualifies there in the actual run. -/
theorem learningRun_guard_of_score (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    {i : Fin N} {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ C.horizon)
    (hout : C.data.reads.outputs i = true)
    (hq : C.data.reads.actionBar + C.error ≤ C.score z i t) :
    0 ≤ C.data.reads.guards false ((C.data.toPhysicalNoiseData.globalData z).realPath t) i := by
  have hd := (abs_le.mp (learning_score_distance C.control _ C.output_regular
    z hz i t ⟨ht0, htH⟩)).1
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
    ite_false, hout, ite_true]
  change 0 ≤ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i t - _
  change _ + C.control.scoreError C.data.reads.output C.output_regular ≤
    learningScoreReference C.reference C.data.reads.output z i t at hq
  linarith

/-- 04.21 (S3): on the corridor event, the first act in a window. If every output's reference
score is below the action bar minus the score error on [L+r-θ,L) after time zero, 0≤r (no act in
the last θ-r before L, so the slot pending at L is released by L+r), output b's is at the bar
plus the error at u≤H with u≥L+r, L≥0, and every other output's is below the bar minus the error
on [L,u], then some slot k is an act of b in [L,u], and every earlier slot's act is before L. -/
theorem learningRun_first_act (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (b : Fin N) {L r u : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) (hLu : L + r ≤ u)
    (huH : u ≤ C.horizon) (hout : C.data.reads.outputs b = true)
    (pending : ∀ t ∈ Ico (L + r - C.data.pause false) L, 0 ≤ t → ∀ j,
      C.data.reads.outputs j = true → C.score z j t < C.data.reads.actionBar - C.error)
    (hq : C.data.reads.actionBar + C.error ≤ C.score z b u)
    (rivals : ∀ j, j ≠ b → C.data.reads.outputs j = true → ∀ t ∈ Icc L u,
      C.score z j t < C.data.reads.actionBar - C.error) :
    ∃ k t, ((C.schedule z).search k).event = some (t, b) ∧ t ∈ Icc L u ∧
      ∀ j < k, ∀ s i, ((C.schedule z).search j).event = some (s, i) → s < L := by
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  let P : ℕ → Prop := fun k ↦ ∃ t i, ((C.schedule z).search k).event = some (t, i) ∧ t < L
  have hex : ∃ k, ¬P k := by
    refine ⟨⌊L / C.data.pause false⌋₊ + 1, ?_⟩
    rintro ⟨t, i, he, htL⟩
    have h1 := learningRun_slot_time C z _ t i he
    have h2 := Nat.lt_floor_add_one (L / C.data.pause false)
    rw [div_lt_iff₀ hθ] at h2
    push_cast at h1
    linarith
  classical
  let k := Nat.find hex
  have hk : ¬P k := Nat.find_spec hex
  have hrel : (C.schedule z).release k ≤ u := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, (C.schedule z).initial_release]
      linarith
    · obtain ⟨t, i, he, htL⟩ := not_not.mp (Nat.find_min hex (show k - 1 < k by omega))
      have hr' : (C.schedule z).release k = t + C.data.pause false := by
        have := (C.schedule z).next_release (k - 1) t i he
        rwa [Nat.sub_add_cancel hpos] at this
      have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hθ.le).trans
        (learningRun_slot_time C z _ t i he)
      have htr : t < L + r - C.data.pause false := by
        by_contra hn
        obtain ⟨hio, his⟩ := learningRun_event_score C hz he
        have := pending t ⟨le_of_not_gt hn, htL⟩ ht0 i hio
        linarith
      rw [hr']
      linarith
  obtain ⟨t, j, he, htu⟩ := native_qualified_by ((C.schedule z).search k) ⟨hrel, huH⟩ b
    (learningRun_guard_of_score C hz (by linarith) huH hout hq)
  have htL : L ≤ t := by
    by_contra hn
    exact hk ⟨t, j, he, lt_of_not_ge hn⟩
  obtain ⟨hjo, hjs⟩ := learningRun_event_score C hz he
  have hj : j = b := by
    by_contra hn
    have := rivals j hn hjo t ⟨htL, htu⟩
    linarith
  refine ⟨k, t, hj ▸ he, ⟨htL, htu⟩, fun m hm s i hs ↦ ?_⟩
  obtain ⟨t', i', he', ht'⟩ := not_not.mp (Nat.find_min hex hm)
  rw [hs] at he'
  have := (Option.some_injective _ he').symm
  rw [Prod.mk.injEq] at this
  exact this.1 ▸ ht'

/-- 04.21 (S3): on the corridor event, after an act of b at τ, if b's reference score is at the
bar plus the error at τ+d≤H with d≥θ and every other output's is below the bar minus the error
on [τ,τ+d], the next slot is an act of b in [τ+θ,τ+d]. -/
theorem learningRun_next_act (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (b : Fin N) {k : ℕ} {τ d : ℝ} (he : ((C.schedule z).search k).event = some (τ, b))
    (hd : C.data.pause false ≤ d) (hH : τ + d ≤ C.horizon)
    (hout : C.data.reads.outputs b = true)
    (hq : C.data.reads.actionBar + C.error ≤ C.score z b (τ + d))
    (rivals : ∀ j, j ≠ b → C.data.reads.outputs j = true → ∀ t ∈ Icc τ (τ + d),
      C.score z j t < C.data.reads.actionBar - C.error) :
    ∃ t, ((C.schedule z).search (k + 1)).event = some (t, b) ∧
      t ∈ Icc (τ + C.data.pause false) (τ + d) := by
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  have hτ : 0 ≤ τ := (mul_nonneg (Nat.cast_nonneg k) hθ.le).trans
    (learningRun_slot_time C z k τ b he)
  have hrel : (C.schedule z).release (k + 1) = τ + C.data.pause false :=
    (C.schedule z).next_release k τ b he
  obtain ⟨t, j, he', htu⟩ := native_qualified_by ((C.schedule z).search (k + 1))
    ⟨by rw [hrel]; linarith, hH⟩ b
    (learningRun_guard_of_score C hz (by linarith) hH hout hq)
  have htr := (((C.schedule z).search (k + 1)).attained t j he').1
  rw [hrel] at htr
  obtain ⟨hjo, hjs⟩ := learningRun_event_score C hz he'
  have hj : j = b := by
    by_contra hn
    have := rivals j hn hjo t ⟨by linarith, htu⟩
    linarith
  exact ⟨t, hj ▸ he', htr, htu⟩

omit [MeasurableSpace Ω] in
/-- 04.21 (S3): a sum of indicators over slots is the number of slots whose set contains z. -/
theorem slot_indicator_sum (A : ℕ → Set Ω) (K : ℕ) (z : Ω) [DecidablePred (fun k ↦ z ∈ A k)] :
    ∑ k ∈ Finset.range K, (A k).indicator (fun _ ↦ (1 : ℝ)) z =
      (((Finset.range K).filter (fun k ↦ z ∈ A k)).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator_apply]

/-- 04.21 (S2): in the actual run of draw z the thought w left awareness and re-entered it
strictly between times s and t: its actual activity is below the awareness bar at some time and
above it at a later one, both in (s,t). -/
def LearningRun.renewedBetween (C : LearningRun Ω N n T Λ J 𝒩) (w : Fin N) (z : Ω)
    (s t : ℝ) : Prop :=
  ∃ u₁ u₂, s < u₁ ∧ u₁ < u₂ ∧ u₂ < t ∧
    C.coordinate z (.inr (.inl w)) u₁ < C.data.reads.awarenessBar ∧
    C.data.reads.awarenessBar < C.coordinate z (.inr (.inl w)) u₂

/-- 04.21 (S2)–(S3): native slot k is a renewed report of thought w by output o in [L,U]: an act
of o at a time in [L,U] such that after every earlier act of o the thought left awareness and
re-entered it before this act. A refractory emission within one continuous experience is not
one. -/
def LearningRun.renewedAct (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (o w : Fin N) (L U : ℝ) :
    Set Ω :=
  {z | z ∈ C.act k o L U ∧ ∀ j < k, ∀ s, C.record j z = (s, .inl o) →
    C.renewedBetween w z s (C.record k z).1}

/-- 04.21 (S3): the native count of renewed reports of thought w by output o in [L,U], over the
run's first 1+⌊H/θ⌋ action slots. -/
def LearningRun.renewedCount (C : LearningRun Ω N n T Λ J 𝒩) (o w : Fin N) (L U : ℝ)
    (z : Ω) : ℝ :=
  ∑ k ∈ Finset.range (1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊),
    (C.renewedAct k o w L U).indicator (fun _ ↦ (1 : ℝ)) z

/-- 04.21 (S2): the exit-and-re-entry event between two measurable times is measurable: the
actual path is continuous and the conditions strict, so rational times suffice. -/
theorem learningRun_renewedBetween_measurable (C : LearningRun Ω N n T Λ J 𝒩) (w : Fin N)
    {S Tm : Ω → ℝ} (hS : Measurable S) (hT : Measurable Tm) :
    MeasurableSet {z | C.renewedBetween w z (S z) (Tm z)} := by
  set a := C.data.reads.awarenessBar
  have hX (u : ℝ) : Measurable (fun z ↦ C.coordinate z (.inr (.inl w)) u) :=
    frozen_coordinate_measurable C.data.toPhysicalNoiseData _ u
  have hc (z : Ω) : Continuous (fun u ↦ C.coordinate z (.inr (.inl w)) u) :=
    (continuous_apply _).comp (C.data.toPhysicalNoiseData.globalData z).state.continuous
  have heq : {z | C.renewedBetween w z (S z) (Tm z)} = ⋃ q₁ : ℚ, ⋃ q₂ : ℚ,
      ({z | S z < q₁} ∩ {z | (q₁ : ℝ) < q₂} ∩ {z | (q₂ : ℝ) < Tm z} ∩
        {z | C.coordinate z (.inr (.inl w)) q₁ < a} ∩
        {z | a < C.coordinate z (.inr (.inl w)) q₂}) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨u₁, u₂, h1, h12, h2, hx1, hx2⟩
      have hV1 : IsOpen {u | S z < u ∧ u < u₂ ∧ C.coordinate z (.inr (.inl w)) u < a} :=
        (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_id
          continuous_const).inter (isOpen_lt (hc z) continuous_const))
      obtain ⟨q₁, hq₁⟩ := Rat.denseRange_cast.exists_mem_open hV1 ⟨u₁, h1, h12, hx1⟩
      have hV2 : IsOpen {u | (q₁ : ℝ) < u ∧ u < Tm z ∧ a < C.coordinate z (.inr (.inl w)) u} :=
        (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_id
          continuous_const).inter (isOpen_lt continuous_const (hc z)))
      obtain ⟨q₂, hq₂⟩ := Rat.denseRange_cast.exists_mem_open hV2 ⟨u₂, hq₁.2.1, h2, hx2⟩
      exact ⟨q₁, q₂, ⟨⟨⟨⟨hq₁.1, hq₂.1⟩, hq₂.2.1⟩, hq₁.2.2⟩, hq₂.2.2⟩⟩
    · rintro ⟨q₁, q₂, ⟨⟨⟨⟨h1, h12⟩, h2⟩, hx1⟩, hx2⟩⟩
      exact ⟨q₁, q₂, h1, h12, h2, hx1, hx2⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q₁ ↦ MeasurableSet.iUnion fun q₂ ↦ ?_
  exact (((((measurableSet_lt hS measurable_const).inter (measurableSet_lt measurable_const
    measurable_const)).inter (measurableSet_lt measurable_const hT)).inter
      (measurableSet_lt (hX q₁) measurable_const)).inter
        (measurableSet_lt measurable_const (hX q₂)))

/-- 04.21 (S3): the event that slot k is a renewed report is measurable. -/
theorem learningRun_renewedAct_measurable (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (o w : Fin N)
    (L U : ℝ) : MeasurableSet (C.renewedAct k o w L U) := by
  have hrec (j : ℕ) := learningRun_record_measurable C j
  have heq : C.renewedAct k o w L U = C.act k o L U ∩ ⋂ j ∈ Finset.range k,
      ({z | (C.record j z).2 = .inl o}ᶜ ∪
        {z | C.renewedBetween w z (C.record j z).1 (C.record k z).1}) := by
    ext z
    simp only [LearningRun.renewedAct, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range,
      mem_union, mem_compl_iff]
    refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ ?_, fun h j hj s hs ↦ ?_⟩
    · by_cases ho : (C.record j z).2 = .inl o
      · exact Or.inr (h j hj _ (Prod.ext rfl ho))
      · exact Or.inl ho
    · rcases h j hj with h' | h'
      · exact absurd (by rw [hs]) h'
      · rwa [hs] at h'
  rw [heq]
  refine (learningRun_act_measurable C k o L U).inter
    (Finset.measurableSet_biInter _ fun j _ ↦ ?_)
  have hsnd : MeasurableSet {z | (C.record j z).2 = Sum.inl o} := by
    have h : {z | (C.record j z).2 = Sum.inl o} =
        C.record j ⁻¹' (univ ×ˢ (Sum.inl '' {o})) := by
      ext z
      simp [eq_comm]
    rw [h]
    exact hrec j (MeasurableSet.univ.prod (MeasurableSet.inl_image (measurableSet_singleton o)))
  exact hsnd.compl.union (learningRun_renewedBetween_measurable C w
    (measurable_fst.comp (hrec j)) (measurable_fst.comp (hrec k)))

theorem learningRun_renewedCount_integrable (C : LearningRun Ω N n T Λ J 𝒩) (o w : Fin N)
    (L U : ℝ) : Integrable (C.renewedCount o w L U) C.data.μ := by
  unfold LearningRun.renewedCount
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_const (1 : ℝ)).indicator (learningRun_renewedAct_measurable C k o w L U)

/-- 04.21 (S3): renewed reports are among the report acts, so their count is at most the
report count. -/
theorem learningRun_renewedCount_le (C : LearningRun Ω N n T Λ J 𝒩) (o w : Fin N) (L U : ℝ)
    (z : Ω) : C.renewedCount o w L U z ≤ C.reportCount o L U z :=
  Finset.sum_le_sum fun _ _ ↦ indicator_le_indicator_of_subset (fun _ h ↦ h.1)
    (fun _ ↦ zero_le_one) z

/-- 04.21 (S2): the thought's exit and renewed entry after time τ on the reference of draw z,
with the report held off until the entry: the thought's activity is below the awareness bar by
more than the state error at an exit time after τ, above it by more than the error at a later
entry time ≤ H, and the report output's read is below the action bar minus the score error on
(τ, entry]. -/
structure ReportRenewal (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (o w : Fin N) (τ : ℝ) where
  exitTime : ℝ
  entryTime : ℝ
  exit_after : τ < exitTime
  entry_after : exitTime < entryTime
  entry_within : entryTime ≤ C.horizon
  exit : C.refAct z w exitTime < C.data.reads.awarenessBar - C.control.error
  entry : C.data.reads.awarenessBar + C.control.error < C.refAct z w entryTime
  quiet : ∀ t ∈ Ioc τ entryTime, C.score z o t < C.data.reads.actionBar - C.error

/-- 04.21 (S2): on the corridor event, a renewal after τ≥0 makes any act of o after τ a renewed
report relative to every act at or before τ. -/
theorem ReportRenewal.renews {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {o w : Fin N} {τ : ℝ}
    (R : ReportRenewal C z o w τ) (hz : z ∈ C.good) (hτ : 0 ≤ τ) {s t : ℝ} (hs : s ≤ τ)
    (he : ∃ k, ((C.schedule z).search k).event = some (t, o)) (ht : τ < t) :
    C.renewedBetween w z s t := by
  obtain ⟨k, he⟩ := he
  have hent : R.entryTime < t := by
    by_contra hn
    have := R.quiet t ⟨ht, le_of_not_gt hn⟩
    linarith [(learningRun_event_score C hz he).2]
  have hx := abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl w)) R.exitTime
    ⟨by linarith [R.exit_after], (R.entry_after.le.trans R.entry_within)⟩)
  have hn := abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl w)) R.entryTime
    ⟨by linarith [R.exit_after, R.entry_after], R.entry_within⟩)
  have e1 := R.exit
  have e2 := R.entry
  unfold LearningRun.refAct at e1 e2
  exact ⟨R.exitTime, R.entryTime, by linarith [R.exit_after], R.entry_after, hent,
    by linarith [hx.2], by linarith [hn.1]⟩

/-- 04.21 (S2)–(S3): the lower count of renewed reports. On the corridor event, with every other
output below the bar minus the error on [L,U]⊆[0,H] and no act in the last θ-r before L (0≤r≤t₀):
if o's reference score is at the bar plus the error at L+t₀ and, after each act of o at τ∈[L,U]
with τ+d≤U, at τ+d, d≥θ; and if after every act of o, before the window or in it with τ+d≤U, the
thought w leaves awareness and re-enters it with the report held off until the re-entry (the
reset of (S2)), then o makes at least [1+⌊(U-L-t₀)/d⌋]_+ renewed reports of w in [L,U]. The first
needs no renewal inside the window: a thought renewed before it, or never reported, counts. -/
theorem learningRun_renewed_lower (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω} (hz : z ∈ C.good)
    (o w : Fin N) {L U r t0 d : ℝ} (hL : 0 ≤ L) (hU : U ≤ C.horizon) (hr : 0 ≤ r)
    (hrt : r ≤ t0) (hd : C.data.pause false ≤ d) (hout : C.data.reads.outputs o = true)
    (pending : ∀ t ∈ Ico (L + r - C.data.pause false) L, 0 ≤ t → ∀ j,
      C.data.reads.outputs j = true → C.score z j t < C.data.reads.actionBar - C.error)
    (first : L + t0 ≤ U → C.data.reads.actionBar + C.error ≤ C.score z o (L + t0))
    (priorRenewal : ∀ k τ, C.record k z = (τ, .inl o) → τ < L → ReportRenewal C z o w τ)
    (rivals : ∀ j, j ≠ o → C.data.reads.outputs j = true → ∀ t ∈ Icc L U,
      C.score z j t < C.data.reads.actionBar - C.error)
    (cycle : ∀ k τ, C.record k z = (τ, .inl o) → τ ∈ Icc L U → τ + d ≤ U →
      C.data.reads.actionBar + C.error ≤ C.score z o (τ + d))
    (cycleRenewal : ∀ k τ, C.record k z = (τ, .inl o) → τ ∈ Icc L U → τ + d ≤ U →
      ReportRenewal C z o w τ) :
    ((1 + ⌊(U - L - t0) / d⌋).toNat : ℝ) ≤ C.renewedCount o w L U z := by
  classical
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  have hdp : 0 < d := hθ.trans_le hd
  have hnn : 0 ≤ C.renewedCount o w L U z :=
    Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rcases lt_or_ge U (L + t0) with hlt | hge
  · have : (1 + ⌊(U - L - t0) / d⌋).toNat = 0 := by
      apply Int.toNat_eq_zero.mpr
      have : ⌊(U - L - t0) / d⌋ < 0 :=
        Int.floor_lt.mpr (by push_cast; exact div_neg_of_neg_of_pos (by linarith) hdp)
      omega
    rw [this, Nat.cast_zero]
    exact hnn
  set m := ⌊(U - L - t0) / d⌋₊ with hm
  have hx : 0 ≤ (U - L - t0) / d := div_nonneg (by linarith) hdp.le
  have htoNat : (1 + ⌊(U - L - t0) / d⌋).toNat = m + 1 := by
    rw [← Int.natCast_floor_eq_floor hx, ← hm]
    omega
  rw [htoNat]
  obtain ⟨k0, t0', he0, ht0', hbefore⟩ := learningRun_first_act C hz o hL hr (by linarith)
    (by linarith) hout pending (first hge)
    (fun j hj hjo t ht ↦ rivals j hj hjo t ⟨ht.1, ht.2.trans hge⟩)
  have hacts : ∀ i ≤ m, ∃ s, ((C.schedule z).search (k0 + i)).event = some (s, o) ∧
      s ∈ Icc L (L + t0 + i * d) ∧ z ∈ C.renewedAct (k0 + i) o w L U := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.add_zero]
      refine ⟨t0', he0, ⟨ht0'.1, by simpa using ht0'.2⟩, ?_⟩
      have hr0 := (learningRun_record_inl C _ z t0' o).mpr he0
      refine ⟨?_, fun j hj s hs ↦ ?_⟩
      · simp only [LearningRun.act, mem_ofPred_eq, hr0]
        exact ⟨trivial, ht0'.1, by linarith [ht0'.2]⟩
      · rw [hr0]
        have hej := (learningRun_record_inl C j z s o).mp hs
        have hsL := hbefore j (by simpa using hj) s o hej
        have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg j) hθ.le).trans
          (learningRun_slot_time C z j s o hej)
        exact (priorRenewal j s hs hsL).renews hz hs0 le_rfl ⟨k0, he0⟩ (by linarith [ht0'.1])
    | succ i ih =>
      intro hi
      rw [show k0 + (i + 1) = k0 + i + 1 by omega]
      obtain ⟨s, he, hs, -⟩ := ih (by omega)
      have him : ((i + 1 : ℕ) : ℝ) ≤ (U - L - t0) / d :=
        Nat.le_floor_iff hx |>.mp (show i + 1 ≤ m from hi)
      rw [le_div_iff₀ hdp] at him
      push_cast at him ⊢
      have hsd : s + d ≤ U := by nlinarith [hs.2]
      have hrs := (learningRun_record_inl C _ z s o).mpr he
      obtain ⟨t, he', ht⟩ := learningRun_next_act C hz o he hd (hsd.trans hU) hout
        (cycle _ s hrs ⟨hs.1, by linarith⟩ hsd)
        (fun j hj hjo u hu ↦ rivals j hj hjo u ⟨by linarith [hs.1, hu.1], hu.2.trans hsd⟩)
      refine ⟨t, he', ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩, ?_⟩
      have hrt' := (learningRun_record_inl C _ z t o).mpr he'
      refine ⟨?_, fun j hj s' hs' ↦ ?_⟩
      · simp only [LearningRun.act, mem_ofPred_eq, hrt']
        exact ⟨trivial, by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      · rw [hrt']
        have hej := (learningRun_record_inl C j z s' o).mp hs'
        have hs's : s' ≤ s := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (show j < k0 + i + 1 by omega)) with hlt | heq
          · linarith [learningRun_slot_spacing C z hej (k0 + i) hlt s o he]
          · subst heq
            rw [he] at hej
            have := (Option.some_injective _ hej)
            rw [Prod.mk.injEq] at this
            linarith [this.1]
        exact (cycleRenewal _ s hrs ⟨hs.1, by linarith⟩ hsd).renews hz (hL.trans hs.1) hs's
          ⟨_, he'⟩ (by linarith [ht.1])
  unfold LearningRun.renewedCount
  rw [slot_indicator_sum]
  have hsub : (Finset.range (m + 1)).image (fun i ↦ k0 + i) ⊆
      (Finset.range (1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊)).filter
        (fun k ↦ z ∈ C.renewedAct k o w L U) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨s, he, -, hren⟩ := hacts i (by simpa [Nat.lt_succ_iff] using hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (learningRun_slot_index C z he), hren⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_right_injective k0), Finset.card_range] at hcard
  exact_mod_cast hcard

/-- 04.21 (S3): the upper count. If every act of b in [L,U] is at or after L+t₀ and no act of
b in [L,U] follows another within d, b acts at most [1+⌊(U-L-t₀)/max{θ,d}⌋]_+ times in
[L,U]: successive acts are at least max{θ,d} apart. -/
theorem learningRun_count_upper (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin N)
    {L U t0 d : ℝ}
    (first : ∀ k t, ((C.schedule z).search k).event = some (t, b) → t ∈ Icc L U → L + t0 ≤ t)
    (spaced : ∀ j k t s, j < k → ((C.schedule z).search j).event = some (t, b) →
      ((C.schedule z).search k).event = some (s, b) → t ∈ Icc L U → s ∈ Icc L U →
        t + d ≤ s) :
    C.reportCount b L U z ≤
      ((1 + ⌊(U - L - t0) / max (C.data.pause false) d⌋).toNat : ℝ) := by
  classical
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  set D := max (C.data.pause false) d with hD
  have hDp : 0 < D := hθ.trans_le (le_max_left _ _)
  unfold LearningRun.reportCount
  rw [slot_indicator_sum]
  set F := (Finset.range (1 + ⌊(C.horizon : ℝ) / C.data.pause false⌋₊)).filter
    (fun k ↦ z ∈ C.act k b L U)
  have hmem : ∀ k ∈ F, ((C.schedule z).search k).event = some ((C.record k z).1, b) ∧
      (C.record k z).1 ∈ Icc L U := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    simp only [LearningRun.act, mem_ofPred_eq] at hk'
    refine ⟨(learningRun_record_inl C k z _ b).mp ?_, hk'.2⟩
    exact Prod.ext rfl hk'.1
  rcases F.eq_empty_or_nonempty with h0 | ⟨k1, hk1⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    exact Nat.cast_nonneg _
  have hy : 0 ≤ (U - L - t0) / D := by
    obtain ⟨he, ht⟩ := hmem k1 hk1
    have := first k1 _ he ht
    exact div_nonneg (by linarith [ht.2]) hDp.le
  have htoNat : (1 + ⌊(U - L - t0) / D⌋).toNat = ⌊(U - L - t0) / D⌋₊ + 1 := by
    rw [← Int.natCast_floor_eq_floor hy]
    omega
  rw [htoNat]
  let φ : ℕ → ℕ := fun k ↦ ⌊((C.record k z).1 - (L + t0)) / D⌋₊
  have hmaps : ∀ k ∈ F, φ k ∈ Finset.range (⌊(U - L - t0) / D⌋₊ + 1) := by
    intro k hk
    obtain ⟨_, ht⟩ := hmem k hk
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    exact div_le_div_of_nonneg_right (by linarith [ht.2]) hDp.le
  have hinj : Set.InjOn φ F := by
    have key : ∀ j ∈ F, ∀ k ∈ F, j < k → φ j < φ k := by
      intro j hj k hk hjk
      obtain ⟨hej, htj⟩ := hmem j hj
      obtain ⟨hek, htk⟩ := hmem k hk
      have h1 := learningRun_slot_spacing C z hej k hjk _ _ hek
      have h2 := spaced j k _ _ hjk hej hek htj htk
      have hDle : (C.record j z).1 + D ≤ (C.record k z).1 := by
        rcases le_total (C.data.pause false) d with h | h
        · rw [hD, max_eq_right h]; exact h2
        · rw [hD, max_eq_left h]; exact h1
      have hj0 : 0 ≤ ((C.record j z).1 - (L + t0)) / D :=
        div_nonneg (by linarith [first j _ hej htj]) hDp.le
      have hstep : ((C.record j z).1 - (L + t0)) / D + 1 ≤
          ((C.record k z).1 - (L + t0)) / D := by
        rw [div_add_one hDp.ne']
        exact div_le_div_of_nonneg_right (by linarith) hDp.le
      have := Nat.floor_le_floor hstep
      rw [Nat.floor_add_one hj0] at this
      change ⌊((C.record j z).1 - (L + t0)) / D⌋₊ < ⌊((C.record k z).1 - (L + t0)) / D⌋₊
      omega
    intro j hj k hk hjk
    rcases lt_trichotomy j k with h | h | h
    · exact absurd hjk (key j hj k hk h).ne
    · exact h
    · exact absurd hjk (key k hk j hj h).ne'
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- 04.21 (S4): the slot bound B. In any draw b acts at most [1+⌊(U-L)/θ⌋]_+ times in
[L,U]: successive acts are at least one pause apart. -/
theorem learningRun_count_le_slots (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin N)
    (L U : ℝ) :
    C.reportCount b L U z ≤ ((1 + ⌊(U - L) / C.data.pause false⌋).toNat : ℝ) := by
  have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
  have h := learningRun_count_upper C z b (L := L) (U := U) (t0 := 0) (d := 0)
    (fun _ _ _ ht ↦ by linarith [ht.1])
    (fun j k t s hjk hj hk _ _ ↦ by
      have := learningRun_slot_spacing C z hj k hjk s b hk
      linarith)
  rwa [sub_zero, max_eq_left hθ.le] at h

/-- 04.21 (S3): the upper count from the reference. On the corridor event, if b's reference
score is below the bar minus the error on [L,L+t₀) and, after each act of b at τ∈[L,U], on
(τ,τ+d) up to H, then b acts at most [1+⌊(U-L-t₀)/max{θ,d}⌋]_+ times in [L,U]⊆[0,H]. -/
theorem learningRun_count_upper_quiet (C : LearningRun Ω N n T Λ J 𝒩) {z : Ω}
    (hz : z ∈ C.good) (b : Fin N) {L U t0 d : ℝ} (hU : U ≤ C.horizon)
    (first : ∀ t ∈ Ico L (L + t0), t ≤ C.horizon →
      C.score z b t < C.data.reads.actionBar - C.error)
    (cycle : ∀ k τ, C.record k z = (τ, .inl b) → τ ∈ Icc L U → ∀ t ∈ Ioo τ (τ + d),
      t ≤ C.horizon → C.score z b t < C.data.reads.actionBar - C.error) :
    C.reportCount b L U z ≤
      ((1 + ⌊(U - L - t0) / max (C.data.pause false) d⌋).toNat : ℝ) := by
  apply learningRun_count_upper C z b
  · intro k t he ht
    by_contra hn
    have := first t ⟨ht.1, lt_of_not_ge hn⟩ (ht.2.trans hU)
    linarith [(learningRun_event_score C hz he).2]
  · intro j k t s hjk hj hk ht hs
    by_contra hn
    have hsp := learningRun_slot_spacing C z hj k hjk s b hk
    have hθ : 0 < C.data.pause false := (C.schedule z).positive_pause
    have := cycle j t ((learningRun_record_inl C j z t b).mpr hj) ht s
      ⟨by linarith, lt_of_not_ge hn⟩ (hs.2.trans hU)
    linarith [(learningRun_event_score C hz hk).2]

/-- 04.21 (S4), 04.17a (C8): a nonnegative integrable count at least n≥0 on the corridor event
has mean at least n(1-ε), with ε the corridor failure. -/
theorem learningRun_count_mean_lower (C : LearningRun Ω N n T Λ J 𝒩) {f : Ω → ℝ}
    (hf : Integrable f C.data.μ) (hf0 : ∀ z, 0 ≤ f z) {nl : ℝ} (hn : 0 ≤ nl)
    (h : ∀ z ∈ C.good, nl ≤ f z) :
    nl * (1 - C.control.failure) ≤ ∫ z, f z ∂C.data.μ := by
  obtain ⟨hmeas, hgood, -⟩ := learningRun_good_spec C
  have hle : ∀ z, C.good.indicator (fun _ ↦ nl) z ≤ f z := by
    intro z
    by_cases hz : z ∈ C.good
    · rw [indicator_of_mem hz]
      exact h z hz
    · rw [indicator_of_notMem hz]
      exact hf0 z
  have hm := integral_mono ((integrable_const nl).indicator hmeas) hf hle
  rw [integral_indicator_const nl hmeas, smul_eq_mul] at hm
  nlinarith

/-- 04.21 (S4), 04.17a (C8): an integrable count at most n on the corridor event and at most B≥n
in every draw has mean at most n+(B-n)ε, with ε the corridor failure. -/
theorem learningRun_count_mean_upper (C : LearningRun Ω N n T Λ J 𝒩) {f : Ω → ℝ}
    (hf : Integrable f C.data.μ) {nu B : ℝ} (hnB : nu ≤ B) (h : ∀ z ∈ C.good, f z ≤ nu)
    (hB : ∀ z, f z ≤ B) :
    ∫ z, f z ∂C.data.μ ≤ nu + (B - nu) * C.control.failure := by
  obtain ⟨hmeas, -, hbad⟩ := learningRun_good_spec C
  have hle : ∀ z, f z ≤
      C.good.indicator (fun _ ↦ nu) z + C.goodᶜ.indicator (fun _ ↦ B) z := by
    intro z
    by_cases hz : z ∈ C.good
    · rw [indicator_of_mem hz, indicator_of_notMem (notMem_compl_iff.mpr hz), add_zero]
      exact h z hz
    · rw [indicator_of_notMem hz, indicator_of_mem (mem_compl hz), zero_add]
      exact hB z
  have hm := integral_mono hf
    (((integrable_const nu).indicator hmeas).add ((integrable_const B).indicator hmeas.compl))
    hle
  simp only [Pi.add_apply] at hm
  rw [integral_add ((integrable_const nu).indicator hmeas)
    ((integrable_const B).indicator hmeas.compl), integral_indicator_const nu hmeas,
    integral_indicator_const B hmeas.compl, smul_eq_mul, smul_eq_mul] at hm
  have hg : C.data.μ.real C.good = 1 - C.data.μ.real C.goodᶜ := by
    linarith [probReal_add_probReal_compl (μ := C.data.μ) hmeas]
  rw [hg] at hm
  linarith [mul_le_mul_of_nonneg_right hbad (sub_nonneg.mpr hnB)]

/-- 04.21 (S2)–(S3): the report read held below the bar on [s,s+e) on the reference of draw z:
the report activity at s is at most x₊, its target at most U on (s,s+e), and while the activity
is under the held curve from x₊ toward U the report read is below the action bar minus the
score error. -/
structure ReportHeld (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin N) (s e : ℝ) where
  s_nonneg : 0 ≤ s
  start : ℝ
  start_ge : C.refAct z b s ≤ start
  target : ℝ
  target_ge : ∀ u ∈ Ioo s (s + e), (C.reference z).target b u ≤ target
  read : ∀ t ∈ Ico s (s + e), t ≤ C.horizon →
    C.refAct z b t ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν target start
      (t - s) → C.score z b t < C.data.reads.actionBar - C.error

theorem ReportHeld.below {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {b : Fin N} {s e : ℝ}
    (W : ReportHeld C z b s e) : ∀ t ∈ Ico s (s + e), t ≤ C.horizon →
      C.score z b t < C.data.reads.actionBar - C.error := fun t ht htH ↦
  W.read t ht htH (learningRun_refAct_upper C z b W.s_nonneg ht.1 htH W.start_ge
    fun u hu ↦ W.target_ge u ⟨hu.1, hu.2.trans_lt ht.2⟩)

/-- 04.21 (S2)–(S3): the upper report cycle after a report at τ on the reference of draw z: no
qualifying report during the reset (τ,τ+ℓ), ℓ≥0, then the report read held below the bar on
[τ+ℓ,τ+d). -/
structure ReportReturnUpper (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin N) (τ d : ℝ) where
  reset : ℝ
  quiet : ∀ t ∈ Ioo τ (τ + reset), t ≤ C.horizon →
    C.score z b t < C.data.reads.actionBar - C.error
  held : ReportHeld C z b (τ + reset) (d - reset)

theorem ReportReturnUpper.below {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {b : Fin N} {τ d : ℝ}
    (W : ReportReturnUpper C z b τ d) : ∀ t ∈ Ioo τ (τ + d), t ≤ C.horizon →
      C.score z b t < C.data.reads.actionBar - C.error := by
  intro t ht htH
  rcases lt_or_ge t (τ + W.reset) with h | h
  · exact W.quiet t ⟨ht.1, h⟩ htH
  · exact W.held.below t ⟨h, by linarith [ht.2]⟩ htH

/-- 04.21 (S2)–(S3): the lower report cycle after a report at τ (or from the start of a window
at τ) on the reference of draw z: at the end τ+ℓ of a reset, 0≤ℓ≤d, the report activity is at
least x₋; its target is at least L on (τ+ℓ,τ+d]; the held curve from x₋ toward L reaches need
by τ+d; and from need the report read is at the action bar plus the score error. -/
structure ReportReturnLower (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin N) (τ d : ℝ) where
  reset : ℝ
  reset_nonneg : 0 ≤ reset
  reset_le : reset ≤ d
  start : ℝ
  start_le : start ≤ C.refAct z b (τ + reset)
  target : ℝ
  target_le : ∀ u ∈ Ioc (τ + reset) (τ + d), target ≤ (C.reference z).target b u
  need : ℝ
  reach : need ≤ referenceActivity C.data.toPhysicalNoiseData.data.activity.ν target start
    (d - reset)
  read : need ≤ C.refAct z b (τ + d) → C.data.reads.actionBar + C.error ≤ C.score z b (τ + d)

theorem ReportReturnLower.qualifies {C : LearningRun Ω N n T Λ J 𝒩} {z : Ω} {b : Fin N}
    {τ d : ℝ} (W : ReportReturnLower C z b τ d) (hτ : 0 ≤ τ) (hH : τ + d ≤ C.horizon) :
    C.data.reads.actionBar + C.error ≤ C.score z b (τ + d) := by
  have h := learningRun_refAct_lower C z b (add_nonneg hτ W.reset_nonneg)
    (by linarith [W.reset_le]) hH W.start_le W.target_le
  rw [show τ + d - (τ + W.reset) = d - W.reset by ring] at h
  exact W.read (W.reach.trans h)

/-- 04.21 (S3)–(S4), 04.17a (C8): the mean separation of renewed-report counts in two
applications. In A, on its corridor event, report output o's read returns to the bar within t₀ of
L and within d≥θ of each act of o in [L,U]⊆[0,H] (the lower cycles), with the thought w leaving
awareness and re-entering it after each act of o, before the window or in it, before the next
report (the renewals of (S2)), no
act in the last θ-r before L (0≤r≤t₀) and every other output below the bar on [L,U]; in A', o's
read stays below the bar for t₀'≥0 from L' and for d' after each act of o in [L',U']⊆[0,H'] (the
upper cycles). Then E N_A - E N_A' ≥ (n-n') - nε - (B-n')ε', N the renewed-report counts of w,
n=[1+⌊(U-L-t₀)/d⌋]_+, n'=[1+⌊(U'-L'-t₀')/max{θ',d'}⌋]_+, B=[1+⌊(U'-L')/θ'⌋]_+ and ε, ε' the
two corridor failures. -/
theorem learningRun_count_separation (A A' : LearningRun Ω N n T Λ J 𝒩) (o w : Fin N)
    {L U r t0 d L' U' t0' d' : ℝ} (hL : 0 ≤ L) (hU : U ≤ A.horizon) (hr : 0 ≤ r)
    (hrt : r ≤ t0) (hd : A.data.pause false ≤ d)
    (hU' : U' ≤ A'.horizon) (hLU' : L' ≤ U') (ht0' : 0 ≤ t0')
    (output : A.data.reads.outputs o = true)
    (pending : ∀ z ∈ A.good, ∀ t ∈ Ico (L + r - A.data.pause false) L, 0 ≤ t → ∀ j,
      A.data.reads.outputs j = true → A.score z j t < A.data.reads.actionBar - A.error)
    (first : ∀ z ∈ A.good, L + t0 ≤ U → ReportReturnLower A z o L t0)
    (priorRenewal : ∀ z ∈ A.good, ∀ k τ, A.record k z = (τ, .inl o) → τ < L →
      ReportRenewal A z o w τ)
    (cycle : ∀ z ∈ A.good, ∀ k τ, A.record k z = (τ, .inl o) → τ ∈ Icc L U →
      τ + d ≤ U → ReportReturnLower A z o τ d)
    (cycleRenewal : ∀ z ∈ A.good, ∀ k τ, A.record k z = (τ, .inl o) → τ ∈ Icc L U →
      τ + d ≤ U → ReportRenewal A z o w τ)
    (rivals : ∀ z ∈ A.good, ∀ j, j ≠ o → A.data.reads.outputs j = true →
      ∀ t ∈ Icc L U, A.score z j t < A.data.reads.actionBar - A.error)
    (first' : ∀ z ∈ A'.good, ReportHeld A' z o L' t0')
    (cycle' : ∀ z ∈ A'.good, ∀ k τ, A'.record k z = (τ, .inl o) → τ ∈ Icc L' U' →
      ReportReturnUpper A' z o τ d') :
    let nA : ℝ := (1 + ⌊(U - L - t0) / d⌋).toNat
    let nA' : ℝ := (1 + ⌊(U' - L' - t0') / max (A'.data.pause false) d'⌋).toNat
    let B : ℝ := (1 + ⌊(U' - L') / A'.data.pause false⌋).toNat
    nA - nA' - nA * A.control.failure - (B - nA') * A'.control.failure ≤
      (∫ z, A.renewedCount o w L U z ∂A.data.μ) -
        ∫ z, A'.renewedCount o w L' U' z ∂A'.data.μ := by
  intro nA nA' B
  have hA : ∀ z ∈ A.good, nA ≤ A.renewedCount o w L U z := fun z hz ↦
    learningRun_renewed_lower A hz o w hL hU hr hrt hd output (pending z hz)
      (fun h ↦ (first z hz h).qualifies hL (h.trans hU)) (priorRenewal z hz) (rivals z hz)
      (fun k τ hrec hτ hτd ↦ (cycle z hz k τ hrec hτ hτd).qualifies (hL.trans hτ.1)
        (hτd.trans hU)) (cycleRenewal z hz)
  have hA' : ∀ z ∈ A'.good, A'.renewedCount o w L' U' z ≤ nA' := fun z hz ↦
    (learningRun_renewedCount_le A' o w L' U' z).trans
      (learningRun_count_upper_quiet A' hz o hU' (first' z hz).below
        (fun k τ hrec hτ ↦ (cycle' z hz k τ hrec hτ).below))
  have hθ : 0 < A'.data.pause false := A'.data.pause_pos false
  have hq : (U' - L' - t0') / max (A'.data.pause false) d' ≤ (U' - L') / A'.data.pause false := by
    rcases le_total 0 (U' - L' - t0') with h | h
    · calc (U' - L' - t0') / max (A'.data.pause false) d'
          ≤ (U' - L' - t0') / A'.data.pause false :=
            div_le_div_of_nonneg_left h hθ (le_max_left _ _)
        _ ≤ (U' - L') / A'.data.pause false := div_le_div_of_nonneg_right (by linarith) hθ.le
    · exact (div_nonpos_of_nonpos_of_nonneg h (hθ.le.trans (le_max_left _ _))).trans
        (div_nonneg (by linarith) hθ.le)
  have hnB : nA' ≤ B :=
    Nat.cast_le.mpr (Int.toNat_le_toNat (add_le_add_right (Int.floor_mono hq) 1))
  have m1 := learningRun_count_mean_lower A (learningRun_renewedCount_integrable A o w L U)
    (fun z ↦ Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Nat.cast_nonneg _) hA
  have m2 := learningRun_count_mean_upper A' (learningRun_renewedCount_integrable A' o w L' U')
    hnB hA' (fun z ↦ (learningRun_renewedCount_le A' o w L' U' z).trans
      (learningRun_count_le_slots A' z o L' U'))
  linarith

end
end MindFormal
