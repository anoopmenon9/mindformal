import MindFormal.Run.ReadinessAnswer
import MindFormal.Run.CompletedPath

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RetainedClock

/-- 24.10: a mark at the closed endpoint is detected by a full remaining
refractory duration. This follows from the native last event and spacing,
including an empty prefix; it is not an extra coordinate of the state. -/
theorem native_endpoint_iff {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g f H ρ) (hH : 0 ≤ H) :
    ((release ρ (nativeActionHistory S) - H).toNNReal : ℝ) = ρ ↔
      ∃ k i, (S.search k).event = some (H,i) := by
  have hp := S.positive_pause
  constructor
  · intro h
    have hn : nextIndex (nativeActionHistory S) ≠ 0 := by
      intro hn
      simp only [release, hn, ite_true, zero_sub,
        Real.toNNReal_of_nonpos (neg_nonpos.mpr hH), NNReal.coe_zero] at h
      linarith
    obtain ⟨t,i,hi⟩ := native_last_exists S hn
    have hr : release ρ (nativeActionHistory S) = t + ρ := by
      rw [release, ite_eq_right hn]
      change (match (S.search (nextIndex (nativeActionHistory S) - 1)).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).1 + ρ = _
      rw [hi]
    rw [hr] at h
    have ht : t = H := by
      by_cases hpos : 0 ≤ t + ρ - H
      · rw [Real.coe_toNNReal _ hpos] at h
        linarith
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hpos), NNReal.coe_zero] at h
        linarith
    exact ⟨_,i,ht ▸ hi⟩
  · rintro ⟨k,i,hk⟩
    have hkn := native_hit_before_next S hk
    have hn : nextIndex (nativeActionHistory S) ≠ 0 := by omega
    obtain ⟨t,j,hj⟩ := native_last_exists S hn
    have hk' : k = nextIndex (nativeActionHistory S) - 1 := by
      by_contra hne
      have hsep := native_event_separated S (show k <
        nextIndex (nativeActionHistory S) - 1 by omega) hk hj
      have ht := ((S.search _).attained t j hj).2.1
      linarith
    have hr : release ρ (nativeActionHistory S) = H + ρ := by
      rw [release, ite_eq_right hn]
      change (match (S.search (nextIndex (nativeActionHistory S) - 1)).event with
        | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)).1 + ρ = _
      rw [← hk', hk]
    rw [hr]
    simp [hp.le]

/-- 24.10: the label of an endpoint mark is recovered by the original
guard, score and priority at that endpoint. Thus the closed-past indicator
can be read from current arrays and remaining release, without a record field. -/
theorem native_endpoint_label_iff {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g f H ρ) (hH : 0 ≤ H) (i : Fin N) :
    (∃ k, (S.search k).event = some (H,i)) ↔
      ((release ρ (nativeActionHistory S) - H).toNNReal : ℝ) = ρ ∧
      0 ≤ g H i ∧ (∀ j, 0 ≤ g H j → f H j ≤ f H i) ∧
      (∀ j, 0 ≤ g H j → f H j = f H i → i ≤ j) := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(native_endpoint_iff S hH).mpr ⟨k,i,hk⟩,
      ((S.search k).attained H i hk).2.2, (S.search k).maximal H i hk,
      (S.search k).priority H i hk⟩
  · rintro ⟨hr,hg,hm,hp⟩
    obtain ⟨k,j,hk⟩ := (native_endpoint_iff S hH).mp hr
    have hj := ((S.search k).attained H j hk).2.2
    have hs : f H j = f H i := le_antisymm (hm j hj)
      ((S.search k).maximal H j hk i hg)
    have he : j = i := le_antisymm ((S.search k).priority H j hk i hg hs.symm)
      (hp j hj hs)
    exact ⟨k,he ▸ hk⟩

end RetainedClock

namespace CurrentSegmentProgram
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

/-- 24.10: the activity coordinates of the existing computed continuation,
extended constantly outside its horizon solely to use the common read. -/
def readActivity (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (p : P.State × Source) (t : ℝ) : Fin (N a) → ℝ :=
  mindActivity (((P.residual p).response (P.residual p).history).IccExtend
    P.horizon_nonneg t a).val

/-- 24.10: evaluation at a variable recorded time is jointly measurable
for the constructed continuous physical path; memory may still jump. -/
theorem readActivity_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (i : Fin (N a)) :
    Measurable (fun q : (P.State × Source) × ℝ ↦ P.readActivity a q.1 q.2 i) := by
  have ht : Measurable (fun q : (P.State × Source) × ℝ ↦
      projIcc 0 H P.horizon_nonneg q.2) := continuous_projIcc.measurable.comp measurable_snd
  have hx := continuous_eval.measurable.comp
    ((P.constructed_measurable.2.comp measurable_fst).prodMk ht)
  exact (measurable_pi_apply (.inr (.inl i))).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply a).comp hx))

/-- 24.10: each activity coordinate stays continuous; this property is
derived from the existing residual solver, not a condition on the instrument. -/
theorem readActivity_continuous (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (p : P.State × Source) (i : Fin (N a)) :
    Continuous (fun t : ℝ≥0 ↦ P.readActivity a p t i) := by
  exact ((continuous_apply _).comp (continuous_subtype_val.comp
    ((continuous_apply a).comp
      (((P.residual p).response (P.residual p).history).IccExtend
        P.horizon_nonneg).continuous))).comp continuous_subtype_val

attribute [local irreducible] readActivity

/-- 24.10: RD1.1's answer read is measurable on the actual computed
continuation, using its own native V history and activities at that history. -/
theorem answerRead_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) :
    MeasurableSet {p : P.State × Source | Readiness.answerRead (P.readActivity a p)
      ((P.residual p).history (a,false)).val.val Q bar clearance 0 H} := by
  apply Readiness.answerRead_measurable _ _ _ _ _ _ _
    (P.readActivity_measurable a) _ measurable_const measurable_const
  intro k
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp
      ((measurable_pi_apply (a,false)).comp P.constructed_measurable.1)))

set_option backward.isDefEq.respectTransparency true in
/-- 24.10: the control's false-understanding read is the same fixed-carrier
read on the computed continuous path, and is measurable without a native act. -/
theorem understandingRead_measurable
    (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) :
    MeasurableSet {p : P.State × Source | Readiness.understandingRead (P.readActivity a p)
      Q bar clearance 0 H} := by
  have eval (t : ℝ≥0) (i : Fin (N a)) :
      Measurable (fun p : P.State × Source ↦ P.readActivity a p t i) :=
    (P.readActivity_measurable a i).of_uncurry_right
      (f := fun (p : P.State × Source) (u : ℝ) ↦ P.readActivity a p u i) (y := (t : ℝ))
  have hm := Readiness.understandingRead_measurable (P.readActivity a) Q bar clearance
    0 ⟨H,P.horizon_nonneg⟩ eval
    (fun p i ↦ P.readActivity_continuous a p i)
  exact hm

end CurrentSegmentProgram

namespace CurrentSegmentProgram
variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]

/-- 24.10: recover a closed-past onset action from the current release
and the original native priority code. The endpoint lemma identifies this
slot on reached states; no additional history is put in the current state. -/
def onsetSlot (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (s : P.State) : ActionSlot (Fin (N a)) :=
  if ((s.1 a).2.2 false : ℝ) = P.pause (a,false) then
    nativeRecordHistorySlot (0, nativePriorityCode (P.guard (a,false) (s.1 a).1)
      (P.score (a,false) (s.1 a).1))
  else emptyActionSlot _

omit [Fintype A] [Nonempty A] in
/-- 24.10: the onset slot is known from the current state by finite
measurable native comparisons. No stopping or sufficiency premise is used. -/
theorem onsetSlot_measurable (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) : Measurable (P.onsetSlot a) := by
  have hx : Measurable (fun s : P.State ↦ (s.1 a).1) :=
    ((measurable_pi_apply a).comp measurable_fst).fst
  have hr : Measurable (fun s : P.State ↦ ((s.1 a).2.2 false : ℝ)) :=
    measurable_coe_nnreal_real.comp ((measurable_pi_apply false).comp
      (((measurable_pi_apply a).comp measurable_fst).snd.snd))
  exact (nativeRecordHistorySlot_measurable.comp (measurable_const.prodMk
    (nativePriorityCode_measurable.comp
      (((P.guard (a,false)).continuous.measurable.comp hx).prodMk
        ((P.score (a,false)).continuous.measurable.comp hx))))).ite
      (measurableSet_eq_fun hr measurable_const) measurable_const

omit [Fintype A] [Nonempty A] in
/-- 24.10: decoding the onset slot preserves exactly the native winner,
including ties and the empty-output case. Both sides concern one fixed label. -/
theorem onsetSlot_iff (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (s : P.State) (i : Fin (N a)) :
    P.onsetSlot a s = (0, Sum.inl i) ↔
      ((s.1 a).2.2 false : ℝ) = P.pause (a,false) ∧
      NativeWinner (P.guard (a,false) (s.1 a).1) (P.score (a,false) (s.1 a).1) i := by
  classical
  unfold onsetSlot
  by_cases hr : ((s.1 a).2.2 false : ℝ) = P.pause (a,false)
  · rw [ite_eq_left hr]
    simp only [hr, true_and, ← nativePriorityCode_winner]
    generalize nativePriorityCode (P.guard (a,false) (s.1 a).1)
      (P.score (a,false) (s.1 a).1) = c
    induction c using Fin.lastCases with
    | last =>
      simp only [nativeRecordHistorySlot, ite_true, emptyActionSlot, Prod.mk.injEq,
        true_and, reduceCtorEq, false_iff]
      intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      omega
    | cast j => simp [nativeRecordHistorySlot, Prod.ext_iff]
  · simp [hr, emptyActionSlot]

omit [Fintype A] [Nonempty A] in
/-- 24.10: the recovered onset slot has elapsed time zero, whether it
contains an actual action or the canonical absent marker. -/
theorem onsetSlot_time (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (s : P.State) : (P.onsetSlot a s).1 = 0 := by
  unfold onsetSlot nativeRecordHistorySlot
  split_ifs <;> rfl

/-- 24.10: the same native future record with the recovered onset slot
prepended. This is an output read, retaining the entry's inclusive convention. -/
def readRecord (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (p : P.State × Source) : ℕ → ActionSlot (Fin (N a))
  | 0 => P.onsetSlot a p.1
  | k+1 => ((P.residual p).history (a,false)).val.val k

attribute [local irreducible] readActivity

/-- 24.10: the common answer test remains measurable with its inclusive
onset slot. Activities and both parts of the record are constructed above. -/
theorem inclusive_answerRead_measurable
    (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) :
    MeasurableSet {p : P.State × Source | Readiness.answerRead (P.readActivity a p)
      (P.readRecord a p) Q bar clearance 0 H} := by
  apply Readiness.answerRead_measurable _ _ _ _ _ _ _
    (P.readActivity_measurable a) _ measurable_const measurable_const
  intro k
  cases k with
  | zero => exact (P.onsetSlot_measurable a).comp measurable_fst
  | succ k =>
    exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp
        ((measurable_pi_apply (a,false)).comp P.constructed_measurable.1)))

end CurrentSegmentProgram
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G) (admission : ∀ a, InstanceAdmission (I a))
  (constant : ∀ a, ConstantInstanceNoise (I a)) (complete : CompletedEquationGround G)
  (start : (a : A) → EquationStart G (N a) (n a) (T a) (Λ a))

local notation "E" => W.group admission constant complete start
local notation "X" => W.currentState admission constant complete start
local notation "P" => W.program admission constant complete start
local notation "fresh" => BrownianFiltration.continuousFuture
  (Sum.elim G.brownian W.world.privateSource)

/-- 24.10: on the homogeneous constant-loading class the recovered onset
slot is precisely a native act at the original onset, including onset zero.
It is a function of the existing current state, with no sufficiency premise. -/
theorem onsetSlot_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a)) :
    (P H).onsetSlot a (X τ ω) = (0, Sum.inl i) ↔
      ∃ k, ((E).data.globalData ω).finiteEvent (τ ω) (a,false) k = some ((τ ω : ℝ),i) := by
  rw [CurrentSegmentProgram.onsetSlot_iff]
  let D := ((E).data.globalData ω).toFinite (τ ω)
  let S := D.observe D.path (a,false)
  have hh : (D.history (a,false)).val = nativeActionHistory S :=
    (physical_group_solution D a).2 false
  have hx : ((E).data.globalData ω).path a (τ ω) =
      (D.path a).IccExtend D.horizon_nonneg (τ ω) := by
    rw [physicalGroupGlobal_path_eq _ (τ ω) (τ ω) le_rfl]
    exact (Set.IccExtend_val D.horizon_nonneg (D.path a)
      ⟨τ ω,(τ ω).coe_nonneg,le_rfl⟩).symm
  change (((RetainedClock.release (((E).mind a).pause false)
      (D.history (a,false)).val - τ ω).toNNReal : ℝ)
      = ((E).mind a).pause false ∧ NativeWinner
        (((E).mind a).reads.guards false (((E).data.globalData ω).path a (τ ω)))
        (((E).mind a).reads.scores false (((E).data.globalData ω).path a (τ ω))) i) ↔ _
  rw [hh, hx]
  exact (RetainedClock.native_endpoint_label_iff S (τ ω).coe_nonneg i).symm

/-- 24.10: the one activity read on the computed continuation equals the
original own-noise activity at every elapsed time in the window, on one
almost-sure event. The existing path restart supplies the identification. -/
theorem readActivity_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ a (t : ℝ), t ∈ Icc 0 (H : ℝ) →
      (P H).readActivity a (X τ ω, fresh τ ω) t =
        mindActivity (((E).data.globalData ω).path a (τ ω + t.toNNReal)).val := by
  filter_upwards [W.continuation_variable admission constant complete start τ (fun _ ↦ H)]
    with ω hω
  intro a t ht
  unfold CurrentSegmentProgram.readActivity
  change mindActivity ((Set.IccExtend H.coe_nonneg
    (fun s ↦ (((P H).residual (X τ ω, fresh τ ω)).response
      ((P H).residual (X τ ω, fresh τ ω)).history) s) t a).val) = _
  rw [Set.IccExtend_of_mem H.coe_nonneg _ ht]
  have he := hω.2 a ⟨t,ht⟩
  have ht' : t.toNNReal = (⟨t,ht.1⟩ : ℝ≥0) := Real.toNNReal_of_nonneg ht.1
  rw [ht']
  exact congrArg (fun s ↦ mindActivity s.val) he

/-- 24.10: the inclusive record read has exactly the original marks in
the onset window, with elapsed timestamps. The proof joins the recovered
closed-cut mark to the already identified strictly future native history. -/
theorem readRecord_actual (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ, ∀ a (t : ℝ), t ∈ Icc 0 (H : ℝ) → ∀ i : Fin (N a),
      (∃ k, (P H).readRecord a (X τ ω, fresh τ ω) k = (t, Sum.inl i)) ↔
        ∃ k, ((E).data.globalData ω).finiteEvent (τ ω + H) (a,false) k =
          some ((τ ω : ℝ) + t,i) := by
  filter_upwards [W.continuation_variable admission constant complete start τ (fun _ ↦ H)]
    with ω hω
  intro a t ht i
  let D := (E).data.globalData ω
  let c : HorizonTime ((τ ω + H : ℝ≥0) : ℝ) :=
    ⟨τ ω,(τ ω).coe_nonneg,by change (τ ω : ℝ) ≤ τ ω + H; linarith [H.coe_nonneg]⟩
  let j := RetainedClock.nextIndex ((D.toFinite (τ ω)).history (a,false)).val
  let S := (D.toFinite (τ ω + H)).observe (D.toFinite (τ ω + H)).path (a,false)
  have hh : (((P H).residual (X τ ω, fresh τ ω)).history (a,false)).val =
      nativeActionHistory ((D.toFinite (τ ω + H)).futureSchedule c (a,false)) :=
    congrArg (fun h ↦ (h (a,false)).val) hω.1.symm
  have hf (k : ℕ) :
      ((((P H).residual (X τ ω, fresh τ ω)).history (a,false)).val.val k = (t,Sum.inl i)) ↔
        D.finiteEvent (τ ω + H) (a,false) (j+k) = some ((τ ω : ℝ)+t,i) := by
    rw [hh]
    simp only [nativeActionHistory]
    rw [physicalGroupGlobal_future_event D (τ ω + H) c (a,false) k]
    have hc : (⟨(c : ℝ),c.property.1⟩ : ℝ≥0) = τ ω := by
      apply NNReal.eq
      rfl
    rw [hc]
    dsimp only [c]
    unfold j
    cases he : D.finiteEvent (τ ω+H) (a,false)
        (RetainedClock.nextIndex ((D.toFinite (τ ω)).history (a,false)).val+k) with
    | none => simp [emptyActionSlot]
    | some p =>
      rcases p with ⟨u,l⟩
      simp only [Option.map_some, Prod.mk.injEq, Sum.inl.injEq, Option.some.injEq]
      constructor <;> rintro ⟨ht,hi⟩ <;> refine ⟨?_,hi⟩ <;> linarith
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero =>
      have ht0 : t = 0 :=
        (congrArg Prod.fst hk).symm.trans ((P H).onsetSlot_time a (X τ ω))
      subst t
      have hon := (W.onsetSlot_actual admission constant complete start τ H ω a i).mp hk
      obtain ⟨k,hk⟩ := hon
      rw [physicalGroupGlobal_event_censor _ (τ ω) (τ ω+H) le_self_add] at hk
      exact ⟨k,by simpa using ((censorNativeEvent_some _ _ _).mp hk).1⟩
    | succ k => exact ⟨j+k,(hf k).mp hk⟩
  · rintro ⟨k,hk⟩
    by_cases ht0 : t = 0
    · subst t
      refine ⟨0, (W.onsetSlot_actual admission constant complete start τ H ω a i).mpr ⟨k,?_⟩⟩
      rw [physicalGroupGlobal_event_censor _ (τ ω) (τ ω+H) le_self_add]
      exact (censorNativeEvent_some _ _ _).mpr ⟨by simpa using hk,le_rfl⟩
    · have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hj : j ≤ k := by
        have he := RetainedClock.future_index S (τ ω) c.property.2 hk
          (by linarith : (τ ω : ℝ) < τ ω + t)
        have hc := physicalGroupGlobal_closed_history D (τ ω+H) c (a,false)
        change ((D.toFinite (τ ω)).history (a,false)).val =
          nativeActionHistory (S.closedPrefix (τ ω) c.property.2) at hc
        simpa only [j, hc] using he
      refine ⟨k-j+1,(hf (k-j)).mpr ?_⟩
      simpa only [Nat.add_sub_of_le hj] using hk

/-- RD6.1 on the restart class: RD1.1 read on the original physical
path and original native V record, with both endpoints included. -/
def answeredAfter (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.answerRead
    (fun t ↦ mindActivity (((E).data.globalData ω).path a t.toNNReal).val)
    ((((E).data.globalData ω).toFinite (τ ω+H)).history (a,false)).val.val
    Q bar clearance (τ ω) ((τ ω : ℝ)+H)}

/-- RD6.1's control read on its own original path. The same construction
is used for each arm; this definition supplies no comparison between arms. -/
def understoodAfter (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.understandingRead
    (fun t ↦ mindActivity (((E).data.globalData ω).path a t.toNNReal).val)
    Q bar clearance (τ ω) ((τ ω : ℝ)+H)}

/-- RD6.2: the original answer event is the common measurable read on
the existing computed continuation, including the state-known onset slot. -/
theorem answeredAfter_actual (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      ω ∈ W.answeredAfter admission constant complete start a Q bar clearance τ H ↔
        Readiness.answerRead ((P H).readActivity a (X τ ω, fresh τ ω))
          ((P H).readRecord a (X τ ω, fresh τ ω)) Q bar clearance 0 H := by
  filter_upwards [W.readActivity_actual admission constant complete start τ H,
    W.readRecord_actual admission constant complete start τ H] with ω hx hr
  apply Iff.symm
  apply Readiness.answerRead_shift
  · intro t ht
    rw [hx a t ht]
    congr 3
    apply NNReal.eq
    simp only [NNReal.coe_add, Real.coe_toNNReal _ ht.1,
      Real.coe_toNNReal _ (add_nonneg (τ ω).coe_nonneg ht.1)]
  · intro t ht i
    rw [hr a t ht i]
    apply exists_congr
    intro k
    let D := ((E).data.globalData ω).toFinite (τ ω+H)
    have hh : (D.history (a,false)).val = nativeActionHistory (D.observe D.path (a,false)) :=
      (physical_group_solution D a).2 false
    change ((E).data.globalData ω).finiteEvent (τ ω+H) (a,false) k =
      some ((τ ω : ℝ)+t,i) ↔ (D.history (a,false)).val.val k = ((τ ω : ℝ)+t,Sum.inl i)
    rw [hh]
    change ((D.observe D.path (a,false)).search k).event = some ((τ ω : ℝ)+t,i) ↔ _
    simp only [nativeActionHistory]
    cases he : ((D.observe D.path (a,false)).search k).event with
    | none => simp [emptyActionSlot]
    | some p => simp [Prod.ext_iff]

/-- RD6.2: the false-understanding event is exactly the same concurrent
carrier read on the control's constructed continuation. -/
theorem understoodAfter_actual (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    ∀ᵐ ω ∂G.μ,
      ω ∈ W.understoodAfter admission constant complete start a Q bar clearance τ H ↔
        Readiness.understandingRead ((P H).readActivity a (X τ ω, fresh τ ω))
          Q bar clearance 0 H := by
  filter_upwards [W.readActivity_actual admission constant complete start τ H] with ω hx
  apply Iff.symm
  apply Readiness.understandingRead_shift
  intro t ht
  rw [hx a t ht]
  congr 3
  apply NNReal.eq
  simp only [NNReal.coe_add, Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ (add_nonneg (τ ω).coe_nonneg ht.1)]

/-- Averaging helper: a proved measurable read and a proved identification
of its original event give conditional chance, state-law mixture and the
fixed-entering-state reduction. The following two native theorems discharge
both premises from the constructed continuation. -/
private theorem read_chance {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (S : Set ((P H).State × (J ⊕ W.world.Private → C(ℝ≥0, ℝ))))
    (hS : MeasurableSet S) (B : Set Ω)
    (hB : ∀ᵐ ω ∂G.μ, ω ∈ B ↔ (X τ ω, fresh τ ω) ∈ S) :
    let ρ := fun s : (P H).State ↦ (E).freshLaw.real {w | (s,w) ∈ S}
    (G.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] =ᵐ[G.μ]
      fun ω ↦ ρ (X τ ω)) ∧
    G.μ.real B = ∫ s, ρ s ∂G.μ.map (X τ) ∧
    ∀ y, (∀ᵐ ω ∂G.μ, X τ ω = y) → G.μ.real B = ρ y := by
  have := G.probability
  have : IsProbabilityMeasure (E).freshLaw := AdmittedGroup.freshLaw_probability E
  let ρ := fun s : (P H).State ↦ (E).freshLaw.real {w | (s,w) ∈ S}
  let g := S.indicator (fun _ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hS
  have hX := W.currentState_measurable admission constant complete start hτ
  have hXa := hX.mono hτ.measurableSpace_le le_rfl
  have hw := W.world.sourceLaw.continuousFuture_measurable complete hτ
  have hi : Integrable (fun ω ↦ g (X τ ω, fresh τ ω)) G.μ := by
    apply Integrable.of_bound (hg.comp (hXa.prodMk hw)).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases h : (X τ ω, fresh τ ω) ∈ S <;> simp [g,Set.indicator,h]
  have he : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[G.μ]
      fun ω ↦ g (X τ ω, fresh τ ω) := by
    filter_upwards [hB] with ω hω
    by_cases h : ω ∈ B
    · simp [g,Set.indicator,h,hω.mp h]
    · simp [g,Set.indicator,h,mt hω.mpr h]
  have hr (s : (P H).State) : ∫ w, g (s,w) ∂(E).freshLaw = ρ s := by
    exact integral_indicator_one (hS.preimage measurable_prodMk_left)
  have hρ : Measurable ρ := (measurable_measure_prodMk_left hS).ennreal_toReal
  have hc : G.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] =ᵐ[G.μ]
      fun ω ↦ ρ (X τ ω) := by
    exact (condExp_congr_ae he).trans
      ((W.world.sourceLaw.condExp_continuousFuture complete hτ hX hg hi).trans
        (Filter.Eventually.of_forall fun ω ↦ hr (X τ ω)))
  have hp : G.μ.real B = ∫ ω, ρ (X τ ω) ∂G.μ := by
    calc
      G.μ.real B = G.μ.real {ω | (X τ ω, fresh τ ω) ∈ S} :=
        measureReal_congr (hB.mono fun _ h ↦ propext h)
      _ = ∫ ω, g (X τ ω, fresh τ ω) ∂G.μ :=
        (integral_indicator_one (hS.preimage (hXa.prodMk hw))).symm
      _ = ∫ ω, (G.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace]) ω ∂G.μ := by
        rw [integral_condExp hτ.measurableSpace_le]
        exact integral_congr_ae he.symm
      _ = ∫ ω, ρ (X τ ω) ∂G.μ := integral_congr_ae hc
  refine ⟨hc,hp.trans (integral_map_of_stronglyMeasurable hXa hρ.stronglyMeasurable).symm,?_⟩
  intro y hy
  rw [hp]
  calc
    ∫ ω, ρ (X τ ω) ∂G.μ = ∫ _ : Ω, ρ y ∂G.μ :=
      integral_congr_ae (hy.mono fun _ h ↦ congrArg ρ h)
    _ = ρ y := by simp

/-- RD6.2 on every homogeneous constant-loading world at the ordinary
floor. For a finite stopping onset (hence every bounded one), the conditional
answer chance is the fresh-source response from the actual current state;
the state-law mixture and fixed-state reduction follow. The onset mark is
included via its state-known release/priority indicator, not a new mark.
No Markov, restart, sufficiency, or event-measurability premise is supplied. -/
theorem answer_continuation_own_floor (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    let B := W.answeredAfter admission constant complete start a Q bar clearance τ H
    let ρ := fun s : (P H).State ↦ (E).freshLaw.real {w |
      Readiness.answerRead ((P H).readActivity a (s,w)) ((P H).readRecord a (s,w))
        Q bar clearance 0 H}
    (G.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] =ᵐ[G.μ]
      fun ω ↦ ρ (X τ ω)) ∧
    G.μ.real B = ∫ s, ρ s ∂G.μ.map (X τ) ∧
    ∀ y, (∀ᵐ ω ∂G.μ, X τ ω = y) → G.μ.real B = ρ y :=
  W.read_chance admission constant complete start hτ H _
    ((P H).inclusive_answerRead_measurable a Q bar clearance) _
    (W.answeredAfter_actual admission constant complete start a Q bar clearance τ H)

/-- RD6.2 on the same class, applied independently to the control arm:
false-understanding conditional chance, current-state mixture and fixed-state
reduction use the one concurrent carrier test. All finite stopping onsets
and horizons are covered, including the requested positive horizons. -/
theorem false_continuation_own_floor (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    let B := W.understoodAfter admission constant complete start a Q bar clearance τ H
    let ρ := fun s : (P H).State ↦ (E).freshLaw.real {w |
      Readiness.understandingRead ((P H).readActivity a (s,w)) Q bar clearance 0 H}
    (G.μ[B.indicator (fun _ ↦ (1 : ℝ)) | hτ.measurableSpace] =ᵐ[G.μ]
      fun ω ↦ ρ (X τ ω)) ∧
    G.μ.real B = ∫ s, ρ s ∂G.μ.map (X τ) ∧
    ∀ y, (∀ᵐ ω ∂G.μ, X τ ω = y) → G.μ.real B = ρ y :=
  W.read_chance admission constant complete start hτ H _
    ((P H).understandingRead_measurable a Q bar clearance) _
    (W.understoodAfter_actual admission constant complete start a Q bar clearance τ H)

end HomogeneousGroupWorld
end
end MindFormal
