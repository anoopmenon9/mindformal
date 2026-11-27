import MindFormal.Run.ConstantAdapter
import MindFormal.Equations.NativeCore
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- 02.12: the usual discrete sigma algebra on the finite optional contents. -/
instance nativeOptionMeasurableSpace (N : ℕ) : MeasurableSpace (Option (Fin N)) := ⊤

/-- 02.12, D8/D9: extract the optional content at the exact time t from
a chronological finite record. There is no content between record times. -/
def recordContent {N : ℕ} (h : {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})
    (t : ℝ) : Option (Fin N) :=
  if he : ∃ i k, h.val.val k = (t,Sum.inl i) then some he.choose else none

/-- 02.12, IV/V: chronological records cannot contain different labels
at the same time. Finite support alone would not imply this; strict ordering
of occupied record slots supplies the necessary uniqueness. -/
theorem chronological_label_unique {N : ℕ} (h : FiniteActionHistory (Fin N))
    (hh : ChronologicalHistory h) {t : ℝ} {i j : Fin N} {k l : ℕ}
    (hk : h.val k = (t,Sum.inl i)) (hl : h.val l = (t,Sum.inl j)) : i = j := by
  rcases lt_trichotomy k l with hkl | hkl | hlk
  · have ht := hh.2.1 k l i j hkl (congrArg Prod.snd hk) (congrArg Prod.snd hl)
    simp only [hk,hl,lt_self_iff_false] at ht
  · subst l
    exact Sum.inl.inj (congrArg Prod.snd (hk.symm.trans hl))
  · have ht := hh.2.1 l k j i hlk (congrArg Prod.snd hl) (congrArg Prod.snd hk)
    simp only [hk,hl,lt_self_iff_false] at ht

/-- 02.12, IV/V pointwise identity: for any chronological finite record,
the optional content equals i exactly when that record contains (t,i).
The choice operation introduces no new event or label assumption. -/
theorem recordContent_some {N : ℕ}
    (h : {h : FiniteActionHistory (Fin N) // ChronologicalHistory h})
    (t : ℝ) (i : Fin N) : recordContent h t = some i ↔ ∃ k, h.val.val k = (t,Sum.inl i) := by
  unfold recordContent
  split_ifs with he
  · obtain ⟨k,hk⟩ := he.choose_spec
    constructor
    · intro hi
      cases Option.some.inj hi
      exact ⟨k,hk⟩
    · rintro ⟨l,hl⟩
      exact congrArg some (chronological_label_unique h.val h.property hk hl)
  · constructor
    · intro h; cases h
    · intro hi; exact False.elim (he ⟨i,hi⟩)

/-- 02.12, IV/V off-event identity: at every real time with no record
entry the content process is none, and conversely. This is pointwise, including
zero and endpoints, for any chronological finite record. -/
theorem recordContent_none {N : ℕ}
    (h : {h : FiniteActionHistory (Fin N) // ChronologicalHistory h}) (t : ℝ) :
    recordContent h t = none ↔ ¬ ∃ i k, h.val.val k = (t,Sum.inl i) := by
  simp only [recordContent]
  split_ifs <;> simp_all

/-- 02.12, adaptation building block: reading an optional content at a
fixed real time is measurable on the space of chronological finite histories.
Its fibers are countable unions of measurable occupied-slot equalities. -/
theorem recordContent_measurable {N : ℕ} (t : ℝ) :
    Measurable (fun h : {h : FiniteActionHistory (Fin N) // ChronologicalHistory h} ↦
      recordContent h t) := by
  have he (i : Fin N) : MeasurableSet {h : {h : FiniteActionHistory (Fin N) //
      ChronologicalHistory h} | ∃ k, h.val.val k = (t,Sum.inl i)} := by
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    have hi : MeasurableSet ({Sum.inl i} : Set (Fin N ⊕ Unit)) := by
      simpa only [image_singleton] using (measurableSet_singleton i).inl_image (β := Unit)
    have hm : Measurable (fun h : {h : FiniteActionHistory (Fin N) //
        ChronologicalHistory h} ↦ h.val.val k) := (measurable_pi_apply k).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
    have hp : MeasurableSet ({(t,Sum.inl i)} : Set (ActionSlot (Fin N))) := by
      simpa only [singleton_prod_singleton] using (measurableSet_singleton t).prod hi
    exact hm hp
  apply measurable_to_countable'
  intro v
  cases v with
  | none =>
    have hall : MeasurableSet {h : {h : FiniteActionHistory (Fin N) //
        ChronologicalHistory h} | ∃ i k, h.val.val k = (t,Sum.inl i)} := by
      simpa only [ofPred_exists] using MeasurableSet.iUnion he
    have heq : {h : {h : FiniteActionHistory (Fin N) // ChronologicalHistory h} |
        recordContent h t = none} = {h | ∃ i k, h.val.val k = (t,Sum.inl i)}ᶜ := by
      ext h
      simp [recordContent_none]
    change MeasurableSet {h | recordContent h t = none}
    rw [heq]
    exact hall.compl
  | some i =>
    simpa only [preimage,mem_singleton_iff,recordContent_some] using he i

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
  {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.12, D8/D9: content-valued optional native process on the actual
constructed run. True is focus, false action. The record horizon is the
evaluation time itself, so the definition uses only available history. -/
def nativeContentProcess (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (c : Bool)
    (t : ℝ≥0) (z : Ω) : Option (Fin N) :=
  recordContent (((S.globalData z).toFinite t).coupledHistory c) t

/-- 02.12, ground/D8/D9: both content-valued native processes are adapted
to the original completed filtration of the constructed run.
Only PhysicalNoiseData's primitive hypotheses are used; record adaptation
is proved by the existing construction and the extraction is measurable. -/
theorem nativeContentProcess_adapted (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (c : Bool) :
    Adapted S.filtration (nativeContentProcess S c) := by
  intro t
  exact (recordContent_measurable t).comp ((measurable_pi_apply c).comp
    ((physicalBrownian_adapted_stopping S).2.1 t))

/-- 02.12, IV/V: on the constructed run, the optional process is i at t
exactly at a native record (t,i). Both clocks, all primitive
data, arbitrary content sets and nonnegative t are covered, with no event premise. -/
theorem nativeContentProcess_records (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (c : Bool) (t : ℝ≥0) (z : Ω) (i : Fin N) :
    nativeContentProcess S c t z = some i ↔
      ∃ k, (((S.globalData z).native t c).search k).event = some ((t : ℝ),i) := by
  rw [nativeContentProcess,recordContent_some]
  apply exists_congr
  intro k
  rw [(physical_coupled_solution ((S.globalData z).toFinite t)).2 c]
  rw [physicalGlobal_native_event]
  unfold nativeActionHistory PhysicalGlobalData.finiteEvent
  cases he : ((((S.globalData z).toFinite t).observe
    ((S.globalData z).toFinite t).coupledPath c).search k).event with
  | none => simp [he,emptyActionSlot]
  | some p => simp [he,Prod.ext_iff]

/-- 02.12, IV/V: the content-valued process is absent at exactly the
times with no native record. This transfers the pointwise off-event clause to
the actual global run, rather than only to its auxiliary timed slot arrays. -/
theorem nativeContentProcess_off_event (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (c : Bool) (t : ℝ≥0) (z : Ω) :
    nativeContentProcess S c t z = none ↔
      ¬ ∃ i k, (((S.globalData z).native t c).search k).event = some ((t : ℝ),i) := by
  constructor
  · intro hn he
    obtain ⟨i,k,hk⟩ := he
    have hi := (nativeContentProcess_records S c t z i).mpr ⟨k,hk⟩
    rw [hn] at hi
    cases hi
  · intro hn
    cases he : nativeContentProcess S c t z with
    | none => rfl
    | some i => exact False.elim (hn ⟨i,(nativeContentProcess_records S c t z i).mp he⟩)

/-- 02.12, D8/IV: the actual optional focus at a nonnegative time. -/
def constructedFocus (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    ℝ≥0 → Ω → Option (Fin N) := nativeContentProcess S true

/-- 02.12, D9/V: the actual optional action at a nonnegative time. -/
def constructedAction (S : PhysicalNoiseData Ω N n T Λ J 𝒩) :
    ℝ≥0 → Ω → Option (Fin N) := nativeContentProcess S false

/-- 02.12, IV/V selection and clocks: whenever the constructed optional
process takes content i at t, its actual native slot qualifies, has the first
hit after its release, maximizes eligible scores with the declared Fin priority,
and opens the next search after exactly its refractory pause. The hypotheses
are only the primitive solver datum, clock, realization,
nonnegative time and observed optional content; no native specification is assumed. -/
theorem nativeContentProcess_selection (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (c : Bool) (t : ℝ≥0) (z : Ω) (i : Fin N)
    (hi : nativeContentProcess S c t z = some i) :
    let G := S.globalData z
    let R := G.native t c
    ∃ k, (R.search k).event = some ((t : ℝ),i) ∧ R.release k ≤ t ∧
      0 ≤ G.reads.guards c (G.realPath t) i ∧
      (∀ s, R.release k ≤ s → s < t → ∀ j, G.reads.guards c (G.realPath s) j < 0) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j ≤ G.reads.scores c (G.realPath t) i) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j = G.reads.scores c (G.realPath t) i → i ≤ j) ∧
      R.release (k+1) = t+S.pause c := by
  obtain ⟨k,hk⟩ := (nativeContentProcess_records S c t z i).mp hi
  let R := (S.globalData z).native t c
  have ha := (R.search k).attained t i hk
  exact ⟨k,hk,ha.1,ha.2.2,(R.search k).earliest t i hk,
    (R.search k).maximal t i hk,(R.search k).priority t i hk,R.next_release k t i hk⟩

/-- 02.12, IV in the book's full aware-set grain: an observed optional
focus i is aware, reaches the attention threshold, maximizes Y over EVERY aware
content (including those below the attention threshold), and wins equal-score
ties by the declared order. Only primitive solver data, a
realization, nonnegative time and the observed content are hypotheses. -/
theorem constructed_focus_IV (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) (i : Fin N) (hi : constructedFocus S t z = some i) :
    let P := (S.globalData z).realPath t
    let Y := fun j ↦ S.reads.attention (physicalReadState j P)
    S.reads.awarenessBar ≤ mindActivity P.val i ∧ S.reads.attentionBar ≤ Y i ∧
    (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j ≤ Y i) ∧
    (∀ j, S.reads.awarenessBar ≤ mindActivity P.val j → Y j = Y i → i ≤ j) := by
  let G := S.globalData z
  let Y := fun j ↦ S.reads.attention (physicalReadState j (G.realPath t))
  obtain ⟨k,hk⟩ := (nativeContentProcess_records S true t z i).mp hi
  have ha := ((G.native t true).search k).attained t i hk |>.2.2
  change 0 ≤ min (mindActivity (G.realPath t).val i-S.reads.awarenessBar)
    (Y i-S.reads.attentionBar) at ha
  have hx := sub_nonneg.mp (le_min_iff.mp ha).1
  have hy := sub_nonneg.mp (le_min_iff.mp ha).2
  have qualifies (j : Fin N) (hj : S.reads.awarenessBar ≤ mindActivity (G.realPath t).val j)
      (hY : S.reads.attentionBar ≤ Y j) : 0 ≤ G.reads.guards true (G.realPath t) j :=
    le_min (sub_nonneg.mpr hj) (sub_nonneg.mpr hY)
  refine ⟨hx,hy,?_,?_⟩
  · intro j hj
    by_cases hY : S.reads.attentionBar ≤ Y j
    · exact ((G.native t true).search k).maximal t i hk j (qualifies j hj hY)
    · exact (le_of_lt (lt_of_not_ge hY)).trans hy
  · intro j hj he
    change Y j = Y i at he
    have hY : S.reads.attentionBar ≤ Y j := by rw [he]; exact hy
    exact ((G.native t true).search k).priority t i hk j (qualifies j hj hY) he

/-- 02.12, V in the book's full output-set grain: an observed optional
action i belongs to the output set, reaches the action threshold, maximizes O
over EVERY output content (including those below threshold), and wins equal
scores by the declared order. The only hypotheses are primitive solver data,
a realization, nonnegative time and the observed optional action. -/
theorem constructed_action_V (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    (t : ℝ≥0) (z : Ω) (i : Fin N) (hi : constructedAction S t z = some i) :
    let P := (S.globalData z).realPath t
    let O := fun j ↦ S.reads.output (physicalReadState j P)
    S.reads.outputs i = true ∧ S.reads.actionBar ≤ O i ∧
    (∀ j, S.reads.outputs j = true → O j ≤ O i) ∧
    (∀ j, S.reads.outputs j = true → O j = O i → i ≤ j) := by
  let G := S.globalData z
  let O := fun j ↦ S.reads.output (physicalReadState j (G.realPath t))
  obtain ⟨k,hk⟩ := (nativeContentProcess_records S false t z i).mp hi
  have ha := ((G.native t false).search k).attained t i hk |>.2.2
  change 0 ≤ (if S.reads.outputs i then O i-S.reads.actionBar else -1) at ha
  have ho : S.reads.outputs i = true := by
    by_contra hn
    simp only [hn,ite_false] at ha
    norm_num at ha
  have hy : S.reads.actionBar ≤ O i := by
    simpa only [ho,ite_true,sub_nonneg] using ha
  have qualifies (j : Fin N) (hj : S.reads.outputs j = true)
      (hO : S.reads.actionBar ≤ O j) : 0 ≤ G.reads.guards false (G.realPath t) j := by
    change 0 ≤ (if S.reads.outputs j then O j-S.reads.actionBar else -1)
    simpa only [hj,ite_true] using sub_nonneg.mpr hO
  refine ⟨ho,hy,?_,?_⟩
  · intro j hj
    by_cases hO : S.reads.actionBar ≤ O j
    · exact ((G.native t false).search k).maximal t i hk j (qualifies j hj hO)
    · exact (le_of_lt (lt_of_not_ge hO)).trans hy
  · intro j hj he
    change O j = O i at he
    have hO : S.reads.actionBar ≤ O j := by rw [he]; exact hy
    exact ((G.native t false).search k).priority t i hk j (qualifies j hj hO) he

end
end MindFormal
