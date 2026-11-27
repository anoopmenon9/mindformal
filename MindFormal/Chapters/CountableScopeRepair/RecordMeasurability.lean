import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.CountableScopeRepair.NativeReport
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory Judgment
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- Selecting the first answer or deferred slot is a measurable operation on
the existing native records, for measurable question labels and releases. -/
theorem first_answer_index_measurable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (hf : Measurable fav) (hr : Measurable riv) (hrel : Measurable r) :
    Measurable (fun ω ↦ firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) := by
  classical
  unfold firstNumberIndex
  apply measurable_find
  intro k
  have hid : {ω | numberOrDeferred ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω) k}=
      {ω | (E.supportRecord H false k ω).2=Sum.inr ()} ∪
      ({ω | r ω ≤ (E.supportRecord H false k ω).1} ∩
        ({ω | (E.supportRecord H false k ω).2=Sum.inl (fav ω)} ∪
         {ω | (E.supportRecord H false k ω).2=Sum.inl (riv ω)})) := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq]
    simp only [E.support_record_eq]
    cases he : (((E.supportHistory ω).native H false).search k).event with
    | none => simp [numberOrDeferred,he,emptyActionSlot]
    | some p => simp [numberOrDeferred,he]
  rw [hid]
  have hm := E.support_record_measurable H false k
  exact (measurableSet_eq_fun hm.snd measurable_const).union
    ((measurableSet_le hrel hm.fst).inter
      ((measurableSet_eq_fun hm.snd (measurable_inl.comp hf)).union (measurableSet_eq_fun hm.snd (measurable_inl.comp hr))))

theorem selected_record_measurable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (slot : Ω → ℕ) (hs : Measurable slot) :
    Measurable (fun ω ↦ E.supportRecord H false (slot ω) ω) := by
  intro S hS
  have he : (fun ω ↦ E.supportRecord H false (slot ω) ω) ⁻¹' S=
      ⋃ k : ℕ, {ω | slot ω=k} ∩ (E.supportRecord H false k) ⁻¹' S := by
    ext ω
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun hh ↦ ⟨slot ω,rfl,hh⟩,fun ⟨k,hk,hh⟩ ↦ hk ▸ hh⟩
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ (measurableSet_eq_fun hs measurable_const).inter
    ((E.support_record_measurable H false k) hS)

theorem answer_record_measurable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (hf : Measurable fav) (hr : Measurable riv) (hrel : Measurable r) :
    Measurable (feeAnswerRecord E H fav riv r) :=
  selected_record_measurable E H _ (first_answer_index_measurable E H fav riv r hf hr hrel)

theorem rating_measurable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (slot : Ω → ℕ) (hs : Measurable slot) (ell : Fin N → ℝ) :
    Measurable (feeRating E H slot ell) := by
  exact (measurable_of_countable (fun s : Fin N ⊕ Unit ↦ s.elim ell (fun _ ↦ (1/2:ℝ)))).comp
    (selected_record_measurable E H slot hs).snd

/-- Completion includes both actual marks, the allowed delay and the report
deadline. Its measurability is derived from the original record. -/
theorem completed_measurable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (hf : Measurable fav) (hr : Measurable riv) (hrel : Measurable r)
    (slot : Ω → ℕ) (hs : Measurable slot) (band : Set (Fin N)) (delay : ℝ) :
    MeasurableSet (feeCompleted E H fav riv r slot band delay) := by
  let A := feeAnswerRecord E H fav riv r
  let Q := fun ω ↦ E.supportRecord H false (slot ω) ω
  have ha : Measurable A := answer_record_measurable E H fav riv r hf hr hrel
  have hq : Measurable Q := selected_record_measurable E H slot hs
  have he : feeCompleted E H fav riv r slot band delay=
      {ω | ((A ω).2=Sum.inl (fav ω) ∨ (A ω).2=Sum.inl (riv ω)) ∧
        (∃ j ∈ band, (Q ω).2=Sum.inl j) ∧
        0 ≤ (A ω).1 ∧ (A ω).1 ≤ (Q ω).1 ∧ (Q ω).1 ≤ H ∧ (Q ω).1 ≤ (A ω).1+delay} := by
    ext ω
    constructor
    · rintro ⟨ta,tr,i,j,hai,hij,hqj,hjb,ht0,ht,htH,hd⟩
      have hA : A ω=(ta,Sum.inl i) := hai
      have hQ : Q ω=(tr,Sum.inl j) := hqj
      simp only [mem_ofPred_eq,hA,hQ]
      refine ⟨?_,⟨j,hjb,rfl⟩,ht0,ht,htH,hd⟩
      rcases (show i=fav ω ∨ i=riv ω by simpa using hij) with h | h
      · exact Or.inl (congrArg Sum.inl h)
      · exact Or.inr (congrArg Sum.inl h)
    · rintro ⟨hw,⟨j,hjb,hj⟩,h0,ht,htH,hd⟩
      have hQ : Q ω=((Q ω).1,Sum.inl j) := Prod.ext rfl hj
      rcases hw with hw | hw
      · exact ⟨(A ω).1,(Q ω).1,fav ω,j,Prod.ext rfl hw,by simp,hQ,hjb,h0,ht,htH,hd⟩
      · exact ⟨(A ω).1,(Q ω).1,riv ω,j,Prod.ext rfl hw,by simp,hQ,hjb,h0,ht,htH,hd⟩
  have hb : MeasurableSet {ω : Ω | ∃ j ∈ band, (Q ω).2=Sum.inl j} := by
    have he' : {ω : Ω | ∃ j ∈ band, (Q ω).2=Sum.inl j}=
        ⋃ j : Fin N, ⋃ _ : j ∈ band, {ω | (Q ω).2=Sum.inl j} := by
      ext ω
      simp
    rw [he']
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_eq_fun hq.snd measurable_const
  rw [he]
  exact ((measurableSet_eq_fun ha.snd (measurable_inl.comp hf)).union
    (measurableSet_eq_fun ha.snd (measurable_inl.comp hr))).inter
    (hb.inter ((measurableSet_le measurable_const ha.fst).inter
      ((measurableSet_le ha.fst hq.fst).inter
        ((measurableSet_le hq.fst measurable_const).inter (measurableSet_le hq.fst (ha.fst.add_const delay))))))

/-- A finite registered numerical vocabulary gives integrability on every
completion bin; no moment assumption on the learned state is needed. -/
theorem rating_integrable (E : NativeHistory Ω N n T Λ J) (H : ℝ≥0)
    (slot : Ω → ℕ) (hs : Measurable slot) (ell : Fin N → ℝ) :
    Integrable (feeRating E H slot ell) E.ground.μ := by
  have := E.ground.probability
  let C := 1+∑ i : Fin N, |ell i|
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ abs_nonneg (ell i))]
  apply Integrable.of_mem_Icc (-C) C (rating_measurable E H slot hs ell).aemeasurable
  apply Filter.Eventually.of_forall
  intro ω
  unfold feeRating
  cases he : (E.supportRecord H false (slot ω) ω).2 with
  | inl i =>
    have hi : |ell i| ≤ C := by
      have hh := Finset.single_le_sum (f := fun i : Fin N ↦ |ell i|)
        (fun i _ ↦ abs_nonneg (ell i)) (Finset.mem_univ i)
      dsimp [C]
      linarith
    exact abs_le.mp hi
  | inr u => constructor <;> simp only [Sum.elim_inr] <;> linarith

end
end MindFormal.CountableScopeRepair
