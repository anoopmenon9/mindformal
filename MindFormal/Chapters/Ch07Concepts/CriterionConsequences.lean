import MindFormal.Chapters.Ch07Concepts.ReconstructionConsequences
import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite criterion scoring retains the prefix. A streak s needs 32-s
new correct responses. Nothing here asserts an uncensored error mean. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- The lab's consecutive-correct criterion, as a predicate on correctness. -/
def criterion32 (correct : ℕ → Prop) (k : ℕ) : Prop :=
  32≤k ∧ ∀ j : Fin 32,correct (k-32+j.val)

/-- Ordinary charged error count, without discarding the acquisition prefix. -/
def errorsUntil (correct : ℕ → Prop) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ ¬correct j).card

/-- Regardless of the continuation, a current streak s cannot complete
the criterion in fewer than 32-s more trials. The actual earlier prefix
must itself be unfinished. -/
theorem criterion_not_before_needed {r s : ℕ} (hs : s<32) (hsr : s≤r)
    (correct : ℕ → Prop)
    (unfinished : ∀ k≤r,¬criterion32 correct k)
    (previous : s<r → ¬correct (r-s-1)) :
    ∀ k<r+(32-s),¬criterion32 correct k := by
  intro k hk hfinish
  by_cases hkr : k≤r
  · exact unfinished k hkr hfinish
  · have h32 := hfinish.1
    have hsr' : s<r := by omega
    let j : Fin 32 := ⟨r-s-1-(k-32),by omega⟩
    have hj : k-32+j.val=r-s-1 := by dsimp [j]; omega
    exact previous hsr' (hj ▸ hfinish.2 j)

/-- The last s correct prefix responses followed by precisely 32-s
correct responses complete the criterion at the advertised total count. -/
theorem criterion_at_needed {r s : ℕ} (hs : s<32) (hsr : s≤r)
    (correct : ℕ → Prop)
    (streak : ∀ k,r-s≤k → k<r → correct k)
    (continuation : ∀ k,r≤k → k<r+(32-s) → correct k) :
    criterion32 correct (r+(32-s)) := by
  refine ⟨by omega,?_⟩
  intro j
  by_cases hp : r+(32-s)-32+j.val<r
  · exact streak _ (by omega) hp
  · exact continuation _ (by omega) (by omega)

theorem errorsUntil_preserve_prefix {r K : ℕ} (hrK : r≤K)
    (correct : ℕ → Prop) (continuation : ∀ k,r≤k → k<K → correct k) :
    errorsUntil correct K=errorsUntil correct r := by
  unfold errorsUntil
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hk,he⟩
    exact ⟨by by_contra hn; exact he (continuation k (by omega) hk),he⟩
  · rintro ⟨hk,he⟩
    exact ⟨hk.trans_le hrK,he⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The uncensored original history has the same finite event transfer
as the learning record. Agreement is derived almost surely from own-noise
identification and every propagated native release. -/
theorem global_prefix_probability (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0) {K : ℕ}
    (label : Ω → Fin K → Fin N) (lo hi : Ω → Fin K → ℝ)
    (w : ∀ z∈C.run.good,∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z∈C.run.good) (h : 0<K),(w z hz ⟨0,h⟩).phase≤0)
    (next : ∀ z (hz : z∈C.run.good) (q : Fin K) (h : q.val+1<K),
      (w z hz ⟨q.val+1,h⟩).phase≤lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false≤hi z ⟨q.val+1,h⟩)
    (event : Ω → (Fin K → Fin N ⊕ Unit) → Prop) :
    |C.run.data.μ.real {z | event z (fun q ↦
      ((C.experiment.supportHistory z).event false q.val).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))}-
      C.run.data.μ.real {z | event z (fun q ↦ Sum.inl (label z q))}|≤
        C.control.failure := by
  let actual := fun z (q : Fin K) ↦
    ((C.experiment.supportHistory z).event false q.val).elim
      (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)
  let good : Set Ω := C.run.good∩{z | ∀ q,actual z q=Sum.inl (label z q)}
  have he : good=ᵐ[C.run.data.μ] C.run.good := by
    filter_upwards [global_prefix_agreement C contained input label lo hi w initial next]
      with z hz
    apply propext
    change (z∈C.run.good ∧ ∀ q,actual z q=Sum.inl (label z q))↔z∈C.run.good
    exact ⟨And.left,fun h ↦ ⟨h,hz h⟩⟩
  have hb : C.run.data.μ.real goodᶜ≤C.control.failure := by
    have hμ : C.run.data.μ goodᶜ=C.run.data.μ C.run.goodᶜ :=
      measure_congr (he.mono fun _ h ↦ congrArg Not h)
    change (C.run.data.μ goodᶜ).toReal≤_
    rw [hμ]
    exact (learningRun_good_spec C.run).2.2
  have h := criterion_probability_sandwich C.run.data.μ good
    {z | event z (fun q ↦ Sum.inl (label z q))}
    {z | event z (fun q ↦ Sum.inl (label z q))}
    {z | event z (actual z)} hb
    (by
      intro z hz
      change event z (actual z)
      rw [funext hz.1.2]
      exact hz.2)
    (by
      intro z hz
      change event z (fun q ↦ Sum.inl (label z q))
      rw [←funext hz.1.2]
      exact hz.2)
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

section Native
variable (C : StateLearning Ω N n T Λ J)
    (contained : C.Contained) (input : C.control.εu=0)
    {r s : ℕ} (hs : s<32) (hsr : s≤r)
    (answer : Ω → ℕ → Fin N)
    (label : Ω → Fin (r+(32-s)) → Fin N)
    (lo hi : Ω → Fin (r+(32-s)) → ℝ)
    (w : ∀ z∈C.run.good,∀ q,
      LearningWindowMargins C.run z (label z q) (lo z q) (hi z q))
    (initial : ∀ z (hz : z∈C.run.good) (h : 0<r+(32-s)),(w z hz ⟨0,h⟩).phase≤0)
    (next : ∀ z (hz : z∈C.run.good) (q : Fin (r+(32-s)))
      (h : q.val+1<r+(32-s)),
      (w z hz ⟨q.val+1,h⟩).phase≤lo z q+C.run.data.pause false ∧
      hi z q+C.run.data.pause false≤hi z ⟨q.val+1,h⟩)
    (unfinished : ∀ z k,k≤r → ¬criterion32
      (fun j ↦ ∃ hj:j<r+(32-s),label z ⟨j,hj⟩=answer z j) k)
    (previous : ∀ z,s<r → label z ⟨r-s-1,by omega⟩≠answer z (r-s-1))

include contained input hs hsr w initial next unfinished previous

/-- A full carried certificate proves completion after 32-s additional
responses, zero added errors and exact retention of the prefix score.
The event reads the original global history, including prefix slots. -/
theorem native_criterion_completion
    (streak : ∀ z k,(_hl : r-s≤k) → (hk : k<r) →
      label z ⟨k,by omega⟩=answer z k)
    (continuation : ∀ z (q : Fin (r+(32-s))),r≤q.val → label z q=answer z q.val) :
    let correct := fun z k ↦ ∃ _hk:k<r+(32-s),
      ((C.experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer z k)
    1-C.control.failure≤C.run.data.μ.real {z |
      (∀ q : Fin (r+(32-s)),q.val<r →
        ((C.experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label z q)) ∧
      criterion32 (correct z) (r+(32-s)) ∧
      (∀ k<r+(32-s),¬criterion32 (correct z) k) ∧
      errorsUntil (correct z) (r+(32-s))=errorsUntil (correct z) r} := by
  intro correct
  let predicate := fun z (v : Fin (r+(32-s)) → Fin N ⊕ Unit) ↦
    let ok := fun k ↦ ∃ hk:k<r+(32-s),v ⟨k,hk⟩=Sum.inl (answer z k)
    (∀ q,q.val<r → v q=Sum.inl (label z q)) ∧
      criterion32 ok (r+(32-s)) ∧ (∀ k<r+(32-s),¬criterion32 ok k) ∧
      errorsUntil ok (r+(32-s))=errorsUntil ok r
  have h := global_prefix_probability C contained input label lo hi w initial next predicate
  have ref z : predicate z (fun q ↦ Sum.inl (label z q)) := by
    let ok := fun k ↦ ∃ hk:k<r+(32-s),label z ⟨k,hk⟩=answer z k
    have he k : (∃ hk:k<r+(32-s),
        (Sum.inl (label z ⟨k,hk⟩):Fin N ⊕ Unit)=Sum.inl (answer z k))↔ok k := by
      simp only [Sum.inl.injEq,ok]
    have hc k (hr : r≤k) (hk : k<r+(32-s)) : ok k := ⟨hk,continuation z ⟨k,hk⟩ hr⟩
    change (∀ q : Fin (r+(32-s)),q.val<r → _=_) ∧ _
    simp_rw [he]
    exact ⟨fun _ _ ↦ trivial,
      criterion_at_needed hs hsr ok (fun k h1 h2 ↦ ⟨by omega,streak z k h1 h2⟩) hc,
      criterion_not_before_needed hs hsr ok (unfinished z)
        (fun h hr ↦ previous z h hr.choose_spec),
      errorsUntil_preserve_prefix (by omega) ok hc⟩
  have href : {z | predicate z (fun q ↦ Sum.inl (label z q))}=Set.univ := by
    ext z; exact iff_true_intro (ref z)
  rw [href,probReal_univ] at h
  exact (show 1-C.control.failure≤C.run.data.μ.real {z | predicate z (fun q ↦
    ((C.experiment.supportHistory z).event false q.val).elim
      (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))} by
        linarith [(abs_le.mp h).1])

/-- An unloaded VI error occurs before criterion with the charged streak
s. Only the received displays are independent; the native responses are
obtained from the same carried full-state windows. -/
theorem native_criterion_error (display : Fin (32-s) → Ω → Bool)
    (meas : ∀ j,Measurable (display j))
    (independent : iIndepFun display C.run.data.μ)
    (balanced : ∀ j,C.run.data.μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r+(32-s))),r≤q.val →
      (label z q=answer z q.val ↔ display ⟨q.val-r,by omega⟩ z=true)) :
    let correct := fun z k ↦ ∃ _hk:k<r+(32-s),
      ((C.experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer z k)
    1-(1/2:ℝ)^(32-s)-C.control.failure≤C.run.data.μ.real {z |
      ∃ q : Fin (r+(32-s)),r≤q.val ∧
        (∃ t o,(C.experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer z q.val) ∧ ∀ k≤q.val,¬criterion32 (correct z) k} := by
  intro correct
  let predicate := fun z (v : Fin (r+(32-s)) → Fin N ⊕ Unit) ↦
    let ok := fun k ↦ ∃ hk:k<r+(32-s),v ⟨k,hk⟩=Sum.inl (answer z k)
    ∃ q : Fin (r+(32-s)),r≤q.val ∧
      (∃ o,v q=Sum.inl o ∧ o≠answer z q.val) ∧ ∀ k≤q.val,¬criterion32 ok k
  have h := global_prefix_probability C contained input label lo hi w initial next predicate
  have ref : {z | predicate z (fun q ↦ Sum.inl (label z q))}=
      {z | ∀ j,display j z=true}ᶜ := by
    ext z
    have early := criterion_not_before_needed hs hsr
      (fun k ↦ ∃ hk:k<r+(32-s),label z ⟨k,hk⟩=answer z k)
      (unfinished z) (fun hp hh ↦ previous z hp hh.choose_spec)
    constructor
    · rintro ⟨q,hqr,⟨o,ho,hne⟩,_⟩ hall
      have he : label z q=o := Sum.inl.inj ho
      exact hne (he ▸ (pattern z q hqr).mpr (hall _))
    · intro hnot
      obtain ⟨j,hj⟩ := not_forall.mp hnot
      let q : Fin (r+(32-s)) := ⟨r+j.val,by omega⟩
      have hqr : r≤q.val := by dsimp [q]; omega
      have hne : label z q≠answer z q.val := by
        intro hh
        have he := (pattern z q hqr).mp hh
        exact hj (by simpa [q] using he)
      refine ⟨q,hqr,⟨label z q,rfl,hne⟩,?_⟩
      intro k hk
      have hh := early k (hk.trans_lt q.isLt)
      simpa only [Sum.inl.injEq] using hh
  have hm : MeasurableSet {z | ∀ j,display j z=true} := by
    have he : {z | ∀ j,display j z=true}=⋂ j,display j ⁻¹' ({true}:Set Bool) := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iInter fun j ↦ (meas j) (measurableSet_singleton true)
  have mass := balanced_prefix_probability C.run.data.μ display independent balanced
  have hcompl := probReal_add_probReal_compl (μ:=C.run.data.μ) hm
  rw [ref] at h
  have lower : 1-(1/2:ℝ)^(32-s)-C.control.failure≤
      C.run.data.μ.real {z | predicate z (fun q ↦
        ((C.experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2))} := by
    linarith [(abs_le.mp h).1]
  apply lower.trans (measureReal_mono ?_)
  rintro z ⟨q,hqr,⟨o,ho,hne⟩,hearly⟩
  refine ⟨q,hqr,?_,hearly⟩
  cases he : (C.experiment.supportHistory z).event false q.val with
  | none => simp [he] at ho
  | some p =>
    have hp : p.2=o := by simpa [he] using ho
    exact ⟨p.1,p.2,rfl,by simpa [hp] using hne⟩
end Native

/-- The actual two-task criterion comparison. Both load arms carry their
entire original prefixes, with the same source prefix in each assignment.
The joint probability bills are the two relevant failures, not four.
The loaded total scores retain exactly their charged prefix difference. -/
theorem native_sorting_criterion
    (C : Bool → Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ d i,(C d i).Contained) (input : ∀ d i,(C d i).control.εu=0)
    (r s : Fin 2 → ℕ) (hs : ∀ i,s i<32) (hsr : ∀ i,s i≤r i)
    (answer : Fin 2 → Ω → ℕ → Fin N)
    (label : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → Fin N)
    (lo hi : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → ℝ)
    (w : ∀ d i,∀ z∈(C d i).run.good,∀ q,
      LearningWindowMargins (C d i).run z (label d i z q) (lo d i z q) (hi d i z q))
    (initial : ∀ d i z (hz : z∈(C d i).run.good) (h : 0<r i+(32-s i)),
      (w d i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ d i z (hz : z∈(C d i).run.good) (q : Fin (r i+(32-s i)))
      (h : q.val+1<r i+(32-s i)),
      (w d i z hz ⟨q.val+1,h⟩).phase≤lo d i z q+(C d i).run.data.pause false ∧
      hi d i z q+(C d i).run.data.pause false≤hi d i z ⟨q.val+1,h⟩)
    (unfinished : ∀ d i z k,k≤r i → ¬criterion32
      (fun j ↦ ∃ hj:j<r i+(32-s i),label d i z ⟨j,hj⟩=answer i z j) k)
    (previous : ∀ d i z,(h : s i<r i) →
      label d i z ⟨r i-s i-1,by have := hs i; omega⟩≠answer i z (r i-s i-1))
    (streak : ∀ d i z k,(_hl : r i-s i≤k) → (hk : k<r i) →
      label d i z ⟨k,by have := hs i; omega⟩=answer i z k)
    (samePrefix : ∀ i z (q : Fin (r i+(32-s i))),q.val<r i →
      label false i z q=label true i z q)
    (correct : ∀ d i,d=true ∨ i=0 → ∀ z (q : Fin (r i+(32-s i))),
      r i≤q.val → label d i z q=answer i z q.val)
    (display : Fin (32-s 1) → Ω → Bool) (meas : ∀ j,Measurable (display j))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ d i,(C d i).run.data.μ=μ)
    (independent : iIndepFun display μ)
    (balanced : ∀ j,μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r 1+(32-s 1))) (hqr : r 1≤q.val),
      (label false 1 z q=answer 1 z q.val ↔
        display ⟨q.val-r 1,by omega⟩ z=true)) :
    let ok := fun d i z k ↦ ∃ _hk:k<r i+(32-s i),
      (((C d i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer i z k)
    let complete := fun d i z ↦
      (∀ q : Fin (r i+(32-s i)),q.val<r i →
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) ∧
      criterion32 (ok d i z) (r i+(32-s i)) ∧
      (∀ k<r i+(32-s i),¬criterion32 (ok d i z) k) ∧
      errorsUntil (ok d i z) (r i+(32-s i))=errorsUntil (ok d i z) (r i)
    (∀ d i,d=true ∨ i=0 →
      1-(C d i).control.failure≤μ.real {z | complete d i z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 1).control.failure≤μ.real {z |
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (1-(C true 0).control.failure-(C true 1).control.failure≤
      μ.real {z | complete true 0 z ∧ complete true 1 z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 0).control.failure-(C false 1).control.failure≤
      μ.real {z | complete false 0 z ∧
        ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
          (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
            o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (∀ z,complete true 0 z → complete true 1 z →
      ((errorsUntil (ok true 1 z) (r 1+(32-s 1)):ℤ)-
        (errorsUntil (ok true 0 z) (r 0+(32-s 0)):ℤ)=
        (errorsUntil (ok true 1 z) (r 1):ℤ)-(errorsUntil (ok true 0 z) (r 0):ℤ)) ∧
      (errorsUntil (ok true 1 z) (r 1+(32-s 1))=
        errorsUntil (ok true 0 z) (r 0+(32-s 0)) ↔
        errorsUntil (ok true 1 z) (r 1)=errorsUntil (ok true 0 z) (r 0))) ∧
    (∀ᵐ z∂μ,(∀ d i,z∈(C d i).run.good) → ∀ i k,k<r i →
      (((C false i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=
      (((C true i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) := by
  intro ok complete
  have agreement : ∀ d i,∀ᵐ z∂μ,z∈(C d i).run.good → ∀ q : Fin (r i+(32-s i)),
      (((C d i).experiment.supportHistory z).event false q.val).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q) := by
    intro d i
    rw [←sameMeasure d i]
    exact global_prefix_agreement (C d i) (contained d i) (input d i)
      (label d i) (lo d i) (hi d i) (w d i) (initial d i) (next d i)
  have allAgree : ∀ᵐ z∂μ,∀ d i,z∈(C d i).run.good →
      ∀ q : Fin (r i+(32-s i)),
      (((C d i).experiment.supportHistory z).event false q.val).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q) :=
    ae_all_iff.mpr fun d ↦ ae_all_iff.mpr (agreement d)
  have identify d i z (_hz : z∈(C d i).run.good)
      (ha : ∀ q : Fin (r i+(32-s i)),
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) :
      ok d i z=(fun k ↦ ∃ hk:k<r i+(32-s i),label d i z ⟨k,hk⟩=answer i z k) := by
    funext k
    apply propext
    constructor
    · rintro ⟨hk,he⟩
      exact ⟨hk,Sum.inl.inj ((ha ⟨k,hk⟩).symm.trans he)⟩
    · rintro ⟨hk,he⟩
      exact ⟨hk,(ha ⟨k,hk⟩).trans (congrArg Sum.inl he)⟩
  have finish d i z (hz : z∈(C d i).run.good)
      (ha : ∀ q : Fin (r i+(32-s i)),
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q))
      (hc : d=true ∨ i=0) : complete d i z := by
    have he := identify d i z hz ha
    have cont k (hr : r i≤k) (hk : k<r i+(32-s i)) : ok d i z k := by
      rw [he]
      exact ⟨hk,correct d i hc z ⟨k,hk⟩ hr⟩
    refine ⟨fun q _ ↦ ha q,?_,?_,errorsUntil_preserve_prefix (by omega) _ cont⟩
    · apply criterion_at_needed (hs i) (hsr i) _ _ cont
      intro k h1 h2
      rw [he]
      exact ⟨by have := hs i; omega,streak d i z k h1 h2⟩
    · rw [he]
      exact criterion_not_before_needed (hs i) (hsr i) _ (unfinished d i z)
        (fun hp hh ↦ previous d i z hp hh.choose_spec)
  let good := fun d ↦ (C d 0).run.good∩(C d 1).run.good
  have bad d : μ.real (good d)ᶜ≤(C d 0).control.failure+(C d 1).control.failure := by
    dsimp [good]
    rw [Set.compl_inter]
    apply (measureReal_union_le _ _).trans
    apply add_le_add
    · rw [←sameMeasure d 0]; exact (learningRun_good_spec (C d 0).run).2.2
    · rw [←sameMeasure d 1]; exact (learningRun_good_spec (C d 1).run).2.2
  have lower (d) (A B : Set Ω) (incl : good d∩A≤ᵐ[μ]B) :
      μ.real A-(C d 0).control.failure-(C d 1).control.failure≤μ.real B := by
    have sub : A⊆(good d∩A)∪(good d)ᶜ := by
      intro z hz
      by_cases h : z∈good d
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr h
    have h := (measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)
    have hm := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae incl)
    change μ.real (good d∩A)≤μ.real B at hm
    linarith [bad d]
  have loaded : 1-(C true 0).control.failure-(C true 1).control.failure≤
      μ.real {z | complete true 0 z ∧ complete true 1 z} := by
    have h := lower true Set.univ {z | complete true 0 z ∧ complete true 1 z} (by
      filter_upwards [allAgree] with z ha hz
      exact ⟨finish true 0 z hz.1.1 (ha true 0 hz.1.1) (Or.inl rfl),
        finish true 1 z hz.1.2 (ha true 1 hz.1.2) (Or.inl rfl)⟩)
    simpa using h
  have hmass := balanced_prefix_probability μ display independent balanced
  have hm : MeasurableSet {z | ∀ j,display j z=true} := by
    have he : {z | ∀ j,display j z=true}=⋂ j,display j ⁻¹' ({true}:Set Bool) := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iInter fun j ↦ (meas j) (measurableSet_singleton true)
  have hcompl := probReal_add_probReal_compl (μ:=μ) hm
  have unloaded := lower false {z | ∀ j,display j z=true}ᶜ
    {z | complete false 0 z ∧
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k} (by
      filter_upwards [allAgree] with z ha hz
      refine ⟨finish false 0 z hz.1.1 (ha false 0 hz.1.1) (Or.inr rfl),?_⟩
      obtain ⟨j,hj⟩ := not_forall.mp hz.2
      let q : Fin (r 1+(32-s 1)) := ⟨r 1+j.val,by omega⟩
      have hqr : r 1≤q.val := by dsimp [q]; omega
      have hne : label false 1 z q≠answer 1 z q.val := by
        intro hh
        have h := (pattern z q hqr).mp hh
        exact hj (by simpa [q] using h)
      have he := ha false 1 hz.1.2 q
      refine ⟨q,hqr,?_,?_⟩
      · cases hnative : ((C false 1).experiment.supportHistory z).event false q.val with
        | none => simp [hnative] at he
        | some p =>
          have hp : p.2=label false 1 z q := by simpa [hnative] using he
          exact ⟨p.1,p.2,rfl,by simpa [hp] using hne⟩
      · rw [identify false 1 z hz.1.2 (ha false 1 hz.1.2)]
        intro k hk
        exact criterion_not_before_needed (hs 1) (hsr 1) _ (unfinished false 1 z)
          (fun hp hh ↦ previous false 1 z hp hh.choose_spec) k (hk.trans_lt q.isLt))
  refine ⟨?_,?_,loaded,by linarith,?_,?_⟩
  · intro d i hc
    rw [←sameMeasure d i]
    exact native_criterion_completion (C d i) (contained d i) (input d i)
      (hs i) (hsr i) (answer i) (label d i) (lo d i) (hi d i)
      (w d i) (initial d i) (next d i) (unfinished d i) (previous d i)
      (streak d i) (correct d i hc)
  · have hind : iIndepFun display (C false 1).run.data.μ := by
      rw [sameMeasure]; exact independent
    have hbal : ∀ j,(C false 1).run.data.μ {z | display j z=true}=
        ENNReal.ofReal (1/2:ℝ) := by
      rw [sameMeasure]; exact balanced
    have h := native_criterion_error (C false 1) (contained false 1) (input false 1)
      (hs 1) (hsr 1) (answer 1) (label false 1) (lo false 1) (hi false 1)
      (w false 1) (initial false 1) (next false 1) (unfinished false 1) (previous false 1)
      display meas hind hbal pattern
    rw [sameMeasure false 1] at h
    exact h
  · intro z h0 h1
    rw [h0.2.2.2,h1.2.2.2]
    exact ⟨rfl,Iff.rfl⟩
  · filter_upwards [allAgree] with z ha hz i k hk
    have hki : k<r i+(32-s i) := by have := hs i; omega
    rw [ha false i (hz false i) ⟨k,hki⟩,ha true i (hz true i) ⟨k,hki⟩,
      samePrefix i z ⟨k,hki⟩ hk]

/-- Positive source margins make both paired native comparisons nontrivial. -/
theorem native_sorting_criterion_robust
    (C : Bool → Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ d i,(C d i).Contained) (input : ∀ d i,(C d i).control.εu=0)
    (r s : Fin 2 → ℕ) (hs : ∀ i,s i<32) (hsr : ∀ i,s i≤r i)
    (answer : Fin 2 → Ω → ℕ → Fin N)
    (label : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → Fin N)
    (lo hi : ∀ d : Bool,∀ i : Fin 2,Ω → Fin (r i+(32-s i)) → ℝ)
    (w : ∀ d i,∀ z∈(C d i).run.good,∀ q,
      LearningWindowMargins (C d i).run z (label d i z q) (lo d i z q) (hi d i z q))
    (initial : ∀ d i z (hz : z∈(C d i).run.good) (h : 0<r i+(32-s i)),
      (w d i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ d i z (hz : z∈(C d i).run.good) (q : Fin (r i+(32-s i)))
      (h : q.val+1<r i+(32-s i)),
      (w d i z hz ⟨q.val+1,h⟩).phase≤lo d i z q+(C d i).run.data.pause false ∧
      hi d i z q+(C d i).run.data.pause false≤hi d i z ⟨q.val+1,h⟩)
    (unfinished : ∀ d i z k,k≤r i → ¬criterion32
      (fun j ↦ ∃ hj:j<r i+(32-s i),label d i z ⟨j,hj⟩=answer i z j) k)
    (previous : ∀ d i z,(h : s i<r i) →
      label d i z ⟨r i-s i-1,by have := hs i; omega⟩≠answer i z (r i-s i-1))
    (streak : ∀ d i z k,(_hl : r i-s i≤k) → (hk : k<r i) →
      label d i z ⟨k,by have := hs i; omega⟩=answer i z k)
    (samePrefix : ∀ i z (q : Fin (r i+(32-s i))),q.val<r i →
      label false i z q=label true i z q)
    (correct : ∀ d i,d=true ∨ i=0 → ∀ z (q : Fin (r i+(32-s i))),
      r i≤q.val → label d i z q=answer i z q.val)
    (display : Fin (32-s 1) → Ω → Bool) (meas : ∀ j,Measurable (display j))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ d i,(C d i).run.data.μ=μ)
    (independent : iIndepFun display μ)
    (balanced : ∀ j,μ {z | display j z=true}=ENNReal.ofReal (1/2:ℝ))
    (pattern : ∀ z (q : Fin (r 1+(32-s 1))) (hqr : r 1≤q.val),
      (label false 1 z q=answer 1 z q.val ↔
        display ⟨q.val-r 1,by omega⟩ z=true))
    (loadedMargin : (C true 0).control.failure+(C true 1).control.failure < 1)
    (unloadedMargin : (C false 0).control.failure+(C false 1).control.failure <
      1-(1/2:ℝ)^(32-s 1)) :
    let ok := fun d i z k ↦ ∃ _hk:k<r i+(32-s i),
      (((C d i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (answer i z k)
    let complete := fun d i z ↦
      (∀ q : Fin (r i+(32-s i)),q.val<r i →
        (((C d i).experiment.supportHistory z).event false q.val).elim
          (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=Sum.inl (label d i z q)) ∧
      criterion32 (ok d i z) (r i+(32-s i)) ∧
      (∀ k<r i+(32-s i),¬criterion32 (ok d i z) k) ∧
      errorsUntil (ok d i z) (r i+(32-s i))=errorsUntil (ok d i z) (r i)
    (∀ d i,d=true ∨ i=0 →
      1-(C d i).control.failure≤μ.real {z | complete d i z}) ∧
    (1-(1/2:ℝ)^(32-s 1)-(C false 1).control.failure≤μ.real {z |
      ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
        (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
          o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (0 < μ.real {z | complete true 0 z ∧ complete true 1 z}) ∧
    (0 < μ.real {z | complete false 0 z ∧
        ∃ q : Fin (r 1+(32-s 1)),r 1≤q.val ∧
          (∃ t o,((C false 1).experiment.supportHistory z).event false q.val=some (t,o) ∧
            o≠answer 1 z q.val) ∧ ∀ k≤q.val,¬criterion32 (ok false 1 z) k}) ∧
    (∀ z,complete true 0 z → complete true 1 z →
      ((errorsUntil (ok true 1 z) (r 1+(32-s 1)):ℤ)-
        (errorsUntil (ok true 0 z) (r 0+(32-s 0)):ℤ)=
        (errorsUntil (ok true 1 z) (r 1):ℤ)-(errorsUntil (ok true 0 z) (r 0):ℤ)) ∧
      (errorsUntil (ok true 1 z) (r 1+(32-s 1))=
        errorsUntil (ok true 0 z) (r 0+(32-s 0)) ↔
        errorsUntil (ok true 1 z) (r 1)=errorsUntil (ok true 0 z) (r 0))) ∧
    (∀ᵐ z∂μ,(∀ d i,z∈(C d i).run.good) → ∀ i k,k<r i →
      (((C false i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)=
      (((C true i).experiment.supportHistory z).event false k).elim
        (Sum.inr () : Fin N ⊕ Unit) (fun p ↦ Sum.inl p.2)) := by
  intro ok complete
  have h := native_sorting_criterion C contained input r s hs hsr answer label lo hi
    w initial next unfinished
    previous streak samePrefix correct display meas μ sameMeasure independent balanced pattern
  exact ⟨h.1,h.2.1,lt_of_lt_of_le (by linarith) h.2.2.1,
    lt_of_lt_of_le (by linarith) h.2.2.2.1,h.2.2.2.2⟩

end
end MindFormal.Concepts
