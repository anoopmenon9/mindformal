import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
import MindFormal.Chapters.Ch07Concepts.IllustrationTransfers
import Mathlib.Probability.Distributions.SetBernoulli
set_option linter.style.header false
set_option linter.style.whitespace false

/-! ABX and head-turn scoring are separate finite response instruments.
Independence belongs to the prepared reference corner, not native trials. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators unitInterval
attribute [local instance] Classical.propDecidable

/-- A matching response with a fixed A tie route. -/
def matchA (a b x : Bool) : Bool :=
  if x=a ∧ x≠b then true else if x=b ∧ x≠a then false else true

theorem matchA_distinct (a b source : Bool) (hab : a≠b) :
    matchA a b (if source then a else b)=source := by
  cases a <;> cases b <;> cases source <;> simp_all [matchA]

theorem matchA_same (a x : Bool) : matchA a a x=true := by
  simp [matchA]

/-- The eight-of-ten calculation is derived from the prepared product
law. It is not a supplied native pass probability or a binomial-law premise. -/
theorem prepared_head_turn_pass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : I) (prepared : Ω → Set (Fin 10))
    (law : IsSetBernoulli prepared Set.univ p μ) :
    μ.real {z | 8≤(prepared z).ncard}=headTurnPass p := by
  rw [law.measureReal_eq (p:=fun u : Set (Fin 10) ↦ 8≤u.ncard)
    (Set.to_countable _).measurableSet]
  have he : {u : Set (Fin 10) | 8≤u.ncard}=
      ⋃ k∈(Finset.Icc 8 10),{u : Set (Fin 10) | u.ncard=k} := by
    ext u
    have hu : u.ncard≤10 := by simpa using u.ncard_le_card
    simp only [mem_ofPred_eq,mem_iUnion,Finset.mem_Icc]
    constructor
    · intro h; exact ⟨u.ncard,⟨h,hu⟩,rfl⟩
    · rintro ⟨k,⟨hk,_⟩,he⟩; omega
  rw [he,measureReal_biUnion_finset]
  · have hs k : (setBernoulli (Set.univ:Set (Fin 10)) p).real
        {u | u.ncard=k}=(Nat.choose 10 k:ℝ)*(p:ℝ)^k*(1-p:ℝ)^(10-k) := by
      have h := map_ncard_setBernoulli_real_singleton
        (Set.finite_univ : (Set.univ:Set (Fin 10)).Finite) p k
      rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton k)] at h
      have heq : Set.ncard ⁻¹' ({k}:Set ℕ)={u : Set (Fin 10) | u.ncard=k} := by
        ext u; rfl
      rw [heq] at h
      simpa using h
    simp_rw [hs]
    norm_num [Finset.sum_Icc_succ_top,headTurnPass,Nat.choose]
  · intro i hi j hj hij
    exact Set.disjoint_left.mpr fun u hui huj ↦ hij (hui.symm.trans huj)
  · intro k hk
    exact (Set.to_countable _).measurableSet

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Protocol
variable {K : ℕ} (C : Fin 2 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 2 → Ω → Fin K → Fin N) (lo hi : Fin 2 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
include contained input w initial next

/-- Across records distinguish A and B; within records coincide. The
same acquired matching rule, with its strict A tie bias in the source
windows, yields the measured ABX gap after the entire sequential trial. -/
theorem native_abx (query : Fin K) (answerA answerB : Fin N) (different : answerA≠answerB)
    (source : Ω → Bool) (record : Fin 2 → Ω → Fin 2 → Bool)
    (across : ∀ z,record 0 z 0≠record 0 z 1)
    (within : ∀ z,record 1 z 0=record 1 z 1)
    (matching : ∀ i z,label i z query=
      if matchA (record i z 0) (record i z 1)
        (if source z then record i z 0 else record i z 1) then answerA else answerB)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (pA : ℝ) (frequency : μ.real {z | source z=true}=pA)
    (margin : (C 0).control.failure+(C 1).control.failure<1-pA) :
    let accuracy := fun i ↦ μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z query=
        Sum.inl (if source z then answerA else answerB)}
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    |accuracy 0-1|≤(C 0).control.failure ∧
    |accuracy 1-pA|≤(C 1).control.failure ∧
    1-pA-(C 0).control.failure-(C 1).control.failure≤accuracy 0-accuracy 1 ∧
    accuracy 1<accuracy 0 := by
  intro accuracy
  have hs i := native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
    (fun z v ↦ v query=Sum.inl (if source z then answerA else answerB))
  have hc0 z : label 0 z query=(if source z then answerA else answerB) := by
    rw [matching 0 z,matchA_distinct _ _ _ (across z)]
  have hc1 z : label 1 z query=answerA := by
    rw [matching 1 z,within z,matchA_same]
    rfl
  have ref0 : {z | (consecutivePlan (C 0).run K (label 0) (lo 0) (hi 0)).label z query=
      Sum.inl (if source z then answerA else answerB)}=Set.univ := by
    ext z
    exact iff_true_intro (congrArg Sum.inl (hc0 z))
  have ref1 : {z | (consecutivePlan (C 1).run K (label 1) (lo 1) (hi 1)).label z query=
      Sum.inl (if source z then answerA else answerB)}={z | source z=true} := by
    ext z
    change (Sum.inl (label 1 z query):Fin N ⊕ Unit)=_ ↔ _
    rw [hc1 z]
    cases h : source z <;> simp [h,different]
  have h0 : |accuracy 0-1|≤(C 0).control.failure := by
    have h := (hs 0).2
    rw [sameMeasure 0,ref0,probReal_univ] at h
    exact h
  have h1 : |accuracy 1-pA|≤(C 1).control.failure := by
    have h := (hs 1).2
    rw [sameMeasure 1,ref1,frequency] at h
    exact h
  have gap := abx_native_gap h0 h1
  refine ⟨?_,h0,h1,gap,by linarith⟩
  intro i
  rw [←sameMeasure i]
  exact (hs i).1

/-- The younger fine-route and older common-route preparations have
separate full ten-opportunity response certificates. The product law is
only a reference-preparation condition; the actual trials remain coupled. -/
theorem native_head_turn (opportunity : Fin 10 → Fin K)
    (answer : Ω → Fin 10 → Fin N) (p : Fin 2 → I)
    (prepared : Fin 2 → Ω → Set (Fin 10))
    (law : ∀ i,IsSetBernoulli (prepared i) Set.univ (p i) (C i).run.data.μ)
    (pattern : ∀ i z j,label i z (opportunity j)=answer z j ↔ j∈prepared i z)
    (separated : (C 0).control.failure+(C 1).control.failure <
      headTurnPass (p 0)-headTurnPass (p 1)) :
    let pass := fun i ↦ (C i).run.data.μ.real {z |
      8≤(Finset.univ.filter fun j : Fin 10 ↦
        (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (opportunity j)=
          Sum.inl (answer z j)).card}
    (∀ i,∀ᵐ z∂(C i).run.data.μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|pass i-headTurnPass (p i)|≤(C i).control.failure) ∧
    headTurnPass (p 0)-headTurnPass (p 1)-
      (C 0).control.failure-(C 1).control.failure≤pass 0-pass 1 ∧ pass 1<pass 0 := by
  intro pass
  have hs i := native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
    (fun z v ↦ 8≤(Finset.univ.filter fun j : Fin 10 ↦
      v (opportunity j)=Sum.inl (answer z j)).card)
  have ref i : {z | 8≤(Finset.univ.filter fun j : Fin 10 ↦
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).label z (opportunity j)=
        Sum.inl (answer z j)).card}={z | 8≤(prepared i z).ncard} := by
    ext z
    have he : (Finset.univ.filter fun j : Fin 10 ↦
        (Sum.inl (label i z (opportunity j)):Fin N ⊕ Unit)=Sum.inl (answer z j))=
        (prepared i z).toFinset := by
      ext j; simp [pattern]
    change (8≤(Finset.univ.filter fun j : Fin 10 ↦
      (Sum.inl (label i z (opportunity j)):Fin N ⊕ Unit)=Sum.inl (answer z j)).card) ↔
        8≤(prepared i z).ncard
    rw [he,Set.ncard_eq_toFinset_card']
  have bounds i : |pass i-headTurnPass (p i)|≤(C i).control.failure := by
    have h := (hs i).2
    rw [ref i,prepared_head_turn_pass (C i).run.data.μ (p i) (prepared i) (law i)] at h
    exact h
  have h0 := abs_le.mp (bounds 0)
  have h1 := abs_le.mp (bounds 1)
  refine ⟨fun i ↦ (hs i).1,bounds,?_,?_⟩ <;> linarith [h0.1,h1.2]
end Protocol

end
end MindFormal.Concepts
