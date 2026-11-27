import MindFormal.Chapters.Ch07Concepts.RatingConsequences
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The listing score counts six mentions among twenty participants and
then applies unanimous judge corrections. These are functions on existing
native vectors, with no new experiment or record interface. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- Pure finite scoring: repeated mentions by a participant count once.
The judges' YES/NO corrections use their separate native answer slots. -/
def listedAttributes {N K V D : ℕ} (lexical : Fin N → Option (Fin V))
    (yes no : Fin N) (judgeQuery : Fin V → Fin K)
    (v : (Fin 20 ⊕ Fin D) → Fin K → Fin N ⊕ Unit) : Finset (Fin V) :=
  Finset.univ.filter fun a ↦
    ((6≤(Finset.univ.filter fun i : Fin 20 ↦
      ∃ q o,v (Sum.inl i) q=Sum.inl o ∧ lexical o=some a).card) ∧
      ¬∀ j : Fin D,v (Sum.inr j) (judgeQuery a)=Sum.inl no) ∨
    (∀ j : Fin D,v (Sum.inr j) (judgeQuery a)=Sum.inl yes)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Joint
variable {ι : Type*} [Fintype ι] {K : ℕ}
    (C : ι → StateLearning Ω N n T Λ J)
    (label : ι → Ω → Fin K → Fin N) (lo hi : ι → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
include w initial next

/-- A bounded score of a whole participant/judge battery. The proof
derives its common event by a union bound; no agent independence or
supplied joint certificate is used. -/
theorem native_joint_center (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (code : (ι → Fin K → Fin N ⊕ Unit) → ℝ) {V r : ℝ}
    (hV : 0≤V) (range : ∀ v,code v∈Icc 0 V)
    (calibration : ∀ z,code (fun i q ↦ Sum.inl (label i z q))=r) :
    |(∫ z,code (fun i ↦
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z) ∂μ)-r|≤
        V*(∑ i,(C i).control.failure) := by
  let actual := fun z ↦ code (fun i ↦
    (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z)
  have hm : Measurable actual := (measurable_of_countable code).comp
    (Measurable.of_eval fun i ↦ observed_measurable (C i).run _)
  have ia : Integrable actual μ := (integrable_const V).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (range _).1]
      exact (range _).2)
  let good : Set Ω := ⋂ i,(C i).run.good
  have hg : MeasurableSet good := MeasurableSet.iInter fun i ↦
    (learningRun_good_spec (C i).run).1
  have hb : μ.real goodᶜ≤∑ i,(C i).control.failure := by
    rw [show goodᶜ=⋃ i,((C i).run.good)ᶜ by simp [good]]
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [←sameMeasure i]
      exact (learningRun_good_spec (C i).run).2.2)
  have agree z (hz : z∈good) : actual z=r := by
    dsimp [actual]
    have he i := reportPlan_plan_agreement (C i).run _
      (consecutivePlan_margins (C i).run (label i) (lo i) (hi i)
        (w i) (initial i) (next i)) z (mem_iInter.mp hz i)
    change code (fun i ↦ (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z)=r
    simp only [he]
    exact calibration z
  have hr : r∈Icc 0 V := by
    obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure μ
    rw [←calibration z]
    exact range _
  have low := bounded_read_gap μ good hg (fun z ↦ actual z-r)
    (ia.sub (integrable_const r)) (gap:=0) le_rfl hV hb
    (fun z hz ↦ by rw [agree z hz]; simp)
    (fun z _ ↦ by have ha := range (fun i ↦
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z)
                  change -V≤actual z-r; change 0≤actual z ∧ actual z≤V at ha
                  linarith [ha.1,hr.2])
  have high := bounded_read_gap μ good hg (fun z ↦ r-actual z)
    ((integrable_const r).sub ia) (gap:=0) le_rfl hV hb
    (fun z hz ↦ by rw [agree z hz]; simp)
    (fun z _ ↦ by have ha := range (fun i ↦
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z)
                  change -V≤r-actual z; change 0≤actual z ∧ actual z≤V at ha
                  linarith [ha.2,hr.1])
  rw [integral_sub ia (integrable_const r),integral_const,probReal_univ,
    one_smul] at low
  rw [integral_sub (integrable_const r) ia,integral_const,probReal_univ,
    one_smul] at high
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Joint

section Listing
variable {K V D : ℕ}
    (C : Fin 3 → (Fin 20 ⊕ Fin D) → StateLearning Ω N n T Λ J)
    (contained : ∀ l i,(C l i).Contained) (input : ∀ l i,(C l i).control.εu=0)
    (label : Fin 3 → (Fin 20 ⊕ Fin D) → Ω → Fin K → Fin N)
    (lo hi : Fin 3 → (Fin 20 ⊕ Fin D) → Ω → Fin K → ℝ)
    (w : ∀ l i,∀ z∈(C l i).run.good,∀ q,
      LearningWindowMargins (C l i).run z (label l i z q) (lo l i z q) (hi l i z q))
    (initial : ∀ l i z (hz : z∈(C l i).run.good) (h : 0<K),
      (w l i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ l i z (hz : z∈(C l i).run.good) (q : Fin K) (h : q.val+1<K),
      (w l i z hz ⟨q.val+1,h⟩).phase≤lo l i z q+(C l i).run.data.pause false ∧
      hi l i z q+(C l i).run.data.pause false≤hi l i z ⟨q.val+1,h⟩)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ l i,(C l i).run.data.μ=μ)
    (lexical : Fin N → Option (Fin V)) (yes no : Fin N) (judgeQuery : Fin V → Fin K)

include contained input w initial next sameMeasure

/-- IL2.1's common scored listing instrument, including all twenty
participants and all judges. The ideal final lists have the brought
hierarchy's sizes; the actual expectation is derived from native acts. -/
theorem native_listed_additions {s m d ε : ℝ}
    (calibration : ∀ l z,
      ((listedAttributes lexical yes no judgeQuery
        (fun i q ↦ Sum.inl (label l i z q))).card:ℝ)=
          (![s,s+m,s+m+d]:Fin 3→ℝ) l)
    (bill : ∀ l,(∑ i,(C l i).control.failure)≤ε)
    (separated : 4*(V:ℝ)*ε < m-d) :
    let A := fun l ↦ ∫ z,
      ((listedAttributes lexical yes no judgeQuery (fun i ↦
        (consecutivePlan (C l i).run K (label l i) (lo l i) (hi l i)).observed z)).card:ℝ) ∂μ
    (∀ l i,∀ᵐ z∂μ,z∈(C l i).run.good →
      (C l i).experiment.OnOwnNoise z (C l i).horizon) ∧
    (∀ l,|A l-(![s,s+m,s+m+d]:Fin 3→ℝ) l|≤(V:ℝ)*ε) ∧
    m-d-4*(V:ℝ)*ε≤(A 1-A 0)-(A 2-A 1) ∧ 0<(A 1-A 0)-(A 2-A 1) := by
  intro A
  have bounds l : |A l-(![s,s+m,s+m+d]:Fin 3→ℝ) l|≤(V:ℝ)*ε := by
    apply (native_joint_center (C l) (label l) (lo l) (hi l)
      (w l) (initial l) (next l) μ (sameMeasure l)
      (fun v ↦ ((listedAttributes lexical yes no judgeQuery v).card:ℝ))
      (Nat.cast_nonneg V) (fun v ↦ ⟨Nat.cast_nonneg _,by
        exact_mod_cast (show (listedAttributes lexical yes no judgeQuery v).card≤V by
          simpa using Finset.card_le_card (Finset.subset_univ
            (listedAttributes lexical yes no judgeQuery v)))⟩) (calibration l)).trans
    exact mul_le_mul_of_nonneg_left (bill l) (Nat.cast_nonneg V)
  have h0 := abs_le.mp (bounds 0)
  have h1 := abs_le.mp (bounds 1)
  have h2 := abs_le.mp (bounds 2)
  norm_num at h0 h1 h2
  have margin : m-d-4*(V:ℝ)*ε≤(A 1-A 0)-(A 2-A 1) := by
    linarith [h0.2,h1.1,h2.2]
  refine ⟨?_,bounds,margin,by linarith⟩
  intro l i
  rw [←sameMeasure l i]
  exact ((C l i).own_tube (contained l i) (input l i)).2.2.1
end Listing

end
end MindFormal.Concepts
