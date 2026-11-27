import MindFormal.Chapters.Ch07Concepts.FiniteIllustrations
import MindFormal.Chapters.Ch07Concepts.VerificationNative
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The six reported ratings use the common declared score on the existing
native vectors. The complete moving discrepancy is in the source windows;
no observed score, first label or mean is a premise. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Battery
variable {ι : Type*} [Fintype ι] {K : ℕ}
    (C : ι → StateLearning Ω N n T Λ J)
    (label : ι → Ω → Fin K → Fin N) (lo hi : ι → Ω → Fin K → ℝ)
    (w : ∀ i, ∀ z ∈ (C i).run.good, ∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)

include w initial next

/-- A common prepared draw permits a joint finite battery. Correlation of
the experiments is unrestricted; the conclusion is a union bound. -/
theorem native_battery_agreement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i, (C i).run.data.μ=μ) :
    1-(∑ i,(C i).control.failure) ≤ μ.real {z | ∀ i,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z =
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).label z} := by
  let good : Set Ω := ⋂ i, (C i).run.good
  have hm : MeasurableSet good := MeasurableSet.iInter fun i ↦
    (learningRun_good_spec (C i).run).1
  have hb : μ.real goodᶜ ≤ ∑ i,(C i).control.failure := by
    have he : goodᶜ=⋃ i,((C i).run.good)ᶜ := by simp [good]
    rw [he]
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [← sameMeasure i]
      exact (learningRun_good_spec (C i).run).2.2)
  have mass := probReal_add_probReal_compl (μ:=μ) hm
  have ha : 1-(∑ i,(C i).control.failure) ≤ μ.real good := by linarith
  apply ha.trans (measureReal_mono ?_)
  intro z hz i
  exact reportPlan_plan_agreement (C i).run _
    (consecutivePlan_margins (C i).run (label i) (lo i) (hi i)
      (w i) (initial i) (next i)) z (mem_iInter.mp hz i)
end Battery

section Ratings
variable {K : ℕ} (C : Fin 6 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 6 → Ω → Fin K → Fin N) (lo hi : Fin 6 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z ∈ (C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (code : Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : Measurable (Function.uncurry code))
    (range : ∀ z v,code z v∈Icc (1:ℝ) 7)
    (calibration : ∀ i z,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).predicted code z=demandRating i)

include contained input w initial next meas range calibration

/-- VN3.8, including the joint six-bin event and the exact factor six.
The calibration concerns the common instrument on the declared reference,
never a measured native outcome. -/
theorem native_rating_margins (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ) :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    (∀ i,∀ᵐ z ∂(C i).run.data.μ,
      z∈(C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|A i-demandRating i|≤6*(C i).control.failure) ∧
    1-6*((C 0).control.failure+(C 1).control.failure+
      (C 2).control.failure+(C 3).control.failure)≤(A 2-A 3)-(A 0-A 1) ∧
    |A 4-A 5|≤6*((C 4).control.failure+(C 5).control.failure) ∧
    1-(∑ i,(C i).control.failure)≤μ.real {z | ∀ i,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).read code z=demandRating i} := by
  intro A
  obtain ⟨ho,hb⟩ := native_family_centers C contained input label lo hi w initial next
    (fun _ ↦ code) (fun _ ↦ meas) (by norm_num : (1:ℝ)≤7)
    (fun _ ↦ range) demandRating calibration
  have bounds i : |A i-demandRating i|≤6*(C i).control.failure := by
    simpa only [show (7:ℝ)-1=6 by norm_num] using hb i
  obtain ⟨gap,vanish⟩ := rating_mean_margins A (fun i ↦ (C i).control.failure) bounds
  refine ⟨ho,bounds,gap,vanish,?_⟩
  apply (native_battery_agreement C label lo hi w initial next μ sameMeasure).trans
    (measureReal_mono ?_)
  intro z hz i
  change code z ((consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z)=_
  rw [hz i]
  exact calibration i z

/-- Moderate load widens the actual reported mean gap once the four full
failure allowances leave a strict positive margin. -/
theorem native_rating_widens
    (separated : 6*((C 0).control.failure+(C 1).control.failure+
      (C 2).control.failure+(C 3).control.failure)<1) :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    A 0-A 1<A 2-A 3 := by
  intro A
  obtain ⟨_,hb⟩ := native_family_centers C contained input label lo hi w initial next
    (fun _ ↦ code) (fun _ ↦ meas) (by norm_num : (1:ℝ)≤7)
    (fun _ ↦ range) demandRating calibration
  have h := (rating_mean_margins A (fun i ↦ (C i).control.failure)
    (fun i ↦ by simpa only [show (7:ℝ)-1=6 by norm_num] using hb i)).1
  linarith

/-- High load erases the reference distinction up to exactly the charged
two-query allowance. It asserts approximate equality of noisy means. -/
theorem native_rating_vanishes :
    let A := fun i ↦ ∫ z,(consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      code z ∂(C i).run.data.μ
    |A 4-A 5|≤6*((C 4).control.failure+(C 5).control.failure) := by
  intro A
  obtain ⟨_,hb⟩ := native_family_centers C contained input label lo hi w initial next
    (fun _ ↦ code) (fun _ ↦ meas) (by norm_num : (1:ℝ)≤7)
    (fun _ ↦ range) demandRating calibration
  exact (rating_mean_margins A (fun i ↦ (C i).control.failure)
    (fun i ↦ by simpa only [show (7:ℝ)-1=6 by norm_num] using hb i)).2
end Ratings

end
end MindFormal.Concepts
