import MindFormal.Chapters.Ch07Concepts.IllustrationTransfers
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Each instrument is a scoring function on ReportPlan's native vector.
The reference label map is primitive prepared data; source windows certify
that map. All releases and the finite failure in the conclusions are derived. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

section Family
variable {ι : Type*} {K : ℕ} (C : ι → StateLearning Ω N n T Λ J)
    (contained : ∀ i, (C i).Contained) (input : ∀ i, (C i).control.εu=0)
    (label : ι → Ω → Fin K → Fin N) (lo hi : ι → Ω → Fin K → ℝ)
    (w : ∀ i, ∀ z ∈ (C i).run.good, ∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase ≤ lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false ≤ hi i z ⟨q.val+1,h⟩)
    (labelsMeasurable : ∀ i, Measurable (fun z q ↦ Sum.inl (label i z q) :
      Ω → Fin K → Fin N ⊕ Unit))
    (code : ι → Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : ∀ i, Measurable (Function.uncurry (code i)))

include contained input w initial next labelsMeasurable meas

/-- Arbitrary prepared reference ensemble, including random boards and
training-selected participants. The reference mean is computed by integration. -/
theorem native_ensemble_bounds {a b : ℝ} (hab : a≤b)
    (range : ∀ i z v, code i z v ∈ Icc a b) :
    (∀ i, ∀ᵐ z ∂(C i).run.data.μ,
      z ∈ (C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i, |(∫ z, (consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      (code i) z ∂(C i).run.data.μ)-
      (∫ z, (consecutivePlan (C i).run K (label i) (lo i) (hi i)).predicted
        (code i) z ∂(C i).run.data.μ)| ≤ (b-a)*(C i).control.failure) := by
  constructor
  · intro i
    exact ((C i).own_tube (contained i) (input i)).2.2.1
  · intro i
    exact finite_score_ensemble (C i).run _
      (consecutivePlan_margins (C i).run (label i) (lo i) (hi i)
        (w i) (initial i) (next i))
      (labelsMeasurable i) (code i) (meas i) hab (range i)

end Family

section Listing
variable {K : ℕ} (C : Fin 3 → StateLearning Ω N n T Λ J)
    (contained : ∀ i, (C i).Contained) (input : ∀ i, (C i).control.εu=0)
    (label : Fin 3 → Ω → Fin K → Fin N) (lo hi : Fin 3 → Ω → Fin K → ℝ)
    (w : ∀ i, ∀ z ∈ (C i).run.good, ∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase ≤ lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false ≤ hi i z ⟨q.val+1,h⟩)
    (code : Fin 3 → Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : ∀ i, Measurable (Function.uncurry (code i)))

include contained input w initial next meas

/-- IL2.1's full native listing instrument. The calibration is the common
lexical/judging map on the declared ideal property lists. It is not a
premise about any participant's observed list. -/
theorem listing_native_additions {s m d V ε : ℝ} (hV : 0≤V)
    (range : ∀ i z v, code i z v ∈ Icc 0 V)
    (calibration : ∀ i z,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).predicted (code i) z=
        (![s,s+m,s+m+d] : Fin 3 → ℝ) i)
    (bill : ∀ i, (C i).control.failure≤ε) (separated : 4*V*ε < m - d) :
    let A := fun i ↦ ∫ z, (consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      (code i) z ∂(C i).run.data.μ
    (∀ i, ∀ᵐ z ∂(C i).run.data.μ,
      z ∈ (C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i, |A i-(![s,s+m,s+m+d] : Fin 3 → ℝ) i|≤V*ε) ∧
    m-d-4*V*ε≤(A 1-A 0)-(A 2-A 1) ∧ 0<(A 1-A 0)-(A 2-A 1) := by
  intro A
  obtain ⟨ho,hb⟩ := native_family_centers C contained input label lo hi w initial next
    code meas hV range (![s,s+m,s+m+d]) calibration
  have bounds i : |A i-(![s,s+m,s+m+d] : Fin 3 → ℝ) i|≤V*ε := by
    have hbi : |A i-(![s,s+m,s+m+d] : Fin 3 → ℝ) i|≤V*(C i).control.failure := by
      simpa only [sub_zero] using hb i
    exact hbi.trans (mul_le_mul_of_nonneg_left (bill i) hV)
  have hs := bounds 0
  have hm := bounds 1
  have hd := bounds 2
  norm_num at hs hm hd
  have gap := listing_addition_bound hs hm hd
  exact ⟨ho,bounds,gap,by linarith⟩
end Listing

end
end MindFormal.Concepts
