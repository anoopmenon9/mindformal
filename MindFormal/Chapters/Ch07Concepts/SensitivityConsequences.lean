import MindFormal.Chapters.Ch07Concepts.CriterionComparisons
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The same/different read is the common normal quantile transform.
Its inverse identity specifies that instrument; its stated interior
derivative budget is used by the mean value theorem, not assumed Lipschitz. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The eight cells are trained/control across hits, trained/control
within hits, then their four false alarms. The native comparison uses
each pair class's own baseline. Matched route allocation determines the
reference hit increase and leaves the false-alarm terms unchanged. -/
theorem native_sensitivity {K : ℕ} (C : Fin 8 → StateLearning Ω N n T Λ J)
    (contained : ∀ i,(C i).Contained) (input : ∀ i,(C i).control.εu=0)
    (label : Fin 8 → Ω → Fin K → Fin N) (lo hi : Fin 8 → Ω → Fin K → ℝ)
    (w : ∀ i,∀ z∈(C i).run.good,∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z∈(C i).run.good) (h : 0<K),(w i z hz ⟨0,h⟩).phase≤0)
    (next : ∀ i z (hz : z∈(C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase≤lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false≤hi i z ⟨q.val+1,h⟩)
    (query : Fin 8 → Fin K) (different : Fin N)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (sameMeasure : ∀ i,(C i).run.data.μ=μ)
    (category : Set Ω) (physical : Fin 4 → Set Ω)
    (_categoryMeas : MeasurableSet category) (physicalMeas : ∀ i,MeasurableSet (physical i))
    (allocation : Disjoint category (physical 0))
    (q : ℝ) (routeFraction : μ.real category=q) (hq : q∈Ioo 0 1)
    (matching : ∀ i z,label i z (query i)=different ↔
      z∈(![category∪physical 0,physical 0,physical 1,physical 1,
        physical 2,physical 2,physical 3,physical 3]:Fin 8→Set Ω) i)
    (Q DQ : ℝ → ℝ)
    (normalRead : ∀ p∈Ioo (0:ℝ) 1,cdf (gaussianReal 0 1) (Q p)=p)
    (ε L e : ℝ) (_hε : 0≤ε) (hL : 0≤L) (he : 0<e)
    (derivative : ∀ p∈Icc e (1-e),HasDerivAt Q (DQ p) p)
    (derivativeBound : ∀ p∈Icc e (1-e),|DQ p|≤L)
    (bill : ∀ i,(C i).control.failure≤ε)
    (referenceInterior : ∀ i,
      (![μ.real (physical 0)+q,μ.real (physical 0),μ.real (physical 1),μ.real (physical 1),
        μ.real (physical 2),μ.real (physical 2),μ.real (physical 3),μ.real (physical 3)] :
          Fin 8→ℝ) i∈Icc e (1-e))
    (actualInterior : ∀ i,μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl different}∈Icc e (1-e))
    (margin : 8*L*ε<Q (μ.real (physical 0)+q)-Q (μ.real (physical 0))) :
    let A := fun i ↦ μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).observed z (query i)=
        Sum.inl different}
    let R : Fin 8→ℝ :=
      ![μ.real (physical 0)+q,μ.real (physical 0),μ.real (physical 1),μ.real (physical 1),
        μ.real (physical 2),μ.real (physical 2),μ.real (physical 3),μ.real (physical 3)]
    let interaction := fun v : Fin 8→ℝ ↦
      ((Q (v 0)-Q (v 4))-(Q (v 1)-Q (v 5)))-
        ((Q (v 2)-Q (v 6))-(Q (v 3)-Q (v 7)))
    (∀ i,∀ᵐ z∂μ,z∈(C i).run.good →
      (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i,|A i-R i|≤ε) ∧
    (∀ i : Fin 4,
      |(Q (A ⟨i.val,by omega⟩)-Q (A ⟨i.val+4,by omega⟩))-
        (Q (R ⟨i.val,by omega⟩)-Q (R ⟨i.val+4,by omega⟩))|≤2*L*ε) ∧
    interaction R=Q (μ.real (physical 0)+q)-Q (μ.real (physical 0)) ∧
    0 < interaction R ∧ |interaction A-interaction R|≤8*L*ε ∧ 0 < interaction A := by
  intro A R interaction
  have hs i := native_criterion_probability (C i) (contained i) (input i)
    (label i) (lo i) (hi i) (w i) (initial i) (next i)
    (fun _ v ↦ v (query i)=Sum.inl different)
  have ref i : μ.real {z |
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).label z (query i)=
        Sum.inl different}=R i := by
    have hset : {z |
        (consecutivePlan (C i).run K (label i) (lo i) (hi i)).label z (query i)=
          Sum.inl different}=
        (![category∪physical 0,physical 0,physical 1,physical 1,
          physical 2,physical 2,physical 3,physical 3]:Fin 8→Set Ω) i := by
      ext z
      change (Sum.inl (label i z (query i)):Fin N ⊕ Unit)=Sum.inl different ↔ _
      rw [Sum.inl.injEq]
      exact matching i z
    rw [hset]
    fin_cases i <;> norm_num [R]
    rw [measureReal_union (μ:=μ) allocation (physicalMeas 0),routeFraction]
    ring
  have bounds i : |A i-R i|≤ε := by
    have h := (hs i).2
    rw [sameMeasure i,ref i] at h
    exact h.trans (bill i)
  have quantileBounds i : |Q (A i)-Q (R i)|≤L*ε := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (derivative x hx).hasDerivWithinAt)
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using derivativeBound x hx)
      (convex_Icc e (1-e)) (referenceInterior i) (actualInterior i)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (bounds i) hL)
  have cellBounds (i : Fin 4) :
      |(Q (A ⟨i.val,by omega⟩)-Q (A ⟨i.val+4,by omega⟩))-
        (Q (R ⟨i.val,by omega⟩)-Q (R ⟨i.val+4,by omega⟩))|≤2*L*ε := by
    have h1 := abs_le.mp (quantileBounds ⟨i.val,by omega⟩)
    have h2 := abs_le.mp (quantileBounds ⟨i.val+4,by omega⟩)
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  have identity : interaction R=Q (μ.real (physical 0)+q)-Q (μ.real (physical 0)) := by
    norm_num [interaction,R]
  have refPositive : 0 < interaction R := by
    rw [identity,sub_pos]
    apply lt_of_not_ge
    intro hnot
    have hm := monotone_cdf (gaussianReal 0 1) hnot
    have h0 := referenceInterior 0
    have h1 := referenceInterior 1
    norm_num [R] at h0 h1
    rw [normalRead _ ⟨by linarith [h0.1],by linarith [h0.2]⟩,
      normalRead _ ⟨by linarith [h1.1],by linarith [h1.2]⟩] at hm
    linarith [hq.1]
  have error : |interaction A-interaction R|≤8*L*ε := by
    have h0 := abs_le.mp (cellBounds 0)
    have h1 := abs_le.mp (cellBounds 1)
    have h2 := abs_le.mp (cellBounds 2)
    have h3 := abs_le.mp (cellBounds 3)
    change |_ - _|≤_
    dsimp [interaction] at *
    exact abs_le.mpr ⟨by linarith [h0.1,h1.2,h2.2,h3.1],
      by linarith [h0.2,h1.1,h2.1,h3.2]⟩
  refine ⟨?_,bounds,cellBounds,identity,refPositive,error,?_⟩
  · intro i
    rw [←sameMeasure i]
    exact (hs i).1
  · rw [←identity] at margin
    linarith [(abs_le.mp error).1]

end
end MindFormal.Concepts
