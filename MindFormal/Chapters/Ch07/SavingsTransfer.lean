import MindFormal.Chapters.Ch07.SavingsRead
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI1.5--6: actual finite native records, counted intervals, the original
learning denominator, and both finite savings comparisons on one joint event. -/
namespace MindFormal.SavingsTransfer
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def budget {K : ℕ} (coeff radius : Fin K → ℝ) (extra : ℝ) :=
  (∑ q, |coeff q| * radius q)+extra

def referenceTime {K : ℕ} (coeff center : Fin K → ℝ) := ∑ q, coeff q*center q

def ratioBill (td t0 bd b0 : ℝ) := bd/(t0-b0)+td*b0/(t0*(t0-b0))

theorem finite (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    {K : ℕ} (label : A → Ω → Fin K → Fin N) (center : A → Ω → Fin K → ℝ)
    (radius phase coeff : A → Fin K → ℝ) (extra : A → ℝ)
    (read : A → Ω → ℝ) (baseline : A)
    (hr : ∀ a q, 0 ≤ radius a q) (hp : ∀ a q, 0 ≤ phase a q)
    (hl : ∀ a z q, 0 ≤ center a z q-radius a q)
    (hH : ∀ a z q, center a z q+radius a q ≤ (C a).horizon)
    (hout : ∀ a z q, (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q j, (C a).run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase a q) (center a z q-radius a q),
      (C a).run.score z j t+(C a).run.error < (C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q, (C a).run.data.reads.actionBar+(C a).run.error ≤
      (C a).run.score z (label a z q) (center a z q+radius a q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q j, j ≠ label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a q) (center a z q+radius a q),
      (C a).run.score z j t+(C a).run.error < (C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a (h : 0<K), phase a ⟨0,h⟩ ≤ 0)
    (next : ∀ a z (q : Fin K) (h : q.val+1<K),
      phase a ⟨q.val+1,h⟩ ≤ center a z q-radius a q+(C a).run.data.pause false ∧
      center a z q+radius a q+(C a).run.data.pause false ≤
        center a z ⟨q.val+1,h⟩+radius a ⟨q.val+1,h⟩)
    (calibrate : ∀ a z, |read a z-SavingsRead.time (C a) (coeff a) z| ≤ extra a)
    (hbase : ∀ z, 0 < referenceTime (coeff baseline) (center baseline z))
    (hden : ∀ z, budget (coeff baseline) (radius baseline) (extra baseline) <
      referenceTime (coeff baseline) (center baseline z))
    (htime : ∀ a z, 0 ≤ referenceTime (coeff a) (center a z)) :
    let good := ⋂ a, (C a).run.good
    let tb := fun a z ↦ referenceTime (coeff a) (center a z)
    let b := fun a ↦ budget (coeff a) (radius a) (extra a)
    let sav := fun a z ↦ 1-read a z/read baseline z
    let sb := fun a z ↦ 1-tb a z/tb baseline z
    let err := fun a z ↦ ratioBill (tb a z) (tb baseline z) (b a) (b baseline)
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    ∀ z ∈ good,
      (∀ a q, ((C a).run.record q.val z).2=Sum.inl (label a z q)) ∧
      (∀ a, |read a z-tb a z| ≤ b a) ∧ 0 < read baseline z ∧
      (∀ a, |sav a z-sb a z| ≤ err a z) ∧
      (∀ a d, err a z+err d z < sb a z-sb d z → sav d z < sav a z) ∧
      (∀ a d e w, 0 ≤ w → w ≤ 1 →
        w*err a z+(1-w)*err e z+err d z < w*sb a z+(1-w)*sb e z-sb d z →
        sav d z < w*sav a z+(1-w)*sav e z) := by
  intro good tb b sav sb err
  have cert a := PracticeSequence.records (C a) (hC a) (hu a) (label a) (center a)
    (radius a) (phase a) (hr a) (hp a) (hl a) (hH a) (hout a)
    (before a) (winner a) (rivals a) (initial a) (next a)
  have joint := SavingsRead.joint mu (fun a ↦ (C a).run.good) (fun a ↦ (cert a).1)
    (fun a ↦ (C a).run.control.failure) (fun a ↦ by simpa only [hmu a] using (cert a).2.1)
  refine ⟨joint.1,joint.2,fun a ↦ ?_,fun z hz ↦ ?_⟩
  · simpa only [hmu a] using (cert a).2.2.1
  · have hz' a : z ∈ (C a).run.good := mem_iInter.mp hz a
    have ht a : |read a z-tb a z| ≤ b a := by
      have h := SavingsRead.time_error (C a) (coeff a) (center a z) (radius a) z
        (fun q ↦ ((cert a).2.2.2 z (hz' a) q).2)
      change |read a z-referenceTime (coeff a) (center a z)| ≤
        (∑ q, |coeff a q| * radius a q)+extra a
      calc _ ≤ |read a z-SavingsRead.time (C a) (coeff a) z|+
            |SavingsRead.time (C a) (coeff a) z-referenceTime (coeff a) (center a z)| :=
          abs_sub_le _ _ _
        _ ≤ extra a+(∑ q, |coeff a q| * radius a q) := add_le_add (calibrate a z) h
        _ = _ := by ring
    have ratios a := SavingsRead.ratio_error (hbase z) (hden z) (htime a z) (ht baseline) (ht a)
    refine ⟨fun a q ↦ ((cert a).2.2.2 z (hz' a) q).1,ht,(ratios baseline).1,
      fun a ↦ (ratios a).2,?_,?_⟩
    · intro a d h
      exact SavingsRead.fall (ratios a).2 (ratios d).2 h
    · intro a d e w hw hw1 h
      exact SavingsRead.flatten hw hw1 (ratios a).2 (ratios d).2 (ratios e).2 h

end
end MindFormal.SavingsTransfer
