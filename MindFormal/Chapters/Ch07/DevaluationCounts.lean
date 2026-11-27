import MindFormal.Chapters.Ch07.CompletePracticeCounts
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The distinct press and food-test consequences of the original full
finite native-pattern transfer. All acts, deferrals and counts are derived. -/
namespace MindFormal.DevaluationCounts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
open CompletePracticeCounts

theorem devaluation (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    (length : A → Ω → ℕ) (label : A → Ω → ℕ → Fin N)
    (center radius phase : A → Ω → ℕ → ℝ) (output : A → Fin N) (reference : A → ℝ)
    (hcap : ∀ a z, length a z ≤ cap (C a))
    (hr : ∀ a z q, q<length a z → 0 ≤ radius a z q)
    (hp : ∀ a z q, q<length a z → 0 ≤ phase a z q)
    (hl : ∀ a z q, q<length a z → 0 ≤ center a z q-radius a z q)
    (hH : ∀ a z q, q<length a z → center a z q+radius a z q ≤ (C a).horizon)
    (hout : ∀ a z q, q<length a z → (C a).run.data.reads.outputs (label a z q)=true)
    (before : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j,
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Ico (phase a z q) (center a z q-radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (winner : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z,
      (C a).run.data.reads.actionBar+(C a).run.error ≤
        (C a).run.score z (label a z q) (center a z q+radius a z q))
    (rivals : ∀ a, ∀ z ∈ (C a).run.good, ∀ q<length a z, ∀ j, j≠label a z q →
      (C a).run.data.reads.outputs j=true → ∀ t ∈ Icc (center a z q-radius a z q) (center a z q+radius a z q),
      (C a).run.score z j t+(C a).run.error<(C a).run.score z (label a z q) t-(C a).run.error)
    (initial : ∀ a z, 0<length a z → phase a z 0 ≤ 0)
    (next : ∀ a z q, q+1<length a z →
      phase a z (q+1) ≤ center a z q-radius a z q+(C a).run.data.pause false ∧
      center a z q+radius a z q+(C a).run.data.pause false ≤ center a z (q+1)+radius a z (q+1))
    (quiet : ∀ a, ∀ z ∈ (C a).run.good,
      ∀ t ∈ Icc (quietStart (C a) (length a z) (center a z) (radius a z)) ((C a).horizon:ℝ), ∀ j,
      (C a).run.data.reads.outputs j=true → (C a).run.score z j t+(C a).run.error<(C a).run.data.reads.actionBar)
    (calibrate : ∀ a z, number (length a z) (label a z) (output a)=reference a)
    (longC longD shortC shortD foodAccept foodReject : A) (longCount shortCount foodCount : ℝ)
    (hlong : 0 < longCount) (hfood : 0 < foodCount)
    (long_control : reference longC=longCount) (long_devalued : reference longD=longCount)
    (short_control : reference shortC=shortCount) (short_devalued : reference shortD=0)
    (food_accept : reference foodAccept=0) (food_reject : reference foodReject=foodCount) :
    let good := ⋂ a, (C a).run.good
    let read := fun a z ↦ (C a).run.reportCount (output a) 0 (C a).horizon z
    let mean := fun a ↦ ∫ z, read a z ∂mu
    let bill := fun a ↦ (cap (C a):ℝ)*(C a).run.control.failure
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    (∀ z ∈ good, read longC z=longCount ∧ read longD z=longCount ∧ 0 < read longD z ∧
      read shortC z=shortCount ∧ read shortD z=0 ∧ read foodAccept z=0 ∧
      read foodReject z=foodCount ∧ 0 < read foodReject z) ∧
    longCount*(1-(C longD).run.control.failure) ≤ mean longD ∧
    |mean longD-mean longC| ≤ bill longD+bill longC ∧
    shortCount*(1-(C shortC).run.control.failure)-bill shortD ≤ mean shortC-mean shortD ∧
    mean foodAccept ≤ bill foodAccept ∧ foodCount*(1-(C foodReject).run.control.failure) ≤ mean foodReject ∧
    ((∑ a, (C a).run.control.failure)<1 → 0 < mu.real good) ∧
    ((C longD).run.control.failure<1 → 0 < mean longD) := by
  intro good read mean bill
  have h := CompletePracticeCounts.finite C hC hu mu hmu length label center radius phase output reference
    hcap hr hp hl hH hout before winner rivals initial next quiet calibrate
  rcases h with ⟨hm,hprob,hown,hact,hmean,hlower,hpair,hshort,_⟩
  have hlongmean : longCount*(1-(C longD).run.control.failure) ≤ mean longD := by
    simpa only [long_devalued] using hlower longD
  refine ⟨hm,hprob,hown,fun z hz ↦ ?_,hlongmean,?_,?_,?_,?_,?_,?_⟩
  · have eqs a : read a z=reference a := hact z hz a
    exact ⟨(eqs longC).trans long_control,(eqs longD).trans long_devalued,
      by rw [eqs longD,long_devalued];exact hlong,
      (eqs shortC).trans short_control,(eqs shortD).trans short_devalued,
      (eqs foodAccept).trans food_accept,(eqs foodReject).trans food_reject,
      by rw [eqs foodReject,food_reject];exact hfood⟩
  · simpa only [long_devalued,long_control,sub_self,sub_zero] using hpair longD longC
  · simpa only [short_control,short_devalued,zero_add] using hshort shortC shortD
  · have h := (abs_le.mp (hmean foodAccept)).2
    simpa only [food_accept,sub_zero] using h
  · simpa only [food_reject] using hlower foodReject
  · intro h;linarith
  · intro h
    exact (mul_pos hlong (by linarith)).trans_le hlongmean

end
end MindFormal.DevaluationCounts
