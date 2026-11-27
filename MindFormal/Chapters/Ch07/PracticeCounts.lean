import MindFormal.Chapters.Ch07.SavingsTransfer
import MindFormal.Chapters.Ch07.NativePractice
import MindFormal.Chapters.Ch08.MarkerOccupation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Separate finite native count/read certificates for LI3 and LI4.
The same fixed code is applied to each actual and predicted native vector. -/
namespace MindFormal.PracticeCounts
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
  {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def vector (C : StateLearning Ω N n T Λ J) (K : ℕ) (z : Ω) (q : Fin K) :=
  (C.run.record q.val z).2

theorem vector_measurable (C : StateLearning Ω N n T Λ J) (K : ℕ) : Measurable (vector C K) := by
  apply Measurable.of_eval
  intro q
  exact measurable_snd.comp (learningRun_record_measurable C.run q.val)

theorem bounded_mean (mu : Measure Ω) [IsProbabilityMeasure mu] (good : Set Ω)
    (hm : MeasurableSet good) (f : Ω → ℝ) (hf : Measurable f) {cap r eps : ℝ}
    (hcap : 0 < cap) (range : ∀ z, f z ∈ Icc 0 cap) (rrange : r ∈ Icc 0 cap)
    (failure : mu.real goodᶜ ≤ eps) (distance : ∀ z ∈ good, f z=r) :
    |(∫ z, f z ∂mu)-r| ≤ cap*eps := by
  have hint : Integrable f mu := (integrable_const cap).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (range z).1]; exact (range z).2)
  have hd := MarkerOccupation.mean_error mu good hm (fun z ↦ f z/cap) (fun _ ↦ r/cap)
    (hint.div_const cap) (integrable_const _) (fun z ↦ ⟨div_nonneg (range z).1 hcap.le,
      (div_le_one hcap).mpr (range z).2⟩)
    (fun _ ↦ ⟨div_nonneg rrange.1 hcap.le,(div_le_one hcap).mpr rrange.2⟩) le_rfl failure
    (fun z hz ↦ by rw [distance z hz];simp)
  rw [integral_div,integral_const,probReal_univ,one_smul,zero_add,← sub_div,
    abs_div,abs_of_pos hcap,div_le_iff₀ hcap] at hd
  simpa [mul_comm] using hd

theorem bounded_lower (mu : Measure Ω) [IsProbabilityMeasure mu] (good : Set Ω)
    (hm : MeasurableSet good) (f : Ω → ℝ) (hf : Measurable f) {cap r eps : ℝ}
    (range : ∀ z, f z ∈ Icc 0 cap) (hr : 0 ≤ r)
    (failure : mu.real goodᶜ ≤ eps) (distance : ∀ z ∈ good, f z=r) :
    r*(1-eps) ≤ ∫ z, f z ∂mu := by
  have hint : Integrable f mu := (integrable_const cap).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (range z).1]; exact (range z).2)
  have hc := probReal_add_probReal_compl (μ := mu) hm
  have hg : 1-eps ≤ mu.real good := by linarith
  have hi := integral_mono ((integrable_const r).indicator hm) hint (fun z ↦ by
    by_cases hz : z ∈ good
    · simp only [Set.indicator_of_mem hz];rw [distance z hz]
    · simpa only [Set.indicator_of_notMem hz] using (range z).1)
  rw [integral_indicator_const r hm] at hi
  change mu.real good*r ≤ _ at hi
  nlinarith

/-- The denominator is paid separately; a count ratio is read only on the
positive-denominator event or from means with this positive lower bound. -/
theorem ratio {num den numbar denbar en ed : ℝ} (hden : 0 < denbar)
    (hsmall : ed < denbar)
    (hnumbar : 0 ≤ numbar) (hnum : |num-numbar| ≤ en) (hdenerr : |den-denbar| ≤ ed) :
    0 < den ∧ |(1-num/den)-(1-numbar/denbar)| ≤
      en/(denbar-ed)+numbar*ed/(denbar*(denbar-ed)) :=
  SavingsRead.ratio_error hden hsmall hnumbar hdenerr hnum

theorem finite (C : A → StateLearning Ω N n T Λ J)
    (hC : ∀ a, (C a).Contained) (hu : ∀ a, (C a).control.εu=0)
    (mu : Measure Ω) [IsProbabilityMeasure mu] (hmu : ∀ a, (C a).run.data.μ=mu)
    {K : ℕ} (label : A → Ω → Fin K → Fin N) (center : A → Ω → Fin K → ℝ)
    (radius phase : A → Fin K → ℝ)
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
    (code : A → (Fin K → Fin N ⊕ Unit) → ℝ) (hcode : ∀ a, Measurable (code a)) (cap reference : A → ℝ)
    (hcap : ∀ a, 0 < cap a) (range : ∀ a v, code a v ∈ Icc 0 (cap a))
    (calibrate : ∀ a z, code a (fun q ↦ Sum.inl (label a z q))=reference a) :
    let good := ⋂ a, (C a).run.good
    let read := fun a z ↦ code a (vector (C a) K z)
    MeasurableSet good ∧ 1-(∑ a, (C a).run.control.failure) ≤ mu.real good ∧
    (∀ a, ∀ᵐ z ∂mu, z ∈ (C a).run.good → (C a).experiment.OnOwnNoise z (C a).horizon) ∧
    (∀ z ∈ good, ∀ a, read a z=reference a) ∧
    (∀ a, |(∫ z, read a z ∂mu)-reference a| ≤ cap a*(C a).run.control.failure) ∧
    (∀ a b, |((∫ z, read a z ∂mu)-(∫ z, read b z ∂mu))-(reference a-reference b)| ≤
      cap a*(C a).run.control.failure+cap b*(C b).run.control.failure) ∧
    (∀ a, reference a*(1-(C a).run.control.failure) ≤ ∫ z, read a z ∂mu) ∧
    (∀ a b, reference a*(1-(C a).run.control.failure)-
      (reference b+cap b*(C b).run.control.failure) ≤
        (∫ z, read a z ∂mu)-(∫ z, read b z ∂mu)) := by
  intro good read
  have cert a := PracticeSequence.records (C a) (hC a) (hu a) (label a) (center a)
    (radius a) (phase a) (hr a) (hp a) (hl a) (hH a) (hout a)
    (before a) (winner a) (rivals a) (initial a) (next a)
  have joint := SavingsRead.joint mu (fun a ↦ (C a).run.good) (fun a ↦ (cert a).1)
    (fun a ↦ (C a).run.control.failure) (fun a ↦ by simpa only [hmu a] using (cert a).2.1)
  have exact_read a z (hz : z ∈ (C a).run.good) : read a z=reference a := by
    have hv : vector (C a) K z=fun q ↦ Sum.inl (label a z q) :=
      funext fun q ↦ ((cert a).2.2.2 z hz q).1
    change code a (vector (C a) K z)=reference a
    rw [hv,calibrate]
  have mean a : |(∫ z, read a z ∂mu)-reference a| ≤ cap a*(C a).run.control.failure := by
    have hm : Measurable (read a) := (hcode a).comp (vector_measurable (C a) K)
    have rr : reference a ∈ Icc 0 (cap a) := by
      obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure mu
      rw [← calibrate a z]; exact range a _
    exact bounded_mean mu _ (cert a).1 (read a) hm (hcap a) (fun z ↦ range a _)
      rr (by simpa only [hmu a] using (learningRun_good_spec (C a).run).2.2) (exact_read a)
  have lower a : reference a*(1-(C a).run.control.failure) ≤ ∫ z, read a z ∂mu := by
    have rr : 0 ≤ reference a := by
      obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure mu
      rw [← calibrate a z];exact (range a _).1
    exact bounded_lower mu _ (cert a).1 (read a) ((hcode a).comp (vector_measurable (C a) K))
      (fun z ↦ range a _) rr
      (by simpa only [hmu a] using (learningRun_good_spec (C a).run).2.2) (exact_read a)
  refine ⟨joint.1,joint.2,fun a ↦ ?_,fun z hz a ↦ exact_read a z (mem_iInter.mp hz a),mean,?_,lower,?_⟩
  · simpa only [hmu a] using (cert a).2.2.1
  · intro a b
    rw [show ((∫ z, read a z ∂mu)-(∫ z, read b z ∂mu))-(reference a-reference b)=
      ((∫ z, read a z ∂mu)-reference a)-((∫ z, read b z ∂mu)-reference b) by ring]
    exact (abs_sub _ _).trans (add_le_add (mean a) (mean b))
  · intro a b
    have hb := (abs_le.mp (mean b)).2
    linarith [lower a]

end
end MindFormal.PracticeCounts
