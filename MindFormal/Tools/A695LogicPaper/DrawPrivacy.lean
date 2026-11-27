import MindFormal.Tools.A695LogicPaper.DrawCoupling

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem conditional_fair_bit [IsFiniteMeasure μ]
    {past : MeasurableSpace Ω} {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) μ) (hm : @Measurable Ω ℝ mΩ inferInstance Z) (hv : v≠0)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) past μ)
    {A : Set Ω} (hA : MeasurableSet[past] A) (b : Bool) :
    μ.real (A ∩ {ω | decide (0<Z ω)=b})=(1/2)*μ.real A := by
  have ht := conditional_fair (mΩ := mΩ) hZ hv hi hA
  cases b with
  | false =>
    have he : A ∩ {ω | decide (0<Z ω)=false}=A \ {ω | 0<Z ω} := by
      ext ω
      by_cases h : 0<Z ω
      · simp [h]
      · simp only [mem_inter_iff,mem_ofPred_eq,mem_sdiff,h,decide_false,
          not_false_eq_true,eq_self,and_true]
    rw [he]
    have hs := measureReal_inter_add_sdiff (μ := μ) (s := A) (t := {ω | 0<Z ω})
      (measurableSet_lt measurable_const hm)
    linarith
  | true =>
    have he : {ω | decide (0<Z ω)=true}={ω | 0<Z ω} := by
      ext ω
      simp only [mem_ofPred_eq,decide_eq_true_eq]
    rwa [he]

def bitWordEvent (bits : ℕ → Ω → Bool) (word : ℕ → Bool) : ℕ → Set Ω
  | 0 => univ
  | k+1 => bitWordEvent bits word k ∩ {ω | bits k ω=word k}

theorem bit_word_known (f : Filtration ℝ≥0 mΩ) (bits : ℕ → Ω → Bool)
    (hbits : ∀ k : ℕ,Measurable[f ((k : ℝ≥0)+1)] (bits k))
    (word : ℕ → Bool) (k : ℕ) : MeasurableSet[f k] (bitWordEvent bits word k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have hc : ((k+1 : ℕ) : ℝ≥0)=(k : ℝ≥0)+1 := by push_cast; rfl
    rw [hc]
    exact ((f.mono (le_add_right le_rfl)) _ ih).inter
      ((measurableSet_singleton (word k)).preimage (hbits k))

/-- Fresh conditional bits give the full joint word law conditional on
the initial permitted information. This is stronger than fair marginals. -/
theorem conditional_word_probability (f : Filtration ℝ≥0 mΩ)
    (bits : ℕ → Ω → Bool) (hbits : ∀ k : ℕ,Measurable[f ((k : ℝ≥0)+1)] (bits k))
    (hf : ∀ (k : ℕ) (A : Set Ω),MeasurableSet[f k] A → ∀ b : Bool,
      μ.real (A ∩ {ω | bits k ω=b})=(1/2)*μ.real A)
    {B : Set Ω} (hB : MeasurableSet[f 0] B) (word : ℕ → Bool) (count : ℕ) :
    μ.real (B ∩ bitWordEvent bits word count)=(1/2 : ℝ)^count*μ.real B := by
  induction count with
  | zero => simp only [bitWordEvent,inter_univ,pow_zero,one_mul]
  | succ k ih =>
    have hBk : MeasurableSet[f k] B :=
      (f.mono (show (0 : ℝ≥0) ≤ k from bot_le)) _ hB
    have hh := hf k (B ∩ bitWordEvent bits word k)
      (hBk.inter (bit_word_known f bits hbits word k)) (word k)
    change μ.real (B ∩ (bitWordEvent bits word k ∩ {ω | bits k ω=word k}))=_
    rw [← inter_assoc,hh,ih,pow_succ]
    ring

end
end MindFormal.A695LogicPaper.PrivatePaper
