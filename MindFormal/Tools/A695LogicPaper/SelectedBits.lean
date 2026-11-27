import MindFormal.Tools.A695LogicPaper.DrawPrivacy
import MindFormal.Tools.A695LogicPaper.MaskedArithmetic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

/-- Deterministic draw times may contain all the ordinary scan work between
successive inputs. The previous bit is known strictly before the next draw. -/
theorem selected_word_known (f : Filtration ℝ≥0 mΩ) (time : ℕ → ℕ)
    (hnext : ∀ k,time k+1≤time (k+1)) (bits : ℕ → Ω → Bool)
    (hbits : ∀ k,Measurable[f ((time k : ℝ≥0)+1)] (bits k))
    (word : ℕ → Bool) (k : ℕ) :
    MeasurableSet[f (time k)] (bitWordEvent bits word k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have hh : (time k : ℝ≥0)+1≤time (k+1) := by exact_mod_cast hnext k
    have hl : (time k : ℝ≥0)≤time (k+1) := by linarith
    exact ((f.mono hl) _ ih).inter
      ((f.mono hh) _ ((measurableSet_singleton (word k)).preimage (hbits k)))

/-- The entire input word, rather than just its one-bit marginals, has the
fair distribution conditional on the permitted information. Ordinary tape
searches change the deterministic sampling times and not this distribution. -/
theorem selected_word_probability (f : Filtration ℝ≥0 mΩ) (time : ℕ → ℕ)
    (hnext : ∀ k,time k+1≤time (k+1)) (bits : ℕ → Ω → Bool)
    (hbits : ∀ k,Measurable[f ((time k : ℝ≥0)+1)] (bits k))
    (hf : ∀ (k : ℕ) (A : Set Ω),MeasurableSet[f (time k)] A → ∀ b : Bool,
      μ.real (A ∩ {ω | bits k ω=b})=(1/2)*μ.real A)
    {B : Set Ω} (hB : MeasurableSet[f (time 0)] B) (word : ℕ → Bool) (count : ℕ) :
    μ.real (B ∩ bitWordEvent bits word count)=(1/2 : ℝ)^count*μ.real B := by
  have hm : Monotone time := monotone_nat_of_le_succ (fun k ↦ by have hh := hnext k; omega)
  induction count with
  | zero => simp only [bitWordEvent,inter_univ,pow_zero,one_mul]
  | succ k ih =>
    have hBk : MeasurableSet[f (time k)] B :=
      (f.mono (show (time 0 : ℝ≥0)≤time k by exact_mod_cast hm (Nat.zero_le k))) _ hB
    have hh := hf k (B ∩ bitWordEvent bits word k)
      (hBk.inter (selected_word_known f time hnext bits hbits word k)) (word k)
    change μ.real (B ∩ (bitWordEvent bits word k ∩ {ω | bits k ω=word k}))=_
    rw [← inter_assoc,hh,ih,pow_succ]
    ring

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open scoped BigOperators

def digitEquiv : Bool ≃ Fin 2 where
  toFun b := ⟨b.toNat,by cases b <;> decide⟩
  invFun i := decide (i=1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def binaryEquiv (width : ℕ) : (Fin width → Bool) ≃ Fin (2^width) :=
  (Equiv.piCongrRight fun _ : Fin width ↦ digitEquiv).trans finFunctionFinEquiv

/-- The number represented by the little-endian digits is the same number
used by the explicit finite-digit equivalence. The latter is used only to
count inputs; the program computes the former. -/
theorem binaryEquiv_value (width : ℕ) (w : Fin width → Bool) :
    (binaryEquiv width w).val=BooleanArithmetic.wordValue w := by
  rw [BooleanArithmetic.wordValue_sum]
  change (∑ i : Fin width,(digitEquiv (w i)).val*2^i.val)=_
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

end
end MindFormal.A695LogicPaper.SecurityProgram
