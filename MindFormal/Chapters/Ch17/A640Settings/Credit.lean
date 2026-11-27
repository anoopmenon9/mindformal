import MindFormal.Run.A640Settings.Credit
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open MeasureTheory Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- MS1.1 for complete coupled runs. The second integral includes every
changed presence, forecast, pulse and causal return. Both original value
innovations remain, including when their Brownian sources are coupled. -/
@[clause "19.64" 2]
theorem result_19_64_2_L646 (hi lo : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin n) (a : T) {t : ℝ} (ht : 0 ≤ t)
    (hstart : hi.state 0 = lo.state 0) (hηhi : 0 < hi.data.η b)
    (hηlo : 0 < lo.data.η b) :
    mindValue (hi.state t) i b a-mindValue (lo.state t) i b a =
      (hi.data.η b-lo.data.η b)*(∫ s in (0:ℝ)..t, credit lo i b a s) +
      hi.data.η b*(∫ s in (0:ℝ)..t, credit hi i b a s-credit lo i b a s) +
      (hi.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))-
        lo.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))) ∧
    ∀ J dJ bv : ℝ, lo.data.η b ≤ hi.data.η b →
      J ≤ (∫ s in (0:ℝ)..t, credit lo i b a s) →
      |∫ s in (0:ℝ)..t, credit hi i b a s-credit lo i b a s| ≤ dJ →
      |hi.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))-
        lo.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ bv →
      (hi.data.η b-lo.data.η b)*J-hi.data.η b*dJ-bv ≤
        mindValue (hi.state t) i b a-mindValue (lo.state t) i b a := by
  have he := paired_credit hi lo i b a ht hstart hηhi.ne' hηlo.ne'
  refine ⟨he, ?_⟩
  intro J dJ bv hr hJ hd hb
  rw [he]
  have hd' := (abs_le.mp hd).1
  have hb' := (abs_le.mp hb).1
  have h1 := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hr)
  have h2 := mul_le_mul_of_nonneg_left hd' hηhi.le
  linarith

end
end MindFormal.A640Settings
