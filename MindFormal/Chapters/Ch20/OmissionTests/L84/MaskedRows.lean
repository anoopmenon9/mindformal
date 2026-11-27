import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskKernels
import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureDynamics

set_option linter.style.header false

/-! The full learned response to a common brief instruction. The continued
question masks this input in its activity pool, but the instruction's silent
receiver row and the cue's self row still learn under II. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set

def maskInstruction (B v t : ℝ) : ℝ := B * Real.exp (-v * t)

def maskSilentLink (m β a B v t : ℝ) : ℝ :=
  m * (1-β) * a * B * twoRateKernel v (exposureRate m β a) t

def maskSelfCoefficient (m β g a : ℝ) : ℝ :=
  m * (1-β) * a * exposureScale g a

def maskSelfExtra (m β g a B v t : ℝ) : ℝ :=
  maskSelfCoefficient m β g a * B * 
    (twoRateKernel (selfRate m β a) v t + 
      exposureRate m β a * maskTripleKernel (selfRate m β a) (exposureRate m β a) v t)

theorem maskInstruction_nonneg {B v t : ℝ} (hB : 0 ≤ B) :
    0 ≤ maskInstruction B v t := mul_nonneg hB (Real.exp_pos _).le

theorem maskSilentLink_zero (m β a B v : ℝ) : maskSilentLink m β a B v 0 = 0 := by
  simp [maskSilentLink,twoRateKernel_zero]

theorem maskSelfExtra_zero (m β g a B v : ℝ) : maskSelfExtra m β g a B v 0 = 0 := by
  simp [maskSelfExtra,twoRateKernel_zero,maskTripleKernel_zero]

theorem maskSilentLink_derivative {m β a B v : ℝ}
    (hvk : v ≠ exposureRate m β a) (t : ℝ) :
    HasDerivAt (maskSilentLink m β a B v)
      (m * (1-β) * a * maskInstruction B v t-
        exposureRate m β a * maskSilentLink m β a B v t) t := by
  convert (twoRateKernel_other_derivative hvk t).const_mul (m * (1-β) * a * B) using 1
  · rfl
  · dsimp only [maskSilentLink,maskInstruction]
    ring

/-- The extra self response includes the prediction of the newly learned
instruction row. Omitting its triple kernel would lose part of II. -/
theorem maskSelfExtra_derivative {m β g a B v : ℝ}
    (hAk : selfRate m β a ≠ exposureRate m β a)
    (hAv : selfRate m β a ≠ v) (hvk : v ≠ exposureRate m β a) (t : ℝ) :
    HasDerivAt (maskSelfExtra m β g a B v)
      (maskSelfCoefficient m β g a * 
          (maskInstruction B v t + a * maskSilentLink m β a B v t)-
        selfRate m β a * maskSelfExtra m β g a B v t) t := by
  convert ((twoRateKernel_derivative hAv t).add
    ((maskTripleKernel_derivative hAk hAv hvk t).const_mul
      (exposureRate m β a))).const_mul (maskSelfCoefficient m β g a * B) using 1
  · rfl
  · dsimp only [maskSelfExtra,maskSilentLink,maskInstruction,exposureRate]
    ring

theorem maskSilentLink_nonneg {m β a B v t : ℝ}
    (hm : 0 ≤ m) (hβ : β ≤ 1) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hvk : v ≠ exposureRate m β a) (ht : 0 ≤ t) :
    0 ≤ maskSilentLink m β a B v t := by
  exact mul_nonneg (by positivity) (twoRateKernel_integral_nonneg hvk ht)

theorem maskSilentLink_bound {m β a B v t : ℝ}
    (hm : 0 ≤ m) (hβ : β ≤ 1) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hk : 0 < exposureRate m β a) (hkv : exposureRate m β a < v) (ht : 0 ≤ t) :
    maskSilentLink m β a B v t ≤ m * (1-β) * a * B/(v-exposureRate m β a) := by
  unfold maskSilentLink
  exact (mul_le_mul_of_nonneg_left (twoRateKernel_upper hkv ht hk.le)
    (by positivity)).trans_eq (by ring)

theorem maskSelfExtra_nonneg {m β g a B v t : ℝ}
    (hm : 0 ≤ m) (hβ : β ≤ 1) (hg : 0 ≤ g) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hmass : a + g < 1) (hk : 0 ≤ exposureRate m β a)
    (hAk : selfRate m β a ≠ exposureRate m β a)
    (hAv : selfRate m β a ≠ v) (hkv : exposureRate m β a < v) (ht : 0 ≤ t) :
    0 ≤ maskSelfExtra m β g a B v t := by
  unfold maskSelfExtra maskSelfCoefficient exposureScale
  have hd : 0 < 1-a-g := by linarith
  have hK := twoRateKernel_integral_nonneg hAv ht
  have hT := maskTripleKernel_nonneg hAk hAv hkv ht
  positivity

/-- A common instruction with a small total input mass has a small
effect on the self row even if its peak input is large. Both receiver
decay and the silent instruction row are retained in the bound. -/
theorem maskSelfExtra_bound {m β g a B v t : ℝ}
    (hm : 0 ≤ m) (hβ : β ≤ 1) (hg : 0 ≤ g) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hmass : a + g < 1) (hk : 0 ≤ exposureRate m β a)
    (hA : 0 < selfRate m β a)
    (hAk : selfRate m β a ≠ exposureRate m β a)
    (hAv : selfRate m β a ≠ v) (hkv : exposureRate m β a < v) (ht : 0 ≤ t) :
    maskSelfExtra m β g a B v t ≤ maskSelfCoefficient m β g a * B * 
      (1/v + exposureRate m β a * (1/selfRate m β a/(v-exposureRate m β a))) := by
  have hv : 0 < v := lt_of_le_of_lt hk hkv
  have hd : 0 < 1-a-g := by linarith
  have hC : 0 ≤ maskSelfCoefficient m β g a * B := by
    dsimp [maskSelfCoefficient,exposureScale]
    positivity
  apply mul_le_mul_of_nonneg_left _ hC
  exact add_le_add (twoRateKernel_fast_bound hAv hA.le hv ht)
    (mul_le_mul_of_nonneg_left (maskTripleKernel_bound hAk hAv hA hk hkv ht) hk)

/-- The instruction receiver's zero activity does not turn its writer
off: its error term sees the common known input and its own prediction. -/
theorem instruction_writer_identity (m β a Q z : ℝ) :
    ((1-β) * a * (Q-z * a) + β * 0 * (a-z)) * m =
      m * (1-β) * a * Q-exposureRate m β a * z := by
  unfold exposureRate
  ring

theorem masked_self_writer_identity (m β a κ σ residue w W Q z : ℝ) :
    ((1-β) * a * (κ * (σ + w * a + Q + z * a)-W * a-residue * a-W * a) + β * a * (a-W)) * m =
      selfConstant m β a κ σ residue + selfCoupling m β a κ * w-
        selfRate m β a * W + m * (1-β) * a * κ * (Q + z * a) := by
  unfold selfConstant selfCoupling selfRate exposureRate
  ring

end
end MindFormal.OmissionTests.L84
