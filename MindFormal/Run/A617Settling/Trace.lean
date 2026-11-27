import MindFormal.Run.A617Judgment.SupportTraceFrom
set_option linter.style.header false

/-! The original D4 trace on an excited activity block. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem unit_convolution_const (t : ℝ) :
    expConv 1 0 (fun _ ↦ (1 : ℝ)) t = 1 - Real.exp (-t) := by
  rw [expConv_eq]
  simpa only [mul_zero, zero_add, one_mul, mul_one, neg_one_mul] using
    expKernel_integral (by norm_num : (0 : ℝ) < 1) t

/-- A block with activity at least one gives the exact D4 lower bound
from its actual nonnegative entering trace. No trace reset is performed. -/
theorem trace_block_lower (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (hrate : G.data.rate l = 1) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hx : ∀ u ∈ Icc a (a + t), 1 ≤ mindActivity (G.state u) i) :
    1 - Real.exp (-t) ≤ mindTrace (G.state (a + t)) i l := by
  rw [A617Judgment.native_trace_convolution_from G i l ha ht, hrate]
  rw [← unit_convolution_const t]
  have hi : IntervalIntegrable (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)
      volume 0 t := (by unfold mindActivity; fun_prop : Continuous
        (fun s : ℝ ↦ mindActivity (G.state (a + s)) i)).intervalIntegrable _ _
  apply expConv_mono (by norm_num : (0 : ℝ) < 1) ht
    ((G.realPath a).property.2 i l) intervalIntegrable_const hi
  intro u hu
  exact hx (a + u) ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- Once the original activity stays above one from block time one to
four, every time in [2,4] has trace at least 1-exp(-1). -/
theorem trace_excitation (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (hrate : G.data.rate l = 1) {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ u ∈ Icc (a + 1) (a + 4), 1 ≤ mindActivity (G.state u) i)
    {t : ℝ} (ht : t ∈ Icc 2 4) :
    1 - Real.exp (-1) ≤ mindTrace (G.state (a + t)) i l := by
  have h := trace_block_lower G i l hrate (a := a + 1) (t := t - 1)
    (by linarith) (by linarith only [ht.1]) (by
      intro u hu
      apply hx u
      constructor
      · exact hu.1
      · linarith only [hu.2, ht.2])
  have he : Real.exp (-(t - 1)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith only [ht.1])
  have heq : a + 1 + (t - 1) = a + t := by ring
  rw [heq] at h
  linarith

end
end MindFormal.A617Settling
