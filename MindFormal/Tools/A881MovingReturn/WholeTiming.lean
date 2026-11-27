import MindFormal.Tools.A881MovingReturn.FadingConvolution
import MindFormal.Tools.PairedReflection
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set

def bandDuration (ν a α ε : ℝ) : ℝ :=
  Real.log ((a - α + ε) / (a - α - ε)) / ν

/-- The finite band has a positive exact duration and a continuous
activity path. Its upper edge is reached for the first time at that
duration, rather than by a jump at the binary awareness read. -/
theorem cross_band {ν a α ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (ha : α + ε < a) :
    0 < bandDuration ν a α ε ∧
    Continuous (expConv ν (α - ε) (fun _ => a)) ∧
    expConv ν (α - ε) (fun _ => a) 0 = α - ε ∧
    expConv ν (α - ε) (fun _ => a) (bandDuration ν a α ε) = α + ε ∧
    ∀ t ∈ Ico 0 (bandDuration ν a α ε),
      α - ε ≤ expConv ν (α - ε) (fun _ => a) t ∧
        expConv ν (α - ε) (fun _ => a) t < α + ε := by
  have hd : 0 < a - α - ε := by linarith
  have hn : 0 < a - α + ε := by linarith
  have hr : 1 < (a - α + ε) / (a - α - ε) :=
    (lt_div_iff₀ hd).mpr (by linarith)
  have hB : 0 < bandDuration ν a α ε :=
    div_pos (Real.log_pos hr) hν
  have he : Real.exp (-ν * bandDuration ν a α ε) =
      (a - α - ε) / (a - α + ε) := by
    have hm : -ν * bandDuration ν a α ε =
        -Real.log ((a - α + ε) / (a - α - ε)) := by
      unfold bandDuration
      field_simp
    rw [hm, Real.exp_neg, Real.exp_log (div_pos hn hd)]
    field_simp
  have hval : expConv ν (α - ε) (fun _ => a) (bandDuration ν a α ε) = α + ε := by
    rw [constant_convolution hν, he]
    field_simp
    ring
  refine ⟨hB, continuous_iff_continuousAt.mpr (fun t =>
    (expConv_hasDerivAt_continuous continuous_const ν (α - ε) t).continuousAt),
    expConv_zero _ _ _, hval, ?_⟩
  intro t ht
  have hel : Real.exp (-ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have heB : Real.exp (-ν * bandDuration ν a α ε) < Real.exp (-ν * t) :=
    Real.exp_lt_exp.mpr (by nlinarith [ht.2])
  rw [he] at heB
  rw [constant_convolution hν]
  have hm := mul_lt_mul_of_pos_left heB hn
  have hc : (a - α + ε) * ((a - α - ε) / (a - α + ε)) = a - α - ε := by
    field_simp
  rw [hc] at hm
  constructor
  · nlinarith
  · nlinarith

/-- Maximum arrival is simultaneous only under the printed individual
retention condition. The extrema and their spread are constructed from
the actual finite arrival family. -/
theorem joint_retention {I : Type*} (S : Finset I)
    (hS : S.Nonempty) (τ : I → ℝ) (x : ℝ → I → ℝ) {α H resolution : ℝ}
    (hτ : ∀ i ∈ S, 0 ≤ τ i ∧ τ i ≤ H)
    (hkeep : ∀ i ∈ S, ∀ t ∈ Icc (τ i) H, α ≤ x t i)
    (hspread : ∀ i ∈ S, ∀ j ∈ S, τ i - τ j ≤ resolution) :
    ∃ last ∈ S, ∃ first ∈ S,
      (∀ i ∈ S, τ first ≤ τ i ∧ τ i ≤ τ last) ∧
      τ last - τ first ≤ resolution ∧
      (∀ i ∈ S, α ≤ x (τ last) i) := by
  classical
  obtain ⟨last, hl, hmax⟩ := Finset.exists_max_image S τ hS
  obtain ⟨first, hf, hmin⟩ := Finset.exists_min_image S τ hS
  exact ⟨last, hl, first, hf, fun i hi => ⟨hmin i hi, hmax i hi⟩,
    hspread last hl first hf, fun i hi =>
      hkeep i hi (τ last) ⟨hmax i hi, (hτ last hl).2⟩⟩

end
end MindFormal.A881MovingReturn
