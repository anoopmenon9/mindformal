import MindFormal.Tools.A617Judgment.EpisodePath
set_option linter.style.header false

/-! The derivative of the actual zero-start episode convolutions, including
merely measurable switching inputs. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem expConv_ae_hasDerivAt {ν x₀ H : ℝ} {signal : ℝ → ℝ}
    (hT : IntervalIntegrable signal volume 0 H) :
    ∀ᵐ t, t ∈ uIcc 0 H → HasDerivAt (expConv ν x₀ signal)
      (ν*(signal t-expConv ν x₀ signal t)) t := by
  have hET : IntervalIntegrable (fun s ↦ Real.exp (ν*s)*signal s) volume 0 H :=
    hT.continuousOn_mul (by fun_prop)
  filter_upwards [hET.ae_hasDerivAt_integral] with t ht hmem
  have hI := ht hmem 0 left_mem_uIcc
  have hE : HasDerivAt (fun s ↦ Real.exp (-ν*s)) (Real.exp (-ν*t)*(-ν)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ν)).exp
  have hF := (hI.const_mul ν).const_add x₀
  have hd := hE.mul hF
  refine hd.congr_deriv ?_
  simp only [expConv]
  have he : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  linear_combination (ν*signal t)*he

variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem baseline_derivatives [Countable I] {ν rate A H : ℝ} (hH : 0 ≤ H)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) :
    (∀ᵐ t, t ∈ uIcc 0 H → ∀ i, HasDerivAt (baselineX ν A world i)
      (ν*(portSignal A world i t-baselineX ν A world i t)) t) ∧
    (∀ᵐ t, t ∈ uIcc 0 H → ∀ i, HasDerivAt (baselineR ν rate A world i)
      (rate*(baselineX ν A world i t-baselineR ν rate A world i t)) t) := by
  have hx (i : I) := expConv_ae_hasDerivAt (ν := ν) (x₀ := 0)
    (portSignal_integrable A world hm i 0 H)
  have hr (i : I) := expConv_ae_hasDerivAt (ν := rate) (x₀ := 0)
    (baselineX_integral (ν := ν) (A := A) hH world hm i).1.continuousOn.intervalIntegrable
  constructor
  · filter_upwards [ae_all_iff.mpr hx] with t ht hmem i
    exact ht i hmem
  · filter_upwards [ae_all_iff.mpr hr] with t ht hmem i
    exact ht i hmem

theorem baseline_polynomial_integral (p : Quadratic I) (s : I)
    {ν rate A a b H : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) :
    Quadratic.eval p s (fun i ↦ baselineX ν A world i b) (fun i ↦ baselineR ν rate A world i b)-
      Quadratic.eval p s (fun i ↦ baselineX ν A world i a) (fun i ↦ baselineR ν rate A world i a) =
        ∫ t in a..b, Quadratic.differential p s
          (fun i ↦ baselineX ν A world i t) (fun i ↦ baselineR ν rate A world i t)
          (fun i ↦ ν*(portSignal A world i t-baselineX ν A world i t))
          (fun i ↦ rate*(baselineX ν A world i t-baselineR ν rate A world i t)) := by
  have hH : 0 ≤ H := ha.trans (hab.trans hb)
  have hsub : uIcc a b ⊆ uIcc 0 H := by
    rw [uIcc_of_le hab,uIcc_of_le hH]
    exact Icc_subset_Icc ha hb
  have hd := baseline_derivatives (ν := ν) (rate := rate) (A := A) hH world hm
  apply Quadratic.eval_path_integral p s
    (baselineX ν A world) (baselineR ν rate A world)
    (fun i t ↦ ν*(portSignal A world i t-baselineX ν A world i t))
    (fun i t ↦ rate*(baselineX ν A world i t-baselineR ν rate A world i t))
    (fun i ↦ (baselineX_integral hH world hm i).1.mono hsub)
    (fun i ↦ (baselineR_integral hH world hm i).1.mono hsub)
  · filter_upwards [hd.1] with t ht hmem
    exact ht (hsub hmem)
  · filter_upwards [hd.2] with t ht hmem
    exact ht (hsub hmem)

end
end MindFormal.A617Judgment.Episodes
