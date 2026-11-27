import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

/-! The baseline starts at zero and filters the actual episode path. All
bounds are derived from its two exponential convolutions. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory
variable {I : Type*}

def portSignal (A : ℝ) (world : ℝ → I) (i : I) (t : ℝ) : ℝ := by
  classical
  exact if world t = i then A else 0

def baselineX (ν A : ℝ) (world : ℝ → I) (i : I) : ℝ → ℝ :=
  expConv ν 0 (portSignal A world i)

def baselineR (ν rate A : ℝ) (world : ℝ → I) (i : I) : ℝ → ℝ :=
  expConv rate 0 (baselineX ν A world i)

theorem portSignal_integrable (A : ℝ) (world : ℝ → I)
    (hm : ∀ i, MeasurableSet {t | world t = i}) (i : I) (a b : ℝ) :
    IntervalIntegrable (portSignal A world i) volume a b := by
  classical
  have he : portSignal A world i = {t | world t = i}.indicator (fun _ : ℝ ↦ A) := by
    funext t
    by_cases h : world t = i <;> simp [portSignal,Set.indicator,h]
  rw [he]
  have hh : IntervalIntegrable ({t | world t = i}.indicator (fun _ : ℝ ↦ A)) volume a b :=
    ⟨intervalIntegrable_const.1.indicator (hm i),
      intervalIntegrable_const.2.indicator (hm i)⟩
  exact hh

theorem baselineX_zero (ν A : ℝ) (world : ℝ → I) (i : I) :
    baselineX ν A world i 0 = 0 := expConv_zero _ _ _

theorem baselineR_zero (ν rate A : ℝ) (world : ℝ → I) (i : I) :
    baselineR ν rate A world i 0 = 0 := expConv_zero _ _ _

theorem baselineX_integral {ν A H : ℝ} (hH : 0 ≤ H) (world : ℝ → I)
    (hm : ∀ i, MeasurableSet {t | world t = i}) (i : I) :
    AbsolutelyContinuousOnInterval (baselineX ν A world i) 0 H ∧
    ∀ a t, 0 ≤ a → a ≤ t → t ≤ H →
      baselineX ν A world i t-baselineX ν A world i a =
        ∫ s in a..t, ν*(portSignal A world i s-baselineX ν A world i s) :=
  expConv_integral hH (portSignal_integrable A world hm i 0 H)

theorem baselineR_integral {ν rate A H : ℝ} (hH : 0 ≤ H) (world : ℝ → I)
    (hm : ∀ i, MeasurableSet {t | world t = i}) (i : I) :
    AbsolutelyContinuousOnInterval (baselineR ν rate A world i) 0 H ∧
    ∀ a t, 0 ≤ a → a ≤ t → t ≤ H →
      baselineR ν rate A world i t-baselineR ν rate A world i a =
        ∫ s in a..t, rate*(baselineX ν A world i s-baselineR ν rate A world i s) :=
  expConv_integral hH (baselineX_integral hH world hm i).1.continuousOn.intervalIntegrable

theorem baselineX_bounds {ν A t : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i}) (i : I) :
    0 ≤ baselineX ν A world i t ∧ baselineX ν A world i t ≤ A := by
  have hh := expConv_bounds hν ht (by norm_num : (0 : ℝ) ≤ 0)
    (portSignal_integrable A world hm i 0 t)
    (fun s _ ↦ by dsimp [portSignal]; split_ifs <;> positivity)
    (M := A) (fun s _ ↦ by dsimp [portSignal]; split_ifs <;> order)
  simpa only [baselineX,baselineR,max_eq_right hA] using hh

theorem baselineR_bounds {ν rate A t : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (world : ℝ → I)
    (hm : ∀ i, MeasurableSet {t | world t = i}) (i : I) :
    0 ≤ baselineR ν rate A world i t ∧ baselineR ν rate A world i t ≤ A := by
  have hh := expConv_bounds hrate ht (by norm_num : (0 : ℝ) ≤ 0)
    (baselineX_integral ht world hm i).1.continuousOn.intervalIntegrable
    (fun s hs ↦ (baselineX_bounds hν hA hs.1 world hm i).1)
    (M := A) (fun s hs ↦ (baselineX_bounds hν hA hs.1 world hm i).2)
  simpa only [baselineX,baselineR,max_eq_right hA] using hh

end
end MindFormal.A617Judgment.Episodes
