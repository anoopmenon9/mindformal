import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureRows
import MindFormal.Chapters.Ch20.OmissionTests.L84.TailIntegrals

set_option linter.style.header false

/-! The particular exponential responses needed by a common decaying
instruction in the omission pair. No solver or noise framework is added. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory

theorem twoRateKernel_symm (A k t : ℝ) : twoRateKernel A k t = twoRateKernel k A t := by
  by_cases he : A = k
  · subst A
    simp [twoRateKernel]
  · unfold twoRateKernel
    field_simp [sub_ne_zero.mpr he, sub_ne_zero.mpr (Ne.symm he)]
    ring

/-- The same closed form is the response to the other exponential.
This derivative is used for the initially silent instruction row. -/
theorem twoRateKernel_other_derivative {A k : ℝ} (hAk : A ≠ k) (t : ℝ) :
    HasDerivAt (twoRateKernel A k)
      (Real.exp (-A*t)-k*twoRateKernel A k t) t := by
  have h := twoRateKernel_derivative hAk t
  convert h using 1
  unfold twoRateKernel
  field_simp [sub_ne_zero.mpr hAk]
  ring

/-- Its integral formula retains both decay rates, which permits a
short instruction's full write cost to be charged by its total duration. -/
theorem twoRateKernel_integral {A k : ℝ} (hAk : A ≠ k) (t : ℝ) :
    twoRateKernel A k t =
      ∫ u in (0:ℝ)..t, Real.exp (-A*(t-u))*Real.exp (-k*u) := by
  have hd (u : ℝ) : HasDerivAt
      (fun v : ℝ ↦ Real.exp (-A*(t-v))*Real.exp (-k*v)/(A-k))
      (Real.exp (-A*(t-u))*Real.exp (-k*u)) u := by
    have h1 := ((((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-A)).exp)
    have h2 := (((hasDerivAt_id u).const_mul (-k)).exp)
    convert (h1.mul h2).div_const (A-k) using 1
    · ext v
      dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    · dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      field_simp [sub_ne_zero.mpr hAk]
      ring
  have hc : Continuous (fun u : ℝ ↦ Real.exp (-A*(t-u))*Real.exp (-k*u)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u (_ : u ∈ uIcc (0:ℝ) t) ↦ hd u) (hc.intervalIntegrable 0 t)
  simpa [twoRateKernel,sub_div] using hi.symm

theorem twoRateKernel_integral_nonneg {A k t : ℝ} (hAk : A ≠ k) (ht : 0 ≤ t) :
    0 ≤ twoRateKernel A k t := by
  rw [twoRateKernel_integral hAk]
  exact intervalIntegral.integral_nonneg ht (fun u _ ↦ by positivity)

/-- Faster input decay gives a smaller response at every nonnegative
time. The receiver rate is kept fixed, with no limiting approximation. -/
theorem twoRateKernel_rate_mono {A k v t : ℝ}
    (hAk : A ≠ k) (hAv : A ≠ v) (hkv : k ≤ v) (ht : 0 ≤ t) :
    twoRateKernel A v t ≤ twoRateKernel A k t := by
  rw [twoRateKernel_integral hAk,twoRateKernel_integral hAv]
  apply intervalIntegral.integral_mono_on ht
    ((by fun_prop : Continuous (fun u : ℝ ↦
      Real.exp (-A*(t-u))*Real.exp (-v*u))).intervalIntegrable 0 t)
    ((by fun_prop : Continuous (fun u : ℝ ↦
      Real.exp (-A*(t-u))*Real.exp (-k*u))).intervalIntegrable 0 t)
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith [hu.1]

theorem past_decay_integral {v t : ℝ} (hv : 0 < v) :
    (∫ u in (0:ℝ)..t, Real.exp (-v*u)) = (1-Real.exp (-v*t))/v := by
  have hi := exp_decay_integral v 0 t
  have he := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ Real.exp (-v*u)) (a := 0) (b := t) t
  simp only [sub_self,sub_zero] at he hi
  rw [he] at hi
  exact (eq_div_iff hv.ne').mpr (by nlinarith)

/-- A response to a fast exponential is bounded by its entire input
mass. The receiver's own positive decay can only lower that mass. -/
theorem twoRateKernel_fast_bound {A v t : ℝ}
    (hAv : A ≠ v) (hA : 0 ≤ A) (hv : 0 < v) (ht : 0 ≤ t) :
    twoRateKernel A v t ≤ 1/v := by
  rw [twoRateKernel_integral hAv]
  have hm : (∫ u in (0:ℝ)..t, Real.exp (-A*(t-u))*Real.exp (-v*u)) ≤
      ∫ u in (0:ℝ)..t, Real.exp (-v*u) := by
    apply intervalIntegral.integral_mono_on ht
      ((by fun_prop : Continuous (fun u : ℝ ↦
        Real.exp (-A*(t-u))*Real.exp (-v*u))).intervalIntegrable 0 t)
      ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-v*u))).intervalIntegrable 0 t)
    intro u hu
    have he : Real.exp (-A*(t-u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
    simpa using mul_le_mul_of_nonneg_right he (Real.exp_pos (-v*u)).le
  rw [past_decay_integral hv] at hm
  exact hm.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-v*t)]) hv.le)

def maskTripleKernel (A k v t : ℝ) : ℝ :=
  (twoRateKernel A k t-twoRateKernel A v t)/(v-k)

theorem maskTripleKernel_zero (A k v : ℝ) : maskTripleKernel A k v 0 = 0 := by
  simp [maskTripleKernel,twoRateKernel_zero]

theorem maskTripleKernel_derivative {A k v : ℝ}
    (hAk : A ≠ k) (hAv : A ≠ v) (hvk : v ≠ k) (t : ℝ) :
    HasDerivAt (maskTripleKernel A k v)
      (twoRateKernel v k t-A*maskTripleKernel A k v t) t := by
  convert ((twoRateKernel_derivative hAk t).sub
    (twoRateKernel_derivative hAv t)).div_const (v-k) using 1
  · rfl
  · unfold maskTripleKernel twoRateKernel
    field_simp [sub_ne_zero.mpr hAk,sub_ne_zero.mpr hAv,sub_ne_zero.mpr hvk]
    ring

theorem maskTripleKernel_nonneg {A k v t : ℝ}
    (hAk : A ≠ k) (hAv : A ≠ v) (hkv : k < v) (ht : 0 ≤ t) :
    0 ≤ maskTripleKernel A k v t := by
  exact div_nonneg (sub_nonneg.mpr (twoRateKernel_rate_mono hAk hAv hkv.le ht))
    (sub_pos.mpr hkv).le

theorem maskTripleKernel_bound {A k v t : ℝ}
    (hAk : A ≠ k) (hAv : A ≠ v) (hA : 0 < A) (hk : 0 ≤ k)
    (hkv : k < v) (ht : 0 ≤ t) :
    maskTripleKernel A k v t ≤ 1/A/(v-k) := by
  have hK : twoRateKernel A k t ≤ 1/A := by
    rw [twoRateKernel_symm]
    exact twoRateKernel_fast_bound hAk.symm hk hA ht
  have hn := twoRateKernel_integral_nonneg hAv ht
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hkv).le
  linarith

end
end MindFormal.OmissionTests.L84
