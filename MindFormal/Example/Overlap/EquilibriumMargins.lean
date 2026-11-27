import MindFormal.Example.Overlap.Equilibria
import MindFormal.Example.Overlap.TestCalendar
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The equilibrium table implies strict scalar read margins after a
1e-5 finite-time error. Finite-time convergence is a separate obligation. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def equilibriumPool (A k : ℝ) (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (hk : k ∈ Icc (0 : ℝ) 2) : ℝ :=
  Classical.choose (equilibrium_pool_exists_unique hA hk)

theorem equilibrium_pool_spec (A k : ℝ) (hA : A ∈ Icc (19/20 : ℝ) (107/100))
    (hk : k ∈ Icc (0 : ℝ) 2) :
    equilibriumPool A k hA hk ∈ Icc (7/2 : ℝ) (43/10) ∧
      poolEquation A k (equilibriumPool A k hA hk) = 0 :=
  (Classical.choose_spec (equilibrium_pool_exists_unique hA hk)).1

def equilibriumTarget (A P : ℝ) : ℝ := A/P-3/50

theorem equilibrium_pass {i : Fin 4} {k : Fin 3} (h : k.val < i.val)
    {P : ℝ} (hP : P ∈ Icc (7/2 : ℝ) (43/10))
    (hF : poolEquation (testAmplitude i) k.val P = 0) :
    191/1000 < equilibriumTarget (testAmplitude i) P := by
  have hm := (pool_equation_strictMono (amplitude_bounds i) (by positivity : (0 : ℝ) ≤ k.val)).monotoneOn
  have ht := (threshold_pool_bounds i).1
  have hf := pass_table i k h
  have hp : P < testAmplitude i/(251/1000) := by
    by_contra hn
    have hh := hm ht hP (le_of_not_gt hn)
    linarith
  have hmult := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 251/1000)).mp hp
  have hdiv : 251/1000 < testAmplitude i/P :=
    (lt_div_iff₀ (by linarith [hP.1] : 0 < P)).mpr (by nlinarith)
  unfold equilibriumTarget
  linarith

theorem equilibrium_fail {i : Fin 4} {k : Fin 3} (h : i.val ≤ k.val)
    {P : ℝ} (hP : P ∈ Icc (7/2 : ℝ) (43/10))
    (hF : poolEquation (testAmplitude i) k.val P = 0) :
    equilibriumTarget (testAmplitude i) P < 189/1000 := by
  have hm := (pool_equation_strictMono (amplitude_bounds i) (by positivity : (0 : ℝ) ≤ k.val)).monotoneOn
  have ht := (threshold_pool_bounds i).2
  have hf := fail_table i k h
  have hp : testAmplitude i/(249/1000) < P := by
    by_contra hn
    have hh := hm hP ht (le_of_not_gt hn)
    linarith
  have hmult := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 249/1000)).mp hp
  have hdiv : testAmplitude i/P < 249/1000 :=
    (div_lt_iff₀ (by linarith [hP.1] : 0 < P)).mpr (by nlinarith)
  unfold equilibriumTarget
  linarith

theorem equilibrium_pools_ordered {A k l P Q : ℝ}
    (hA : A ∈ Icc (19/20 : ℝ) (107/100)) (hk : 0 ≤ k) (hkl : k < l)
    (hP : P ∈ Icc (7/2 : ℝ) (43/10)) (hQ : Q ∈ Icc (7/2 : ℝ) (43/10))
    (hFP : poolEquation A k P = 0) (hFQ : poolEquation A l Q = 0) : P < Q := by
  have hs : 0 < sharedActivity A P :=
    div_pos (shared_numerator_positive hA hP) (by linarith [hP.1])
  have hf : poolEquation A l P < 0 := by
    unfold poolEquation at *
    nlinarith
  by_contra hn
  have hm := (pool_equation_strictMono hA (hk.trans hkl.le)).monotoneOn hQ hP (le_of_not_gt hn)
  linarith

theorem equilibrium_targets_ordered {A P Q : ℝ} (hA : 0 < A) (hP : 0 < P) (hPQ : P < Q) :
    equilibriumTarget A Q < equilibriumTarget A P := by
  unfold equilibriumTarget
  exact sub_lt_sub_right (div_lt_div_of_pos_left hA hP hPQ) _

theorem retained_pass_margin {x : ℝ} (hx : 191/1000-1/100000 < x) :
    46/100000 < (18/19)*x/2-9/100 := by linarith

theorem retained_fail_margin {x : ℝ} (hx : x < 189/1000+1/100000) :
    (18/19)*x/2-9/100 < -(46/100000) := by linarith

end
end MindFormal.OverlapSource
