import MindFormal.Tools.A617Judgment.EpisodeRowBounds
import MindFormal.Tools.A617Judgment.EpisodeWeightedRows
import MindFormal.Tools.A617Judgment.EpisodePositiveAverage
set_option linter.style.header false

/-! The finite corrector event bounds the centered coefficients of the
complete baseline relation row, including diagonal and reverse entries. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I : Type*} [Fintype I] [DecidableEq I]

def centeredForcing (G : Generator I) (d : I → ℝ) (ν rate A : ℝ)
    (world : ℝ → I) (h : Forcing I) (t : ℝ) : ℝ :=
  Quadratic.path (forcing h) ν rate A world (world t) t -
    Quadratic.average G d ν rate A (forcing h)

theorem centeredForcing_integrable (G : Generator I) (d : I → ℝ) (ν rate A : ℝ)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i})
    {T : ℝ} (hT : 0 ≤ T) (h : Forcing I) :
    IntervalIntegrable (centeredForcing G d ν rate A world h) volume 0 T :=
  (Quadratic.switching_path_integrable (forcing h) ν rate A world hm hT).sub
    intervalIntegrable_const

theorem centeredForcing_x (G : Generator I) (d : I → ℝ) {ν rate A : ℝ}
    (hν : 0 < ν) (world : ℝ → I) (i : I) (t : ℝ) :
    centeredForcing G d ν rate A world (.inl i) t =
      baselineX ν A world i t - A*d i := by
  simp only [centeredForcing,forcing,Quadratic.path,Quadratic.eval_xPolynomial,
    Pi.one_apply,one_mul,Quadratic.average_x_one G d hν]

theorem centeredForcing_rx (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (world : ℝ → I) (j k : I) (t : ℝ) :
    centeredForcing G d ν rate A world (.inr (.inl (j, k))) t =
      baselineR ν rate A world j t*baselineX ν A world k t -
        traceMoment G d ν rate A j k := by
  simp only [centeredForcing,forcing,Quadratic.path,Quadratic.eval_rxPolynomial,
    Pi.one_apply,one_mul,Quadratic.average_rx G d hd hν hrate]

theorem centeredForcing_rS (G : Generator I) (d : I → ℝ) {ν rate A : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (world : ℝ → I) (j i : I) (t : ℝ) :
    centeredForcing G d ν rate A world (.inr (.inr (j, i))) t =
      baselineR ν rate A world j t*(if world t = i then 1 else 0) -
        crossMoment G d ν rate A j i := by
  simp only [centeredForcing,forcing,Quadratic.path,Quadratic.eval_rPolynomial,
    Quadratic.average_r_indicator_cross G d hν hrate]
  simp [Pi.single_apply,eq_comm,mul_comm]

def baselineMatrix (ν rate A β : ℝ) (world : ℝ → I) (i : I) (t : ℝ) : Matrix I I ℝ :=
  instantMatrix β (fun k ↦ baselineX ν A world k t)
    (fun j ↦ baselineR ν rate A world j t) i

def baselineForce (ν rate A U β : ℝ) (world : ℝ → I) (i : I) (t : ℝ) : I → ℝ :=
  instantForce β (fun k ↦ portSignal U world k t)
    (fun k ↦ baselineX ν A world k t) (fun j ↦ baselineR ν rate A world j t) i

theorem baselineForce_centered (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A U β : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (world : ℝ → I) (i j : I) (t : ℝ) :
    baselineForce ν rate A U β world i t j - rowForce G d ν rate A U β i j =
      (1-β)*U*centeredForcing G d ν rate A world (.inr (.inr (j, i))) t +
        β*centeredForcing G d ν rate A world (.inr (.inl (j, i))) t := by
  rw [centeredForcing_rS G d hν hrate,centeredForcing_rx G d hd hν hrate]
  unfold baselineForce instantForce rowForce portSignal
  by_cases h : world t = i <;> simp only [h,ite_true,ite_false] <;> ring

theorem baselineMatrix_centered (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A β : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (world : ℝ → I) (i j k : I) (t : ℝ) :
    baselineMatrix ν rate A β world i t j k - rowMatrix G d ν rate A β i j k =
      (1-β)*centeredForcing G d ν rate A world (.inr (.inl (j, k))) t +
        if j=k then β*centeredForcing G d ν rate A world (.inl i) t else 0 := by
  rw [centeredForcing_rx G d hd hν hrate,centeredForcing_x G d hν]
  unfold baselineMatrix instantMatrix rowMatrix
  by_cases hjk : j=k
  · subst k
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,ite_true,mul_one]
    ring
  · simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hjk,
      smul_eq_mul,ite_eq_right hjk,mul_zero,add_zero]
    ring

/-- Three maxima of primitive occupation errors give precisely J_F. -/
theorem baselineForce_prefix_bound (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A U β T J2 J3 : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hU : 0 ≤ U) (hT : 0 ≤ T)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i})
    (h2 : ∀ j i, |∫ s in 0..T,
      centeredForcing G d ν rate A world (.inr (.inl (j, i))) s| ≤ J2)
    (h3 : ∀ j i, |∫ s in 0..T,
      centeredForcing G d ν rate A world (.inr (.inr (j, i))) s| ≤ J3) (i j : I) :
    |∫ s in 0..T, baselineForce ν rate A U β world i s j -
      rowForce G d ν rate A U β i j| ≤ (1-β)*U*J3+β*J2 := by
  simp_rw [baselineForce_centered G d hd hν hrate]
  rw [intervalIntegral.integral_add
    ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _)
    ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ1),abs_of_nonneg hU,
    abs_of_nonneg hβ]
  exact add_le_add (mul_le_mul_of_nonneg_left (h3 j i)
    (mul_nonneg (sub_nonneg.mpr hβ1) hU)) (mul_le_mul_of_nonneg_left (h2 j i) hβ)


theorem baselineMatrix_centered_integrable (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) {ν rate A β T : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (hT : 0 ≤ T) (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i})
    (i j k : I) :
    IntervalIntegrable (fun s ↦ baselineMatrix ν rate A β world i s j k -
      rowMatrix G d ν rate A β i j k) volume 0 T := by
  simp_rw [baselineMatrix_centered G d hd hν hrate]
  by_cases hjk : j=k
  · simp only [ite_eq_left hjk]
    exact ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _).add
      ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _)
  · simp only [ite_eq_right hjk,add_zero]
    exact (centeredForcing_integrable G d ν rate A world hm hT _).const_mul _

/-- Per-entry bounds sum to J_A without an extra dimension factor. -/
theorem baselineMatrix_prefix_bound (G : Generator I) (d : I → ℝ) (hd : d ᵥ* G.Q = 0)
    {ν rate A β T J1 J2 : ℝ} (hν : 0 < ν) (hrate : 0 < rate)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hT : 0 ≤ T)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i})
    (h1 : ∀ i, |∫ s in 0..T, centeredForcing G d ν rate A world (.inl i) s| ≤ J1)
    (h2 : ∀ j k, |∫ s in 0..T,
      centeredForcing G d ν rate A world (.inr (.inl (j, k))) s| ≤ J2) (i j k : I) :
    |∫ s in 0..T, baselineMatrix ν rate A β world i s j k -
      rowMatrix G d ν rate A β i j k| ≤ (1-β)*J2 + if j=k then β*J1 else 0 := by
  simp_rw [baselineMatrix_centered G d hd hν hrate]
  by_cases hjk : j=k
  · simp only [ite_eq_left hjk]
    rw [intervalIntegral.integral_add
      ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _)
      ((centeredForcing_integrable G d ν rate A world hm hT _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ1),abs_of_nonneg hβ]
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 j k) (sub_nonneg.mpr hβ1))
      (mul_le_mul_of_nonneg_left (h1 i) hβ)
  · simp only [ite_eq_right hjk,add_zero]
    rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hβ1)]
    exact mul_le_mul_of_nonneg_left (h2 j k) (sub_nonneg.mpr hβ1)

/-- Centered matrices are integrated against the actual moving averaged row;
its endpoint and coordinate total variation both pay K. -/
theorem baselineMatrix_weighted_bound (G : Generator I) (d : I → ℝ)
    (hd : d ᵥ* G.Q = 0) {ν rate A β T J1 J2 K : ℝ}
    (hν : 0 < ν) (hrate : 0 < rate) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hT : 0 ≤ T) (hJ1 : 0 ≤ J1) (hJ2 : 0 ≤ J2)
    (world : ℝ → I) (hm : ∀ i, MeasurableSet {t | world t = i})
    (h1 : ∀ t ∈ Icc 0 T, ∀ i,
      |∫ s in 0..t, centeredForcing G d ν rate A world (.inl i) s| ≤ J1)
    (h2 : ∀ t ∈ Icc 0 T, ∀ j k,
      |∫ s in 0..t, centeredForcing G d ν rate A world (.inr (.inl (j, k))) s| ≤ J2)
    (v : ℝ → I → ℝ) (hv : ∀ k, AbsolutelyContinuousOnInterval (fun t ↦ v t k) 0 T)
    (hvalue : ∀ k, |v T k| ≤ K)
    (hvariation : ∀ k, (∫ s in 0..T, |deriv (fun t ↦ v t k) s|) ≤ K) (i j : I) :
    |∫ s in 0..T, ((baselineMatrix ν rate A β world i s -
      rowMatrix G d ν rate A β i) *ᵥ v s) j| ≤
      2*((Fintype.card I : ℝ)*(1-β)*J2+β*J1)*K := by
  let J : I → ℝ := fun k ↦ (1-β)*J2 + if j=k then β*J1 else 0
  have hJ (k : I) : 0 ≤ J k := by dsimp [J]; split_ifs <;> positivity
  have hb := sum_cumulative_mul_bound hT J hJ
    (fun k s ↦ baselineMatrix ν rate A β world i s j k - rowMatrix G d ν rate A β i j k)
    (fun k t ↦ v t k)
    (fun k ↦ baselineMatrix_centered_integrable G d hd hν hrate hT world hm i j k) hv
    (fun k t ht ↦ baselineMatrix_prefix_bound G d hd hν hrate hβ hβ1 ht.1 world hm
      (h1 t ht) (h2 t ht) i j k) hvalue hvariation
  have hs : (∑ k, J k) = (Fintype.card I : ℝ)*(1-β)*J2+β*J1 := by
    simp only [J,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  rw [hs] at hb
  exact hb

end
end MindFormal.A617Judgment.Episodes
