import MindFormal.Chapters.Ch03.RouteChain
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
03.14 (D8): the chain's held flow and its limits. In the held comparison (the chain's links held,
the drive (5/6, 0), no focus, ν = 1) the head's activity follows x₀' = T₀(x₀) − x₀ and the
follower's x₁' = T₁(x₀) − x₁, the targets depending on the head's activity alone. The head's field
is globally Lipschitz with the single equilibrium A = 1/5, positive below it and negative above, so
from every start the head's held activity converges to A; the follower's is the exponential
convolution of its target along the head, which converges to T₁(A) = B = 2/5. The follower's held
limit is the larger.
-/

namespace MindFormal
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal

/-- 03.14 (D8): the head's held target at head activity x (clipped at the floor). -/
def chainHeadTarget (x : ℝ) : ℝ := max ((5/6) / (1 + 5/6 + 15/2 * max x 0) - 1/20) 0

/-- 03.14 (D8): the follower's held target at head activity x (clipped at the floor). -/
def chainFollowTarget (x : ℝ) : ℝ :=
  max (15/2 * max x 0 / (1 + 5/6 + 15/2 * max x 0) - 1/20) 0

/-- 03.14 (D8): the head's held field at ν = 1. -/
def chainHeadField (y : ℝ) : ℝ := chainHeadTarget y - y

theorem chainShare_lipschitz :
    LipschitzWith 2 (fun x : ℝ ↦ (5/6) / (1 + 5/6 + 15/2 * max x 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  set a := max x 0
  set b := max y 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hab : |a - b| ≤ |x - y| := abs_max_sub_max_le_abs x y 0
  have hpa : (0 : ℝ) < 1 + 5/6 + 15/2 * a := by linarith
  have hpb : (0 : ℝ) < 1 + 5/6 + 15/2 * b := by linarith
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : (5/6) / (1 + 5/6 + 15/2 * a) - (5/6) / (1 + 5/6 + 15/2 * b) =
      (5/6) * (15/2) * (b - a) / ((1 + 5/6 + 15/2 * a) * (1 + 5/6 + 15/2 * b)) := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hpa hpb), div_le_iff₀ (mul_pos hpa hpb)]
  have hprod : (121/36 : ℝ) ≤ (1 + 5/6 + 15/2 * a) * (1 + 5/6 + 15/2 * b) := by nlinarith
  have hba : |b - a| ≤ |x - y| := by rw [abs_sub_comm]; exact hab
  have h0 : 0 ≤ |x - y| := abs_nonneg _
  push_cast
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 5/6 * (15/2))]
  nlinarith [abs_nonneg (b - a)]

theorem chainHeadField_lipschitz : LipschitzWith 3 chainHeadField := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hs := chainShare_lipschitz.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at hs ⊢
  have ht : |chainHeadTarget x - chainHeadTarget y| ≤ 2 * |x - y| := by
    unfold chainHeadTarget
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    have : (5/6 : ℝ) / (1 + 5/6 + 15/2 * max x 0) - 1/20 -
        ((5/6 : ℝ) / (1 + 5/6 + 15/2 * max y 0) - 1/20) =
        (5/6 : ℝ) / (1 + 5/6 + 15/2 * max x 0) - (5/6 : ℝ) / (1 + 5/6 + 15/2 * max y 0) := by ring
    rw [this]
    exact_mod_cast hs
  unfold chainHeadField
  have : chainHeadTarget x - x - (chainHeadTarget y - y) =
      (chainHeadTarget x - chainHeadTarget y) - (x - y) := by ring
  rw [this]
  push_cast
  linarith [abs_sub (chainHeadTarget x - chainHeadTarget y) (x - y)]

theorem chainHeadField_root : chainHeadField (1/5) = 0 := by
  norm_num [chainHeadField, chainHeadTarget]

theorem chainHeadField_pos {y : ℝ} (hy : y < 1/5) : 0 < chainHeadField y := by
  unfold chainHeadField chainHeadTarget
  rcases le_total y 0 with h | h
  · rw [max_eq_right h]
    have : (5/6 : ℝ) / (1 + 5/6 + 15/2 * 0) - 1/20 = 89/220 := by norm_num
    rw [this, max_eq_left (by norm_num)]
    linarith
  · rw [max_eq_left h]
    have hp : (0 : ℝ) < 1 + 5/6 + 15/2 * y := by linarith
    have hs : 1/4 < (5/6 : ℝ) / (1 + 5/6 + 15/2 * y) := by rw [lt_div_iff₀ hp]; linarith
    have := le_max_left ((5/6 : ℝ) / (1 + 5/6 + 15/2 * y) - 1/20) 0
    linarith

theorem chainHeadField_neg {y : ℝ} (hy : 1/5 < y) : chainHeadField y < 0 := by
  unfold chainHeadField chainHeadTarget
  have hy0 : 0 ≤ y := by linarith
  rw [max_eq_left hy0]
  have hp : (0 : ℝ) < 1 + 5/6 + 15/2 * y := by linarith
  have hs : (5/6 : ℝ) / (1 + 5/6 + 15/2 * y) < 1/4 := by rw [div_lt_iff₀ hp]; linarith
  have : max ((5/6 : ℝ) / (1 + 5/6 + 15/2 * y) - 1/20) 0 < y := max_lt (by linarith) (by linarith)
  linarith

/-- Below the top equilibrium b with F > 0 below it, a solution starting below converges up to b. -/
theorem scalarSolution_from_below {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {x : ℝ → ℝ}
    (hx : ScalarSolution F x) {b : ℝ} (hb : F b = 0) (hpos : ∀ y, y < b → 0 < F y)
    (h0 : x 0 < b) : Tendsto x atTop (𝓝 b) := by
  have hin (t : ℝ) (ht : 0 ≤ t) : x t < b := (scalarSolution_side hF hx hb).2 h0 t ht
  have hmono : MonotoneOn x (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hx.continuous
    · rw [interior_Ici]
      exact fun t ht ↦ (hx.inner t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hx.inner t ht).deriv]
      exact (hpos _ (hin t (le_of_lt ht))).le
  let z : ℝ → ℝ := fun t ↦ x (max t 0)
  have hz : Monotone z := fun s t hst ↦ hmono (le_max_right s 0) (le_max_right t 0)
    (max_le_max hst le_rfl)
  have hzb : BddAbove (range z) := ⟨b, by rintro _ ⟨t, rfl⟩; exact (hin _ (le_max_right t 0)).le⟩
  have hzt := tendsto_atTop_ciSup hz hzb
  have hxz : x =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [z, max_eq_left ht]
  have hxt := hzt.congr' hxz.symm
  have hL := scalarSolution_limit hF.continuous hx hxt
  have hLb : (⨆ t, z t) ≤ b := ciSup_le fun t ↦ (hin _ (le_max_right t 0)).le
  rcases hLb.lt_or_eq with hlt | heq
  · exact absurd hL (ne_of_gt (hpos _ hlt))
  · rw [heq] at hxt
    exact hxt

/-- 03.14 (D8): THE HEAD'S HELD ACTIVITY. From every start a, the head's held equation
x₀' = T₀(x₀) − x₀ has the solution `globalPath` on [0,∞), and it converges to A = 1/5. -/
theorem chainHead_tendsto (a : ℝ) :
    ScalarSolution chainHeadField (globalPath chainHeadField_lipschitz a) ∧
    globalPath chainHeadField_lipschitz a 0 = a ∧
    Tendsto (globalPath chainHeadField_lipschitz a) atTop (𝓝 (1/5)) := by
  obtain ⟨hx, h0⟩ := globalPath_solution chainHeadField_lipschitz a
  refine ⟨hx, h0, ?_⟩
  rcases lt_trichotomy a (1/5) with h | h | h
  · exact scalarSolution_from_below chainHeadField_lipschitz hx chainHeadField_root
      (fun y hy ↦ chainHeadField_pos hy) (by rw [h0]; exact h)
  · have he := scalarSolution_equilibrium chainHeadField_lipschitz hx chainHeadField_root
      (by rw [h0, h])
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (he t ht).symm
  · exact scalarSolution_from_above chainHeadField_lipschitz hx chainHeadField_root
      (fun y hy ↦ chainHeadField_neg hy) (by rw [h0]; exact h)

/-- 03.14 (D8): from a nonnegative start the head's held activity stays nonnegative: e^t·x₀(t)
does not decrease, its derivative being e^t·T₀(x₀) ≥ 0. -/
theorem chainHead_nonneg {a : ℝ} (ha : 0 ≤ a) :
    ∀ t, 0 ≤ t → 0 ≤ globalPath chainHeadField_lipschitz a t := by
  obtain ⟨hy, h0⟩ := globalPath_solution chainHeadField_lipschitz a
  set y := globalPath chainHeadField_lipschitz a
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp t) (Real.exp t) t := Real.hasDerivAt_exp t
  have hmono : MonotoneOn (fun t ↦ Real.exp t * y t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Real.continuous_exp.continuousOn.mul hy.continuous
    · rw [interior_Ici]
      intro t ht
      exact ((he t).mul (hy.inner t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun t ↦ Real.exp t * y t) (Real.exp t * y t +
          Real.exp t * chainHeadField (y t)) t := (he t).mul (hy.inner t ht)
      rw [hd.deriv]
      unfold chainHeadField chainHeadTarget
      have hT := le_max_right ((5/6 : ℝ) / (1 + 5/6 + 15/2 * max (y t) 0) - 1/20) 0
      have hep := Real.exp_pos t
      nlinarith [mul_nonneg hep.le hT]
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht ht
  simp only [Real.exp_zero, one_mul] at h
  rw [h0] at h
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos t)).mp (ha.trans h)

theorem chainFollowTarget_continuous : Continuous chainFollowTarget := by
  unfold chainFollowTarget
  refine Continuous.max (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) ?_)
    continuous_const) continuous_const
  intro x
  have := le_max_right x 0
  positivity

/-- The exponential convolution of a convergent function converges to its limit:
e^{−t}(c + ∫₀ᵗ eˢ g(s) ds) → L when g → L, for g continuous on [0,∞). -/
theorem exp_convolution_tendsto {g : ℝ → ℝ} {L : ℝ} (c : ℝ) (hg : ContinuousOn g (Ici 0))
    (hL : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t ↦ Real.exp (-t) * (c + ∫ s in (0:ℝ)..t, Real.exp s * g s)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
  set T := max T0 0 with hT
  have hT0' : 0 ≤ T := le_max_right _ _
  have hint (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (fun s ↦ Real.exp s * (g s - L)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine (Real.continuous_exp.continuousOn).mul (hg.sub continuousOn_const) |>.mono ?_
    intro s hs
    simp only [mem_Ici]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hs; linarith [hs.1]
    · rw [uIcc_of_ge h] at hs; linarith [hs.1]
  set A := |∫ s in (0:ℝ)..T, Real.exp s * (g s - L)| with hA
  have hev : Tendsto (fun t ↦ Real.exp (-t) * (|c - L| + A)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (|c - L| + A))
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp hev (ε / 3) (by positivity)
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT0'.trans htT
  have hexp : ∫ s in (0:ℝ)..t, Real.exp s * L = (Real.exp t - 1) * L := by
    rw [intervalIntegral.integral_mul_const, integral_exp, Real.exp_zero]
  have hsplit : ∫ s in (0:ℝ)..t, Real.exp s * g s =
      (Real.exp t - 1) * L + ((∫ s in (0:ℝ)..T, Real.exp s * (g s - L)) +
        ∫ s in T..t, Real.exp s * (g s - L)) := by
    have hcL : IntervalIntegrable (fun s ↦ Real.exp s * L) volume 0 t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable 0 t
    have hadd := intervalIntegral.integral_add hcL (hint 0 t le_rfl ht0)
    have hfun : (fun s ↦ Real.exp s * L + Real.exp s * (g s - L)) = fun s ↦ Real.exp s * g s := by
      funext s; ring
    rw [hfun] at hadd
    rw [hadd, hexp, intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT0')
      (hint T t hT0' ht0)]
  have htail : |∫ s in T..t, Real.exp s * (g s - L)| ≤ ε / 3 * Real.exp t := by
    have hb : ∀ s ∈ Ioc T t, ‖Real.exp s * (g s - L)‖ ≤ Real.exp s * (ε / 3) := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
      have := hT0 s ((le_max_left T0 0).trans hs.1.le)
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_left this.le (Real.exp_pos s).le
    have hce : IntervalIntegrable (fun s ↦ Real.exp s * (ε / 3)) volume T t :=
      (Real.continuous_exp.mul continuous_const).intervalIntegrable _ _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le htT
      (Eventually.of_forall fun s hs ↦ hb s hs) hce
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_exp] at h1
    have : (Real.exp t - Real.exp T) * (ε / 3) ≤ ε / 3 * Real.exp t := by
      nlinarith [Real.exp_pos T]
    linarith
  have hT1t := hT1 t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hT1t
  rw [Real.dist_eq, hsplit]
  have hrw : Real.exp (-t) * (c + ((Real.exp t - 1) * L +
      ((∫ s in (0:ℝ)..T, Real.exp s * (g s - L)) + ∫ s in T..t, Real.exp s * (g s - L)))) - L =
      Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0:ℝ)..T, Real.exp s * (g s - L)) +
        Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L) := by
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination (L) * this
  rw [hrw]
  have he : 0 < Real.exp (-t) := Real.exp_pos _
  have h3 : |Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L)| ≤ ε / 3 := by
    rw [abs_mul, abs_of_pos he]
    calc Real.exp (-t) * |∫ s in T..t, Real.exp s * (g s - L)|
        ≤ Real.exp (-t) * (ε / 3 * Real.exp t) := mul_le_mul_of_nonneg_left htail he.le
      _ = ε / 3 := by
        rw [mul_comm (ε / 3), ← mul_assoc, ← Real.exp_add]; simp
  have h12 : |Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0:ℝ)..T,
      Real.exp s * (g s - L))| ≤ Real.exp (-t) * (|c - L| + A) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos he]
    linarith
  calc _ ≤ |Real.exp (-t) * (c - L) + Real.exp (-t) * (∫ s in (0:ℝ)..T,
        Real.exp s * (g s - L))| + |Real.exp (-t) * ∫ s in T..t, Real.exp s * (g s - L)| :=
      abs_add_le _ _
    _ < ε := by linarith

/-- 03.14 (D8): the follower's held activity from start c along the head's held activity from a:
the convolution e^{−t}(c + ∫₀ᵗ eˢ T₁(x₀(s)) ds). -/
def chainFollowPath (a c : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t) * (c + ∫ s in (0:ℝ)..t, Real.exp s *
    chainFollowTarget (globalPath chainHeadField_lipschitz a s))

/-- 03.14 (D8): THE FOLLOWER'S HELD ACTIVITY. It starts at c, solves x₁' = T₁(x₀) − x₁ at every
positive time, and converges to T₁(A) = B = 2/5. -/
theorem chainFollow_tendsto (a c : ℝ) :
    chainFollowPath a c 0 = c ∧
    (∀ t, 0 < t → HasDerivAt (chainFollowPath a c)
      (chainFollowTarget (globalPath chainHeadField_lipschitz a t) - chainFollowPath a c t) t) ∧
    Tendsto (chainFollowPath a c) atTop (𝓝 (2/5)) := by
  obtain ⟨hx, -, hlim⟩ := chainHead_tendsto a
  set x := globalPath chainHeadField_lipschitz a
  have hgc : ContinuousOn (fun s ↦ chainFollowTarget (x s)) (Ici 0) :=
    chainFollowTarget_continuous.comp_continuousOn hx.continuous
  have hB : chainFollowTarget (1/5) = 2/5 := by norm_num [chainFollowTarget]
  refine ⟨by simp [chainFollowPath], fun t ht ↦ ?_, ?_⟩
  · have hcont : ContinuousAt (fun s ↦ Real.exp s * chainFollowTarget (x s)) t :=
      Real.continuous_exp.continuousAt.mul
        (chainFollowTarget_continuous.continuousAt.comp (hx.inner t ht).continuousAt)
    have hint : IntervalIntegrable (fun s ↦ Real.exp s * chainFollowTarget (x s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      refine (Real.continuous_exp.continuousOn.mul hgc).mono ?_
      rw [uIcc_of_le ht.le]
      exact fun s hs ↦ hs.1
    have hI : HasDerivAt (fun u ↦ ∫ s in (0:ℝ)..u, Real.exp s * chainFollowTarget (x s))
        (Real.exp t * chainFollowTarget (x t)) t := by
      apply intervalIntegral.integral_hasDerivAt_right hint
      · apply ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        · intro s hs
          exact Real.continuous_exp.continuousAt.mul
            (chainFollowTarget_continuous.continuousAt.comp (hx.inner s hs).continuousAt)
        · exact ht
      · exact hcont
    have hE : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h : HasDerivAt (chainFollowPath a c)
        (-Real.exp (-t) * (c + ∫ s in (0:ℝ)..t, Real.exp s * chainFollowTarget (x s)) +
          Real.exp (-t) * (Real.exp t * chainFollowTarget (x t))) t :=
      hE.mul (hI.const_add c)
    refine h.congr_deriv ?_
    unfold chainFollowPath
    have hee : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    linear_combination (chainFollowTarget (x t)) * hee
  · have := exp_convolution_tendsto c hgc
      ((chainFollowTarget_continuous.tendsto (1/5)).comp hlim)
    rw [hB] at this
    exact this

/-- 03.14 (D8): from a nonnegative start the follower's held activity stays nonnegative. -/
theorem chainFollow_nonneg (a : ℝ) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ chainFollowPath a c t := by
  unfold chainFollowPath
  apply mul_nonneg (Real.exp_pos _).le
  have : 0 ≤ ∫ s in (0:ℝ)..t, Real.exp s *
      chainFollowTarget (globalPath chainHeadField_lipschitz a s) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (Real.exp_pos s).le (le_max_right _ _)
  linarith

/-- 03.14 (D8): THE HELD FLOW OF THE CHAIN AND ITS LIMITS. From every nonnegative start (a, c) the
head's held activity x₀ and the follower's x₁ start at a and c, stay nonnegative, solve
x₀' = [u₀/(1+u₀+15x₀/2) − g]₊ − x₀ and x₁' = [(15x₀/2)/(1+u₀+15x₀/2) − g]₊ − x₁ at every positive
time, and converge to A = 1/5 and B = 2/5. -/
theorem chain_held_flow {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    let x₀ := globalPath chainHeadField_lipschitz a
    let x₁ := chainFollowPath a c
    x₀ 0 = a ∧ x₁ 0 = c ∧ (∀ t, 0 ≤ t → 0 ≤ x₀ t ∧ 0 ≤ x₁ t) ∧
    (∀ t, 0 < t →
      HasDerivAt x₀ (max ((5/6) / (1 + 5/6 + 15/2 * x₀ t) - 1/20) 0 - x₀ t) t ∧
      HasDerivAt x₁ (max (15/2 * x₀ t / (1 + 5/6 + 15/2 * x₀ t) - 1/20) 0 - x₁ t) t) ∧
    Tendsto x₀ atTop (𝓝 (1/5)) ∧ Tendsto x₁ atTop (𝓝 (2/5)) := by
  intro x₀ x₁
  obtain ⟨hx, h0, hlim⟩ := chainHead_tendsto a
  obtain ⟨h1, hd1, hlim1⟩ := chainFollow_tendsto a c
  have hnn := chainHead_nonneg ha
  refine ⟨h0, h1, fun t ht ↦ ⟨hnn t ht, chainFollow_nonneg a hc ht⟩, fun t ht ↦ ⟨?_, ?_⟩,
    hlim, hlim1⟩
  · have hm : max (x₀ t) 0 = x₀ t := max_eq_left (hnn t ht.le)
    have h := hx.inner t ht
    simp only [chainHeadField, chainHeadTarget] at h
    convert h using 4
    change _ = 5 / 6 / (1 + 5 / 6 + 15 / 2 * max (x₀ t) 0)
    rw [hm]
  · have hm : max (x₀ t) 0 = x₀ t := max_eq_left (hnn t ht.le)
    have h := hd1 t ht
    simp only [chainFollowTarget] at h
    convert h using 4
    change _ = 15 / 2 * max (x₀ t) 0 / (1 + 5 / 6 + 15 / 2 * max (x₀ t) 0)
    rw [hm]

end
end MindFormal
