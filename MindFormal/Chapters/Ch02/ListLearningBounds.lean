import MindFormal.Chapters.Ch02.ClauseProofs
import MindFormal.Equations.FinitePulses
import MindFormal.Run.OwnBox
import MindFormal.Run.OwnConditionalExcursion
import MindFormal.Run.ActualWriting
import MindFormal.Chapters.Ch07.CouplingReads
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Full-writer estimates for the rectangular study comparison in 02.15.
The comparison pulse is an integrable function, never an activity path. -/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

/-- A rectangular comparison, including its zero prehistory. The choice of
endpoints is immaterial to its time integrals. -/
def studyPulse (A a d : ℝ) (t : ℝ) : ℝ :=
  (Ioc a (a+d)).indicator (fun _ ↦ A) t

/-- The rectangular comparison is the sum of its two edges. -/
theorem studyPulse_steps {A a d : ℝ} (hd : 0 ≤ d) :
    studyPulse A a d = fun t ↦ ∑ b : Bool,
      Page.stepJump (if b then a+d else a) (if b then -A else A) t := by
  classical
  funext t
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : a < t <;> by_cases h2 : a+d < t
  · simp [studyPulse, Page.stepJump, h1, h2, not_le.mpr h2]
  · simp [studyPulse, Page.stepJump, h1, h2, not_lt.mp h2]
  · exact False.elim (h1 (by linarith))
  · simp [studyPulse, Page.stepJump, h1, h2]

/-- The pulse comparison is integrable against every finite time interval. -/
theorem studyPulse_integrable (A a d b c : ℝ) :
    IntervalIntegrable (studyPulse A a d) volume b c :=
  ⟨intervalIntegrable_const.1.indicator measurableSet_Ioc,
    intervalIntegrable_const.2.indicator measurableSet_Ioc⟩

/-- Each edge costs at most `A/ν`, uniformly in the enclosing study horizon. -/
theorem studyPulse_filter_lag {ν H A a d : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (∫ t in (0 : ℝ)..H, |expConv ν 0 (studyPulse A a d) t - studyPulse A a d t|) ≤
      2*A/ν := by
  rw [studyPulse_steps hd]
  refine (Page.finite_step_lag hν hH (fun b : Bool ↦ if b then a+d else a)
    (fun b ↦ if b then -A else A) (fun b ↦ by cases b <;> simp <;> linarith)).trans ?_
  apply div_le_div_of_nonneg_right _ hν.le
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_nonneg hA]
  split_ifs <;> linarith

/-- A uniform target discrepancy contributes at most that discrepancy through
the stable I filter; initial error is paid separately. -/
theorem expConv_uniform_error {ν H e δ : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    {x y : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 H)
    (hg : IntervalIntegrable g volume 0 H) (hxy : |x-y| ≤ e)
    (hfg : ∀ t ∈ Icc 0 H, |f t-g t| ≤ δ) :
    |expConv ν x f H - expConv ν y g H| ≤ e+δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfg 0 ⟨le_rfl, hH⟩)
  have hbound := expConv_sub_le hν hH hf hg hxy
  have hi : (∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*|f s-g s|) ≤
      ∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*δ := by
    apply intervalIntegral.integral_mono_on hH
    · exact (hf.sub hg).abs.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous fun s ↦ Real.exp (-ν*(H-s))*δ).intervalIntegrable _ _
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hfg s hs) (Real.exp_pos _).le
  have hk := expKernel_integral hν H
  rw [intervalIntegral.integral_mul_const] at hi
  have hmul := mul_le_mul_of_nonneg_left hi hν.le
  have hexp := Real.exp_pos (-ν*H)
  nlinarith

/-- The actual reflected activity has the full study L¹ error from (15.2).
Only the entry's prescribed-target, start and innovation bounds enter. -/
theorem study_activity_l1 {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {H A a d e0 dT bx : ℝ} (hH : 0 ≤ H) (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hstart : |mindActivity (G.state 0) i| ≤ e0)
    (htarget : ∀ t ∈ Icc 0 H, |G.target i t-studyPulse A a d t| ≤ dT)
    (hξ : ∀ t ∈ Icc 0 H, |G.driver t.toNNReal (.inr (.inl i))| ≤ bx) :
    (∫ t in (0 : ℝ)..H, |mindActivity (G.state t) i-studyPulse A a d t|) ≤
      2*A/G.data.activity.ν + H*(dT+4*bx) + H*e0 := by
  let ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  let z := studyPulse A a d
  have hz := studyPulse_integrable A a d 0 H
  have hx : Continuous fun t ↦ mindActivity (G.state t) i :=
    (continuous_apply _).comp G.state.continuous
  have hm : IntervalIntegrable (expConv ν 0 z) volume 0 H :=
    (expConv_integral (ν := ν) (x₀ := 0) hH hz).1.continuousOn.intervalIntegrable
  have hpt : ∀ t ∈ Icc 0 H,
      |mindActivity (G.state t) i-expConv ν 0 z t| ≤ e0+dT+2*bx := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    have hc := expConv_uniform_error (x := mindActivity (G.state 0) i) (y := 0)
      (e := e0) hν ht.1 (G.target_integrable i ht.1)
      (hz.mono_set hsub) (by simpa only [sub_zero] using hstart)
      (fun s hs ↦ htarget s ⟨hs.1, hs.2.trans ht.2⟩)
    have hn := G.activity_near_targetConv i hξ t ht
    have htri := abs_sub_le (mindActivity (G.state t) i) (G.targetConv i t)
      (expConv ν 0 z t)
    change |G.targetConv i t - expConv ν 0 z t| ≤ e0+dT at hc
    exact htri.trans (by linarith)
  have hi : (∫ t in (0 : ℝ)..H, |mindActivity (G.state t) i-z t|) ≤
      ∫ t in (0 : ℝ)..H, (e0+dT+2*bx) + |expConv ν 0 z t-z t| := by
    apply intervalIntegral.integral_mono_on hH ((hx.intervalIntegrable _ _).sub hz).abs
      (intervalIntegrable_const.add (hm.sub hz).abs)
    intro t ht
    exact (abs_sub_le _ (expConv ν 0 z t) _).trans (add_le_add (hpt t ht) le_rfl)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hm.sub hz).abs,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hlag := studyPulse_filter_lag hν hH hA ha hd
  have hbx : 0 ≤ bx := (abs_nonneg _).trans (hξ 0 ⟨le_rfl, hH⟩)
  change _ ≤ 2*A/ν + H*(dT+4*bx) + H*e0
  nlinarith

/-- D4 of the actual global run is the stable filter of its actual activity.
The identity holds for the own-noise run without a noise assumption on I–III. -/
theorem actual_trace_expConv {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (G.state t) i l = expConv (G.data.rate l)
      (mindTrace (G.state 0) i l) (fun s ↦ mindActivity (G.state s) i) t := by
  have hc : Continuous fun s ↦ mindTrace (G.state s) i l :=
    (continuous_apply _).comp G.state.continuous
  have hx : Continuous fun s ↦ mindActivity (G.state s) i :=
    (continuous_apply _).comp G.state.continuous
  have he : ∀ s ∈ Icc 0 t, mindTrace (G.state s) i l = mindTrace (G.state 0) i l +
      ∫ u in (0 : ℝ)..s, G.data.rate l *
        (mindActivity (G.state u) i-mindTrace (G.state u) i l) := by
    intro s hs
    have hi := physicalGlobal_increment G (.inr (.inr (.inr (i,l)))) rfl
      (t0 := 0) (t := s) le_rfl hs.1
    have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i,l)))) = 0 :=
      G.driver_trace u.toNNReal i l
    rw [hd0, hd0] at hi
    simp only [assembledDrift, Sum.elim_inr, sub_self, add_zero] at hi
    change mindTrace (G.state s) i l-mindTrace (G.state 0) i l = _ at hi
    linarith
  have hf := trace_retention ht (fun s ↦ mindActivity (G.state s) i)
    (fun s ↦ mindTrace (G.state s) i l) (hx.intervalIntegrable _ _) hc.continuousOn he
  rw [hf, expConv_eq]
  ring

/-- D4's uniform trace error from the actual activity L¹ error. -/
theorem study_trace_error {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {t er0 L : ℝ} (ht : 0 ≤ t) (hl : 0 < G.data.rate l)
    (z : ℝ → ℝ) (hz : IntervalIntegrable z volume 0 t)
    (hr0 : |mindTrace (G.state 0) i l| ≤ er0)
    (hL : (∫ s in (0 : ℝ)..t, |mindActivity (G.state s) i-z s|) ≤ L) :
    |mindTrace (G.state t) i l-pulseTrace (G.data.rate l) z t| ≤
      er0+G.data.rate l*L := by
  have hx : Continuous fun s ↦ mindActivity (G.state s) i :=
    (continuous_apply _).comp G.state.continuous
  rw [actual_trace_expConv G i l ht]
  have hp : pulseTrace (G.data.rate l) z t = expConv (G.data.rate l) 0 z t := by
    rw [expConv_eq]
    simp [pulseTrace]
  rw [hp]
  have hb := expConv_sub_le (x₀ := mindTrace (G.state 0) i l) (xb₀ := 0) (d₀ := er0)
    hl ht (hx.intervalIntegrable _ _) hz
    (by simpa only [sub_zero] using hr0)
  have hm : (∫ s in (0 : ℝ)..t, Real.exp (-G.data.rate l*(t-s))*
      |mindActivity (G.state s) i-z s|) ≤ ∫ s in (0 : ℝ)..t,
        |mindActivity (G.state s) i-z s| := by
    apply intervalIntegral.integral_mono_on ht
    · exact ((hx.intervalIntegrable _ _).sub hz).abs.continuousOn_mul (by fun_prop)
    · exact ((hx.intervalIntegrable _ _).sub hz).abs
    · intro s hs
      have he : Real.exp (-G.data.rate l*(t-s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [abs_nonneg (mindActivity (G.state s) i-z s)]
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm.trans hL) hl.le))

/-- The area of a rectangular study pulse, including its residual zero tail. -/
theorem studyPulse_integral {A a d H : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hend : a+d ≤ H) : (∫ t in (0 : ℝ)..H, studyPulse A a d t) = A*d := by
  have hH : 0 ≤ H := by linarith
  simp only [studyPulse]
  rw [intervalIntegral.integral_of_le hH,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha hend), setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith : a ≤ a+d)]
  simp only [smul_eq_mul]
  ring

/-- Pointwise domain of the rectangular comparison. -/
theorem studyPulse_bounds {A : ℝ} (hA : 0 ≤ A) (a d t : ℝ) :
    0 ≤ studyPulse A a d t ∧ studyPulse A a d t ≤ A := by
  classical
  unfold studyPulse
  by_cases ht : t ∈ Ioc a (a+d)
  · simp only [Set.indicator_of_mem ht]
    exact ⟨hA, le_rfl⟩
  · simp only [Set.indicator_of_notMem ht]
    exact ⟨le_rfl, hA⟩

/-- The product error used in (15.2). One error is integrated against the
actual bounded trace, the other against the nonnegative comparison activity. -/
theorem integral_product_error {H R er L Z ac : ℝ} (hH : 0 ≤ H) (hac : 0 ≤ ac)
    {x r q z : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 H))
    (hr : ContinuousOn r (Icc 0 H)) (hq : ContinuousOn q (Icc 0 H))
    (hz : IntervalIntegrable z volume 0 H) (hz0 : ∀ t ∈ Icc 0 H, 0 ≤ z t)
    (hR : ∀ t ∈ Icc 0 H, |r t| ≤ R) (her : ∀ t ∈ Icc 0 H, |r t-q t| ≤ er)
    (hL : (∫ t in (0 : ℝ)..H, |x t-z t|) ≤ L)
    (hZ : (∫ t in (0 : ℝ)..H, z t) = Z) :
    |(∫ t in (0 : ℝ)..H, ac*x t*r t) - ∫ t in (0 : ℝ)..H, ac*z t*q t| ≤
      ac*(R*L+Z*er) := by
  have hx' : ContinuousOn x (uIcc 0 H) := by rwa [uIcc_of_le hH]
  have hr' : ContinuousOn r (uIcc 0 H) := by rwa [uIcc_of_le hH]
  have hq' : ContinuousOn q (uIcc 0 H) := by rwa [uIcc_of_le hH]
  have hi1 : IntervalIntegrable (fun t ↦ ac*x t*r t) volume 0 H :=
    ((hx'.const_mul ac).mul hr').intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ac*z t*q t) volume 0 H :=
    (hz.const_mul ac).mul_continuousOn hq'
  have hRi : 0 ≤ R := (abs_nonneg _).trans (hR 0 ⟨le_rfl, hH⟩)
  have hEi : 0 ≤ er := (abs_nonneg _).trans (her 0 ⟨le_rfl, hH⟩)
  have hpt : ∀ t ∈ Icc 0 H,
      |ac*x t*r t-ac*z t*q t| ≤ ac*(R*|x t-z t|+z t*er) := by
    intro t ht
    have he : ac*x t*r t-ac*z t*q t = ac*((x t-z t)*r t+z t*(r t-q t)) := by ring
    rw [he, abs_mul, abs_of_nonneg hac]
    apply mul_le_mul_of_nonneg_left _ hac
    calc
      _ ≤ |x t-z t| * |r t|+|z t| * |r t-q t| := by
        simpa only [abs_mul] using abs_add_le ((x t-z t)*r t) (z t*(r t-q t))
      _ ≤ R*|x t-z t|+z t*er := by
        rw [abs_of_nonneg (hz0 t ht)]
        nlinarith [mul_le_mul_of_nonneg_left (hR t ht) (abs_nonneg (x t-z t)),
          mul_le_mul_of_nonneg_left (her t ht) (hz0 t ht)]
  rw [← intervalIntegral.integral_sub hi1 hi2]
  refine (intervalIntegral.abs_integral_le_integral_abs hH).trans ?_
  have hib : IntervalIntegrable (fun t ↦ ac*(R*|x t-z t|+z t*er)) volume 0 H :=
    ((((hx'.intervalIntegrable.sub hz).abs).const_mul R).add (hz.mul_const er)).const_mul ac
  have hb := intervalIntegral.integral_mono_on hH (hi1.sub hi2).abs hib hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hx'.intervalIntegrable.sub hz).abs).const_mul R)
      (hz.mul_const er), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, hZ] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_le_mul_of_nonneg_left hL hRi]) hac)

/-- D4's response to one comparison rectangle, obtained by the two step responses. -/
theorem studyPulse_trace {ν A a d t : ℝ} (hν : 0 < ν) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (ht : 0 ≤ t) :
    pulseTrace ν (studyPulse A a d) t =
      (if a < t then A*(1-Real.exp (-ν*(t-a))) else 0) -
      (if a+d < t then A*(1-Real.exp (-ν*(t-a-d))) else 0) := by
  have hp : pulseTrace ν (studyPulse A a d) t =
      expConv ν 0 (studyPulse A a d) t := by
    rw [expConv_eq]; simp [pulseTrace]
  rw [hp, studyPulse_steps hd, Page.expConv_steps]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  rw [Page.expConv_stepJump hν ha ht,
    Page.expConv_stepJump hν (by linarith : 0 ≤ a+d) ht]
  split_ifs <;> ring

/-- Restricting a product by a study rectangle restricts its integral. -/
theorem integral_studyPulse_mul {A a d H : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hend : a+d ≤ H) (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..H, studyPulse A a d t * f t) = A * ∫ t in a..a+d, f t := by
  have hH : 0 ≤ H := by linarith
  have he : (fun t ↦ studyPulse A a d t*f t) =
      (Ioc a (a+d)).indicator (fun t ↦ A*f t) := by
    funext t
    by_cases ht : t ∈ Ioc a (a+d) <;> simp [studyPulse, ht]
  rw [he, intervalIntegral.integral_of_le hH,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha hend),
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a+d),
    intervalIntegral.integral_const_mul]

/-- Both rectangular products, at arbitrary nonnegative position in the list.
The earlier trace, rather than an ideal activity path, produces the forward write. -/
theorem studyPulse_product_gap {ν ac A a d H : ℝ} (hν : 0 < ν)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hend : a+2*d ≤ H) :
    (∫ t in (0 : ℝ)..H, ac*studyPulse A (a+d) d t *
        pulseTrace ν (studyPulse A a d) t) -
      (∫ t in (0 : ℝ)..H, ac*studyPulse A a d t *
        pulseTrace ν (studyPulse A (a+d) d) t) =
      ac*A^2/ν*(1-Real.exp (-ν*d))^2 := by
  have hHa : a+d ≤ H := by linarith
  have hHab : (a+d)+d ≤ H := by linarith
  have forward : (∫ t in (0 : ℝ)..H, ac*studyPulse A (a+d) d t *
      pulseTrace ν (studyPulse A a d) t) = ac*A^2/ν*(1-Real.exp (-ν*d))^2 := by
    simp_rw [mul_assoc ac]
    rw [intervalIntegral.integral_const_mul,
      integral_studyPulse_mul (by linarith : 0 ≤ a+d) hd hHab]
    have he : (∫ t in a+d..(a+d)+d, pulseTrace ν (studyPulse A a d) t) =
        ∫ t in a+d..(a+d)+d,
          A*(1-Real.exp (-ν*d))*Real.exp (-ν*(t-(a+d))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro t ht
      rw [studyPulse_trace hν ha hd (by linarith [ht.1]), ite_eq_left (by linarith [ht.1]),
        ite_eq_left ht.1]
      have he : Real.exp (-ν*(t-a)) =
          Real.exp (-ν*d)*Real.exp (-ν*(t-a-d)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      ring
    rw [he]
    have hc := intervalIntegral.integral_comp_add_right
      (fun t ↦ A*(1-Real.exp (-ν*d))*Real.exp (-ν*(t-(a+d)))) (a+d)
      (a := 0) (b := d)
    simp only [zero_add] at hc
    rw [add_comm d (a+d)] at hc
    rw [← hc]
    simp only [add_sub_cancel_right]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hv := rectangular_trace_overlap ac A ν d 0 hν.ne'
    simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at hv
    convert hv using 1 ; congr 1 ; funext t ; ring
  have backward : (∫ t in (0 : ℝ)..H, ac*studyPulse A a d t *
      pulseTrace ν (studyPulse A (a+d) d) t) = 0 := by
    have hz : ∀ t, ac*studyPulse A a d t *
        pulseTrace ν (studyPulse A (a+d) d) t = 0 := by
      intro t
      by_cases ht : t ∈ Ioc a (a+d)
      · rw [studyPulse_trace hν (by linarith : 0 ≤ a+d) hd (by linarith [ht.1]),
          ite_eq_right (not_lt.mpr ht.2), ite_eq_right (by linarith [ht.2])]
        ring
      · simp [studyPulse, ht]
    simp only [hz, intervalIntegral.integral_zero]
  rw [forward, backward, sub_zero]

/-- Pointwise subtraction of the two complete II writers. -/
theorem pair_writer_drift_lower {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (l : Λ) (t : ℝ)
    {m ac wp p E : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ G.data.β) (_hβ1 : G.data.β ≤ 1)
    (hgain : actualGain G t = m)
    (hpi : actualPresence G i t = ac*mindTrace (G.state t) i l)
    (hpj : actualPresence G j t = ac*mindTrace (G.state t) j l)
    (hWi : |mindRelation (G.state t) j i| ≤ wp)
    (hWj : |mindRelation (G.state t) i j| ≤ wp)
    (hPi : |actualPresence G i t| ≤ p) (hPj : |actualPresence G j t| ≤ p)
    (hEi : |actualError G i t| ≤ E) (hEj : |actualError G j t| ≤ E)
    (hxi : 0 ≤ mindActivity (G.state t) i) (hxj : 0 ≤ mindActivity (G.state t) j) :
    m*G.data.β*(ac*mindActivity (G.state t) j*mindTrace (G.state t) i l-
        ac*mindActivity (G.state t) i*mindTrace (G.state t) j l) -
      m*G.data.β*wp*(mindActivity (G.state t) i+mindActivity (G.state t) j) -
      2*m*(1-G.data.β)*p*E ≤
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (j,i)) -
        assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) := by
  have hp0 : 0 ≤ p := (abs_nonneg _).trans hPi
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hEi
  have hprodI : |actualPresence G j t*actualError G i t| ≤ p*E := by
    rw [abs_mul]; exact mul_le_mul hPj hEi (abs_nonneg _) hp0
  have hprodJ : |actualPresence G i t*actualError G j t| ≤ p*E := by
    rw [abs_mul]; exact mul_le_mul hPi hEj (abs_nonneg _) hp0
  have hwi := mul_le_mul_of_nonneg_left (abs_le.mp hWi).2 hxj
  have hwj := mul_le_mul_of_nonneg_left (abs_le.mp hWj).1 hxi
  have hpI := mul_le_mul_of_nonneg_left (abs_le.mp hprodI).2
    (mul_nonneg hm (sub_nonneg.mpr _hβ1))
  have hpJ := mul_le_mul_of_nonneg_left (abs_le.mp hprodJ).1
    (mul_nonneg hm (sub_nonneg.mpr _hβ1))
  have hwI := mul_le_mul_of_nonneg_left hwi (mul_nonneg hm hβ)
  have hwJ := mul_le_mul_of_nonneg_left hwj (mul_nonneg hm hβ)
  rw [actual_writer_drift, actual_writer_drift, hgain]
  simp only [writerFactor]
  simp only [hpi, hpj] at hpI hpJ ⊢
  nlinarith

/-- Complete study and recall write bounds. `hproduct` and the activity-area
bounds are intermediate deterministic estimates, not premises of the tagged result. -/
theorem pair_writer_integrated_lower {N n : ℕ} {T Λ : Type*}
    [Fintype T] [Fintype Λ] (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H m wp p E b D0 P J Q : ℝ} (hH : 0 ≤ H) (hm : 0 ≤ m)
    (hβ : 0 ≤ G.data.β) (_hβ1 : G.data.β ≤ 1) (hwp : 0 ≤ wp)
    (hstart : -D0 ≤ mindRelation (G.state 0) j i-mindRelation (G.state 0) i j)
    (hξ : ∀ c ∈ ({(.inl (j,i)), (.inl (i,j))} : Set (CoordinateIndex (Fin N) n T Λ)),
      |G.driver H.toNNReal c| ≤ b)
    (hprod : IntervalIntegrable (fun t ↦
      actualPresence G i t*mindActivity (G.state t) j-
        actualPresence G j t*mindActivity (G.state t) i) volume 0 H)
    (hproduct : J-2*Q ≤ ∫ t in (0 : ℝ)..H,
      actualPresence G i t*mindActivity (G.state t) j-
        actualPresence G j t*mindActivity (G.state t) i)
    (harea : (∫ t in (0 : ℝ)..H,
      mindActivity (G.state t) i+mindActivity (G.state t) j) ≤ 2*P)
    (hdrift : ∀ t ∈ Icc 0 H,
      m*G.data.β*(actualPresence G i t*mindActivity (G.state t) j-
          actualPresence G j t*mindActivity (G.state t) i) -
        m*G.data.β*wp*(mindActivity (G.state t) i+mindActivity (G.state t) j)-
        2*m*(1-G.data.β)*p*E ≤
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (j,i))-
        assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))) :
    m*G.data.β*J-D0-2*m*G.data.β*Q-2*m*G.data.β*wp*P-
        2*m*(1-G.data.β)*p*E*H-2*b ≤
      mindRelation (G.state H) j i-mindRelation (G.state H) i j := by
  have hx : Continuous fun t ↦ mindActivity (G.state t) i+mindActivity (G.state t) j := by
    unfold mindActivity; fun_prop
  have hd1 := physicalGlobal_drift_coordinate_integrable G (.inl (j,i)) le_rfl hH
  have hd2 := physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl hH
  have hi := intervalIntegral.integral_mono_on hH
    (((hprod.const_mul (m*G.data.β)).sub
      ((hx.intervalIntegrable _ _).const_mul (m*G.data.β*wp))).sub intervalIntegrable_const)
    (hd1.sub hd2) hdrift
  rw [intervalIntegral.integral_sub
      ((hprod.const_mul (m*G.data.β)).sub
        ((hx.intervalIntegrable _ _).const_mul (m*G.data.β*wp))) intervalIntegrable_const,
    intervalIntegral.integral_sub (hprod.const_mul (m*G.data.β))
      ((hx.intervalIntegrable _ _).const_mul (m*G.data.β*wp)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_sub hd1 hd2] at hi
  have e1 := physicalGlobal_increment G (.inl (j,i)) rfl (t0 := 0) le_rfl hH
  have e2 := physicalGlobal_increment G (.inl (i,j)) rfl (t0 := 0) le_rfl hH
  have hz : (0 : ℝ).toNNReal = 0 := by simp
  rw [hz, G.driver_zero] at e1 e2
  have hn1 := abs_le.mp (hξ (.inl (j,i)) (by simp))
  have hn2 := abs_le.mp (hξ (.inl (i,j)) (by simp))
  have hp := mul_le_mul_of_nonneg_left hproduct (mul_nonneg hm hβ)
  have ha := mul_le_mul_of_nonneg_left harea (mul_nonneg (mul_nonneg hm hβ) hwp)
  change mindRelation (G.state H) j i-mindRelation (G.state 0) j i = _ at e1
  change mindRelation (G.state H) i j-mindRelation (G.state 0) i j = _ at e2
  simp only [Pi.zero_apply, sub_zero] at e1 e2
  nlinarith

/-- Moving a relation after study charges its complete drift and two endpoint innovations. -/
theorem relation_gap_retained {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H t F b D : ℝ} (hH : 0 ≤ H) (ht : H ≤ t)
    (hD : D ≤ mindRelation (G.state H) j i-mindRelation (G.state H) i j)
    (hdrift : ∀ s ∈ Icc H t, ∀ c ∈
      ({(.inl (j,i)), (.inl (i,j))} : Set (CoordinateIndex (Fin N) n T Λ)),
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c| ≤ F)
    (hξ : ∀ s ∈ ({H,t} : Set ℝ), ∀ c ∈
      ({(.inl (j,i)), (.inl (i,j))} : Set (CoordinateIndex (Fin N) n T Λ)),
      |G.driver s.toNNReal c| ≤ b) :
    D-2*(t-H)*F-4*b ≤ mindRelation (G.state t) j i-mindRelation (G.state t) i j := by
  have he1 := physicalGlobal_increment G (.inl (j,i)) rfl hH ht
  have he2 := physicalGlobal_increment G (.inl (i,j)) rfl hH ht
  have hb1 := intervalIntegral.integral_mono_on ht intervalIntegrable_const
    (physicalGlobal_drift_coordinate_integrable G (.inl (j,i)) hH ht)
    (fun s hs ↦ (abs_le.mp (hdrift s hs _ (by simp))).1)
  have hb2 := intervalIntegral.integral_mono_on ht
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) hH ht) intervalIntegrable_const
    (fun s hs ↦ (abs_le.mp (hdrift s hs _ (by simp))).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb1 hb2
  have hn1 := abs_le.mp (hξ H (by simp) (.inl (j,i)) (by simp))
  have hn2 := abs_le.mp (hξ t (by simp) (.inl (j,i)) (by simp))
  have hn3 := abs_le.mp (hξ H (by simp) (.inl (i,j)) (by simp))
  have hn4 := abs_le.mp (hξ t (by simp) (.inl (i,j)) (by simp))
  change mindRelation (G.state t) j i-mindRelation (G.state H) j i = _ at he1
  change mindRelation (G.state t) i j-mindRelation (G.state H) i j = _ at he2
  nlinarith

end
end MindFormal
