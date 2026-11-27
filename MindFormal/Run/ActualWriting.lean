import MindFormal.Run.ReferenceConvolution
import MindFormal.Equations.Wear
import MindFormal.Equations.Writing
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
ORDER O01 additive module. Pathwise finite-interval facts about the actual
constructed constant-amplitude run: its complete drift is integrable on every
finite interval, and every signed or trace coordinate changes by the integral of
its complete drift coordinate plus its own innovation increment. These are the
equations of the run; no corridor, reference or probability event is assumed.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 05.21, 05.26 (HW2): the complete assembled drift of the actual global run
is interval integrable on [0,t] for every t>=0; it agrees there with the
integrable forcing of the finite coupled run on the horizon t. -/
theorem physicalGlobal_drift_integrable (G : PhysicalGlobalData N n T Λ) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s))
      volume 0 t := by
  let H : ℝ≥0 := ⟨t, ht⟩
  let D := G.toFinite H
  have hi := (physical_response_spec D D.coupledHistory).2.2.choose
  refine hi.congr ?_
  intro s hs
  change s ∈ uIoc 0 t at hs
  rw [uIoc_of_le ht] at hs
  have hm : s ∈ Icc 0 (H : ℝ) := ⟨hs.1.le, hs.2⟩
  dsimp only
  rw [physicalGlobal_input_eq G H s hm, physicalGlobal_state_eq G H s hm]
  have hq : G.pulse s = historyPulse (D.pause true) (D.coupledHistory true).val s :=
    funext (physicalGlobal_pulse_eq G H s hm)
  rw [hq]
  rfl

/-- 05.21, 05.26 (HW2): one coordinate of the actual complete drift is
interval integrable on every interval [a,b] with 0<=a<=b. -/
theorem physicalGlobal_drift_coordinate_integrable (G : PhysicalGlobalData N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j)
      volume a b := by
  have hi := physicalGlobal_drift_integrable G b (ha.trans hab)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hp : IntervalIntegrable (fun s ↦ proj (assembledDrift G.data (G.input s) (G.pulse s)
      (G.state s))) volume 0 b := ⟨proj.integrable_comp hi.1, proj.integrable_comp hi.2⟩
  exact hp.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc ha le_rfl)

/-- 05.21 (21.2), 05.26 (HW2): on [t0,t] with 0<=t0<=t, every relation, value
or trace coordinate of the actual run changes by the integral of its complete
drift coordinate plus the increment of its own constant-amplitude innovation. -/
theorem physicalGlobal_increment (G : PhysicalGlobalData N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false) {t0 t : ℝ}
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) :
    G.state t j - G.state t0 j =
      (∫ s in t0..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j) +
        (G.driver t.toNNReal j - G.driver t0.toNNReal j) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable G j le_rfl h0)
    (physicalGlobal_drift_coordinate_integrable G j h0 ht)
  have e1 := physicalGlobal_coordinate_equation G t (h0.trans ht) j
  have e0 := physicalGlobal_coordinate_equation G t0 h0 j
  rcases j with ij | (i | (iba | il))
  · dsimp only at e1 e0
    rw [e1, e0, ← hsplit]
    ring
  · simp [mindFloor] at hj
  · dsimp only at e1 e0
    rw [e1, e0, ← hsplit]
    ring
  · dsimp only at e1 e0
    rw [e1, e0, ← hsplit]
    ring


/-- 05.21: the actual sender presence c(r_j) at real time s on the run G. -/
def actualPresence (G : PhysicalGlobalData N n T Λ) (j : Fin N) (s : ℝ) : ℝ :=
  G.data.presence (mindTrace (G.state s) j)

/-- 05.21: the actual complete receiver error e_i-Σ_l W_il x_l at time s, with
the run's own input, native focus pulse and learned values in the drive. -/
def actualError (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i) -
    ∑ l, mindRelation (G.state s) i l * mindActivity (G.state s) l

/-- 05.21: the actual common write gain M(|δ|) at time s, from the complete
III residual of the run. -/
def actualGain (G : PhysicalGlobalData N n T Λ) (s : ℝ) : ℝ :=
  G.data.gain (fun a b ↦ |assembledResidual G.data (G.input s) (G.state s) a b|)

/-- 05.21 (21.1): on the actual run, every Equation II drift is the common
gain times the complete writer bracket with the actual presence and error. -/
theorem actual_writer_drift (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (s : ℝ) :
    assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) =
      actualGain G s * writerFactor G.data.β (actualPresence G j s)
        (mindActivity (G.state s) i) (actualError G i s) (mindRelation (G.state s) i j) := by
  simp only [assembledDrift, writerFactor, Sum.elim_inl, actualGain, actualPresence,
    actualError]
  ring


/-- 05.21 (21.4): a continuous path w on [t0,t1] that starts nonpositive,
changes between any a in [t0,t1] and t1 by the integral of D plus the increment
of a path M bounded by b, and has D<=B wherever w>0, with B>=0 integrable,
ends at most the integral of B plus 2b. -/
theorem barrier_upper {t0 t1 b : ℝ} (h01 : t0 ≤ t1) (w D B M : ℝ → ℝ)
    (hw : ContinuousOn w (Icc t0 t1)) (hD : IntervalIntegrable D volume t0 t1)
    (hB : IntervalIntegrable B volume t0 t1) (hB0 : ∀ s ∈ Icc t0 t1, 0 ≤ B s)
    (hM : ∀ s ∈ Icc t0 t1, |M s| ≤ b)
    (hinc : ∀ a ∈ Icc t0 t1, w t1 - w a = (∫ s in a..t1, D s) + (M t1 - M a))
    (hpos : ∀ s ∈ Icc t0 t1, 0 < w s → D s ≤ B s) (hw0 : w t0 ≤ 0) :
    w t1 ≤ (∫ s in t0..t1, B s) + 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM t0 ⟨le_rfl, h01⟩)
  have hBint : 0 ≤ ∫ s in t0..t1, B s := intervalIntegral.integral_nonneg h01 hB0
  by_cases hend : w t1 ≤ 0
  · linarith
  rw [not_le] at hend
  set S := Icc t0 t1 ∩ w ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, h01⟩, hw0⟩
  have hSb : BddAbove S := ⟨t1, fun s hs ↦ hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτ0 : t0 ≤ τ := le_csSup hSb ⟨⟨le_rfl, h01⟩, hw0⟩
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hwτ : w τ ≤ 0 := hτS.2
  have hτlt : τ < t1 := lt_of_le_of_ne hτ1 (fun he ↦ by rw [he] at hwτ; linarith)
  have hafter (s : ℝ) (hs : s ∈ Ioo τ t1) : D s ≤ B s := by
    have hsI : s ∈ Icc t0 t1 := ⟨hτ0.trans hs.1.le, hs.2.le⟩
    apply hpos s hsI
    by_contra hns
    rw [not_lt] at hns
    have : s ≤ τ := le_csSup hSb ⟨hsI, hns⟩
    linarith [hs.1]
  have hDsub : IntervalIntegrable D volume τ t1 := hD.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hBsub : IntervalIntegrable B volume τ t1 := hB.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ1 hDsub hBsub hafter
  have hsplit : (∫ s in t0..t1, B s) = (∫ s in t0..τ, B s) + ∫ s in τ..t1, B s :=
    (intervalIntegral.integral_add_adjacent_intervals (hB.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le h01]
      exact Icc_subset_Icc le_rfl hτ1)) hBsub).symm
  have hfirst : 0 ≤ ∫ s in t0..τ, B s :=
    intervalIntegral.integral_nonneg hτ0 (fun s hs ↦ hB0 s ⟨hs.1, hs.2.trans hτ1⟩)
  have hi := hinc τ ⟨hτ0, hτ1⟩
  have hM1 := abs_le.mp (hM t1 ⟨h01, le_rfl⟩)
  have hMτ := abs_le.mp (hM τ ⟨hτ0, hτ1⟩)
  linarith [hM1.2, hMτ.1]

/-- 05.21 (21.4): if on [t0,t] a content's actual activity is at most X and its
trace for rate index l is zero at t0, D4 keeps that trace at most
X(1-exp(-λ_l(t-t0))); no noise enters traces. -/
theorem actual_trace_upper (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ) {t0 t X : ℝ}
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hr0 : mindTrace (G.state t0) i l = 0)
    (hx : ∀ s ∈ Icc t0 t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state t) i l ≤ X * (1 - Real.exp (-(G.data.rate l) * (t - t0))) := by
  set lr := G.data.rate l with hlr
  have hl0 : 0 ≤ lr := G.rate_nonneg l
  let f : ℝ → ℝ := fun s ↦ Real.exp (lr * (s - t0)) * (mindTrace (G.state s) i l - X)
  have hcont : Continuous (fun s ↦ mindTrace (G.state s) i l) :=
    (continuous_apply _).comp G.state.continuous
  have hfc : ContinuousOn f (Icc t0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (hcont.sub continuous_const)).continuousOn
  have hderiv (x : ℝ) (hx' : x ∈ interior (Icc t0 t)) :
      HasDerivWithinAt f (Real.exp (lr * (x - t0)) * (lr * (mindActivity (G.state x) i - X)))
        (interior (Icc t0 t)) x := by
    rw [interior_Icc] at hx'
    have hx0 : 0 < x := lt_of_le_of_lt h0 hx'.1
    have hr := (physicalGlobal_trace_derivative G x hx0.le i l).hasDerivAt (Ici_mem_nhds hx0)
    have he : HasDerivAt (fun s ↦ Real.exp (lr * (s - t0))) (Real.exp (lr * (x - t0)) * lr) x := by
      have h1 : HasDerivAt (fun s ↦ lr * (s - t0)) lr x := by
        simpa using ((hasDerivAt_id x).sub_const t0).const_mul lr
      exact h1.exp
    have hp := he.mul (hr.sub_const X)
    apply HasDerivAt.hasDerivWithinAt
    convert hp using 1
    ring
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t0 t) hfc hderiv (by
    intro x hx'
    rw [interior_Icc] at hx'
    have := hx x ⟨hx'.1.le, hx'.2.le⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith)))
  have hft := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul, hr0, zero_sub] at hft
  have hinv : Real.exp (-lr * (t - t0)) * Real.exp (lr * (t - t0)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hpos := Real.exp_pos (-lr * (t - t0))
  have h2 := mul_le_mul_of_nonneg_left hft hpos.le
  rw [← mul_assoc, hinv, one_mul] at h2
  linarith


/-- 05.21 (21.5): while a content's complete actual target is zero on
[t0,t1], its actual activity at every s there is x(t0)exp(-ν(s-t0)) plus the
exponentially filtered innovation increment M and filtered push increment K:
x(s)=x(t0)e^{-ν(s-t0)}+[M(s)-ν∫e^{-ν(s-u)}M]+[K(s)-ν∫e^{-ν(s-u)}K]. -/
theorem actual_zero_target_representation (G : PhysicalGlobalData N n T Λ) (d : Fin N)
    {t0 t1 : ℝ} (h0 : 0 ≤ t0)
    (htarget : ∀ s ∈ Icc t0 t1, normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) d = 0)
    (s : ℝ) (hs : s ∈ Icc t0 t1) :
    mindActivity (G.state s) d = mindActivity (G.state t0) d *
        Real.exp (-G.data.activity.ν * (s - t0)) +
      ((G.driver s.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d))) -
        G.data.activity.ν * ∫ u in t0..s, Real.exp (-G.data.activity.ν * (s - u)) *
          (G.driver u.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d)))) +
      ((G.realPush s d - G.realPush t0 d) -
        G.data.activity.ν * ∫ u in t0..s, Real.exp (-G.data.activity.ν * (s - u)) *
          (G.realPush u d - G.realPush t0 d)) := by
  set ν := G.data.activity.ν with hν
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl d) with ha
  set x : ℝ → ℝ := fun u ↦ mindActivity (G.state u) d with hx
  set M : ℝ → ℝ := fun u ↦ G.driver u.toNNReal a - G.driver t0.toNNReal a with hM
  set K : ℝ → ℝ := fun u ↦ G.realPush u d - G.realPush t0 d with hK
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hMc : Continuous M :=
    ((continuous_apply a).comp (G.driver.continuous.comp continuous_real_toNNReal)).sub
      continuous_const
  have hKc : Continuous K := ((continuous_apply d).comp G.realPush.continuous).sub continuous_const
  -- increment identity at any u in [t0,t1]
  have hrep (u : ℝ) (hu : u ∈ Icc t0 t1) :
      x u = (x t0 - ν * ∫ v in t0..u, x v) + M u + K u := by
    have e1 := physicalGlobal_coordinate_equation G u (h0.trans hu.1) (.inr (.inl d))
    have e0 := physicalGlobal_coordinate_equation G t0 h0 (.inr (.inl d))
    dsimp only at e1 e0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inl d)) le_rfl h0)
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inl d)) h0 hu.1)
    have hdrift : (∫ v in t0..u, assembledDrift G.data (G.input v) (G.pulse v) (G.state v)
        (.inr (.inl d))) = -ν * ∫ v in t0..u, x v := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hu.1] at hv
      change ν * (normalizedTarget G.data.activity.σ G.data.activity.g
        (assembledInputs G.data (G.input v) (G.pulse v) (G.state v)) d -
          mindActivity (G.state v) d) = -ν * x v
      rw [htarget v ⟨hv.1, hv.2.trans hu.2⟩]
      simp [hx]
    have hxu : x u = G.state u (.inr (.inl d)) := rfl
    have hxt : x t0 = G.state t0 (.inr (.inl d)) := rfl
    rw [hxu, hxt, e1, e0]
    simp only [hM, hK, ha]
    linarith [hsplit, hdrift]
  -- the weighted primitive
  set y : ℝ → ℝ := fun u ↦ x t0 - ν * ∫ v in t0..u, x v with hy
  have hyd (u : ℝ) : HasDerivAt y (-ν * x u) u := by
    have := ((hxc.integral_hasStrictDerivAt t0 u).hasDerivAt.const_mul ν).const_sub (x t0)
    simpa [hy] using this
  set φ : ℝ → ℝ := fun u ↦ Real.exp (ν * (u - t0)) * y u with hφ
  have hφd (u : ℝ) : HasDerivAt φ (Real.exp (ν * (u - t0)) * (ν * y u - ν * x u)) u := by
    have he : HasDerivAt (fun u ↦ Real.exp (ν * (u - t0))) (Real.exp (ν * (u - t0)) * ν) u := by
      have h1 : HasDerivAt (fun u ↦ ν * (u - t0)) ν u := by
        simpa using ((hasDerivAt_id u).sub_const t0).const_mul ν
      exact h1.exp
    convert he.mul (hyd u) using 1
    ring
  have hφc : Continuous (fun u ↦ Real.exp (ν * (u - t0)) * (ν * y u - ν * x u)) := by
    have hyc : Continuous y := continuous_iff_continuousAt.mpr
      (fun u ↦ (hyd u).continuousAt)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      continuous_const))).mul ((continuous_const.mul hyc).sub (continuous_const.mul hxc))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hφd u)
    (hφc.intervalIntegrable t0 s)
  have hcongr : (∫ u in t0..s, Real.exp (ν * (u - t0)) * (ν * y u - ν * x u)) =
      ∫ u in t0..s, -ν * (Real.exp (ν * (u - t0)) * (M u + K u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    have := hrep u ⟨hu.1, hu.2.trans hs.2⟩
    simp only [hy] at this ⊢
    rw [this]
    ring
  rw [hcongr] at hFTC
  have hφ0 : φ t0 = x t0 := by simp [hφ, hy]
  rw [hφ0] at hFTC
  -- solve for y s
  have hinv : Real.exp (-ν * (s - t0)) * Real.exp (ν * (s - t0)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hys : y s = x t0 * Real.exp (-ν * (s - t0)) -
      ν * ∫ u in t0..s, Real.exp (-ν * (s - u)) * (M u + K u) := by
    have h1 : φ s = Real.exp (ν * (s - t0)) * y s := rfl
    have hint : (∫ u in t0..s, Real.exp (-ν * (s - u)) * (M u + K u)) =
        Real.exp (-ν * (s - t0)) * ∫ u in t0..s, Real.exp (ν * (u - t0)) * (M u + K u) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext u
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hint, intervalIntegral.integral_const_mul] at *
    have h2 : y s = Real.exp (-ν * (s - t0)) * φ s := by
      rw [h1, ← mul_assoc, hinv, one_mul]
    rw [h2]
    have h3 : φ s = x t0 + -ν * ∫ u in t0..s, Real.exp (ν * (u - t0)) * (M u + K u) := by
      linarith
    rw [h3]
    ring
  have hxs := hrep s hs
  change x s = _
  rw [hxs]
  change y s + M s + K s = _
  rw [hys]
  have hsplitMK : (∫ u in t0..s, Real.exp (-ν * (s - u)) * (M u + K u)) =
      (∫ u in t0..s, Real.exp (-ν * (s - u)) * M u) +
        ∫ u in t0..s, Real.exp (-ν * (s - u)) * K u := by
    rw [← intervalIntegral.integral_add]
    · congr 1; funext u; ring
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).mul hMc).intervalIntegrable _ _
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).mul hKc).intervalIntegrable _ _
  rw [hsplitMK]
  simp only [hM, hK]
  ring


/-- 05.21 (21.5): with an innovation path M bounded by b on [t0,t], the
filtered increment M(t)-ν∫e^{-ν(t-u)}M(u)du is at most 2b in absolute value. -/
theorem filtered_increment_bound {ν t0 t b : ℝ} (hν : 0 < ν) (ht : t0 ≤ t) (M : ℝ → ℝ)
    (hMc : Continuous M) (hM : ∀ u ∈ Icc t0 t, |M u| ≤ b) :
    |M t - ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * M u| ≤ 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM t0 ⟨le_rfl, ht⟩)
  have hEc : Continuous (fun u ↦ Real.exp (-ν * (t - u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint : |∫ u in t0..t, Real.exp (-ν * (t - u)) * M u| ≤
      ∫ u in t0..t, Real.exp (-ν * (t - u)) * b := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    apply intervalIntegral.integral_mono_on ht ((hEc.mul hMc).abs.intervalIntegrable _ _)
      ((hEc.mul continuous_const).intervalIntegrable _ _)
    intro u hu
    change |Real.exp (-ν * (t - u)) * M u| ≤ Real.exp (-ν * (t - u)) * b
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM u hu) (Real.exp_pos _).le
  have hval : ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * b =
      b * (1 - Real.exp (-ν * (t - t0))) := by
    rw [intervalIntegral.integral_mul_const]
    linear_combination b * exp_decay_integral ν t0 t
  have he : 0 < Real.exp (-ν * (t - t0)) := Real.exp_pos _
  have hMt := hM t ⟨ht, le_rfl⟩
  have h1 : |ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * M u| ≤ b := by
    rw [abs_mul, abs_of_pos hν]
    calc ν * |∫ u in t0..t, Real.exp (-ν * (t - u)) * M u|
        ≤ ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * b := mul_le_mul_of_nonneg_left hint hν.le
      _ = b * (1 - Real.exp (-ν * (t - t0))) := hval
      _ ≤ b := by nlinarith
  calc |M t - ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * M u|
      ≤ |M t| + |ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * M u| := abs_sub _ _
    _ ≤ 2 * b := by linarith

/-- 05.21 (21.5): while a content's complete actual target is zero on
[t0,t1] and its accumulated activity innovation stays within b, its actual
activity stays within 4b of the decay curve x(t0)exp(-ν(t-t0)) throughout,
with reflection at the activity floor retained. -/
theorem actual_zero_target_decay (G : PhysicalGlobalData N n T Λ) (d : Fin N)
    {t0 t1 b : ℝ} (h0 : 0 ≤ t0)
    (htarget : ∀ s ∈ Icc t0 t1, normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) d = 0)
    (hnoise : ∀ s ∈ Icc t0 t1,
      |G.driver s.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d))| ≤ b)
    (t : ℝ) (ht : t ∈ Icc t0 t1) :
    |mindActivity (G.state t) d - mindActivity (G.state t0) d *
      Real.exp (-G.data.activity.ν * (t - t0))| ≤ 4 * b := by
  set ν := G.data.activity.ν with hνdef
  have hν : 0 < ν := G.data.activity.ν_pos
  have hb : 0 ≤ b := (abs_nonneg _).trans (hnoise t0 ⟨le_rfl, ht.1.trans ht.2⟩)
  set x : ℝ → ℝ := fun u ↦ mindActivity (G.state u) d with hx
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hxnn (u : ℝ) (hu : 0 ≤ u) : 0 ≤ x u := ((physicalGlobal_coordinate_fields G).2 u hu).1 d
  have hrefl := physicalGlobal_reflection_field G d
  set Mt : ℝ → ℝ := fun u ↦ G.driver u.toNNReal (.inr (.inl d)) -
    G.driver t0.toNNReal (.inr (.inl d)) with hMt
  have hMc : Continuous Mt :=
    ((continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)).sub
      continuous_const
  set Kt : ℝ → ℝ := fun u ↦ G.realPush u d - G.realPush t0 d with hKt
  have hKc : Continuous Kt := ((continuous_apply d).comp G.realPush.continuous).sub
    continuous_const
  have hrep := actual_zero_target_representation G d h0 htarget t ht
  have hN := filtered_increment_bound hν ht.1 Mt hMc (fun u hu ↦ hnoise u ⟨hu.1, hu.2.trans ht.2⟩)
  have hEc : Continuous (fun u ↦ Real.exp (-ν * (t - u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  -- the filtered push is nonnegative
  have hKmono (u : ℝ) (hu : u ∈ Icc t0 t) : 0 ≤ Kt u ∧ Kt u ≤ Kt t := by
    have hm := hrefl.2.2.1
    constructor
    · have := hm (show t0 ∈ Ici (0:ℝ) from h0) (show u ∈ Ici (0:ℝ) from h0.trans hu.1) hu.1
      simp only [hKt]
      linarith
    · have := hm (show u ∈ Ici (0:ℝ) from h0.trans hu.1)
        (show t ∈ Ici (0:ℝ) from h0.trans ht.1) hu.2
      simp only [hKt]
      linarith
  have hRnn : 0 ≤ Kt t - ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt u := by
    have hle : (∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt u) ≤
        ∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt t := by
      apply intervalIntegral.integral_mono_on ht.1 ((hEc.mul hKc).intervalIntegrable _ _)
        ((hEc.mul continuous_const).intervalIntegrable _ _)
      intro u hu
      exact mul_le_mul_of_nonneg_left (hKmono u hu).2 (Real.exp_pos _).le
    have hval : ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt t =
        Kt t * (1 - Real.exp (-ν * (t - t0))) := by
      rw [intervalIntegral.integral_mul_const]
      linear_combination Kt t * exp_decay_integral ν t0 t
    have hK0 := (hKmono t ⟨ht.1, le_rfl⟩).1
    have he := Real.exp_pos (-ν * (t - t0))
    nlinarith [mul_le_mul_of_nonneg_left hle hν.le]
  have hlower : -(2 * b) ≤ x t - x t0 * Real.exp (-ν * (t - t0)) := by
    have := (abs_le.mp hN).1
    change x t = _ at hrep
    simp only [hMt, hKt] at this hRnn
    linarith
  -- upper bound: restart at the last floor contact, if any
  have hupper : x t - x t0 * Real.exp (-ν * (t - t0)) ≤ 4 * b := by
    have hx0e : 0 ≤ x t0 * Real.exp (-ν * (t - t0)) :=
      mul_nonneg (hxnn t0 h0) (Real.exp_pos _).le
    set Z := Icc t0 t ∩ x ⁻¹' Iic 0 with hZ
    by_cases hZe : Z.Nonempty
    · have hZc : IsClosed Z := hxc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
      have hZb : BddAbove Z := ⟨t, fun u hu ↦ hu.1.2⟩
      set τ := sSup Z with hτ
      have hτZ : τ ∈ Z := hZc.csSup_mem hZe hZb
      have hτ0 : t0 ≤ τ := hτZ.1.1
      have hτt : τ ≤ t := hτZ.1.2
      have hxτ : x τ = 0 := le_antisymm hτZ.2 (hxnn τ (h0.trans hτ0))
      have hpos (u : ℝ) (hu : u ∈ Ioc τ t) : 0 < x u := by
        by_contra hn
        rw [not_lt] at hn
        have : u ≤ τ := le_csSup hZb ⟨⟨hτ0.trans hu.1.le, hu.2⟩, hn⟩
        linarith [hu.1]
      -- the push is constant on [τ,t]
      have hflat (u : ℝ) (hu : u ∈ Ioc τ t) : G.realPush u d = G.realPush t d :=
        hrefl.2.2.2 u t (h0.trans (hτ0.trans hu.1.le)) hu.2
          (fun v hv ↦ hpos v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
      have hpτ : G.realPush τ d = G.realPush t d := by
        rcases eq_or_lt_of_le hτt with he | hlt
        · rw [he]
        · have hcont : ContinuousWithinAt (fun u ↦ G.realPush u d) (Ioi τ) τ :=
            ((continuous_apply d).comp G.realPush.continuous).continuousWithinAt
          have hlim : Filter.Tendsto (fun u ↦ G.realPush u d) (nhdsWithin τ (Ioi τ))
              (nhds (G.realPush t d)) := by
            apply tendsto_const_nhds.congr'
            filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
            exact (hflat u ⟨hu.1, hu.2.le⟩).symm
          exact tendsto_nhds_unique hcont hlim
      have hconst (u : ℝ) (hu : u ∈ Icc τ t) : G.realPush u d = G.realPush τ d := by
        rcases eq_or_lt_of_le hu.1 with he | hlt
        · rw [he]
        · rw [hflat u ⟨hlt, hu.2⟩, hpτ]
      have htargetτ : ∀ s ∈ Icc τ t1, normalizedTarget G.data.activity.σ G.data.activity.g
          (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) d = 0 :=
        fun s hs ↦ htarget s ⟨hτ0.trans hs.1, hs.2⟩
      have hrepτ := actual_zero_target_representation G d (h0.trans hτ0) htargetτ t
        ⟨hτt, ht.2⟩
      set Mτ : ℝ → ℝ := fun u ↦ G.driver u.toNNReal (.inr (.inl d)) -
        G.driver τ.toNNReal (.inr (.inl d)) with hMτ
      have hMτc : Continuous Mτ :=
        ((continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)).sub
          continuous_const
      have hMτb (u : ℝ) (hu : u ∈ Icc τ t) : |Mτ u| ≤ 2 * b := by
        have h1 := hnoise u ⟨hτ0.trans hu.1, hu.2.trans ht.2⟩
        have h2 := hnoise τ ⟨hτ0, hτt.trans ht.2⟩
        have : Mτ u = (G.driver u.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d)))
            - (G.driver τ.toNNReal (.inr (.inl d)) - G.driver t0.toNNReal (.inr (.inl d))) := by
          simp only [hMτ]; ring
        rw [this]
        exact (abs_sub _ _).trans (by linarith)
      have hNτ := filtered_increment_bound hν hτt Mτ hMτc hMτb
      have hKzero : (G.realPush t d - G.realPush τ d) - ν * ∫ u in τ..t,
          Real.exp (-ν * (t - u)) * (G.realPush u d - G.realPush τ d) = 0 := by
        have hint : (∫ u in τ..t, Real.exp (-ν * (t - u)) * (G.realPush u d - G.realPush τ d)) =
            0 := by
          rw [← intervalIntegral.integral_zero (a := τ) (b := t)]
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hτt] at hu
          simp [hconst u hu]
        rw [hint, hpτ]
        ring
      change x t = _ at hrepτ
      rw [show mindActivity (G.state τ) d = 0 from hxτ, zero_mul, zero_add, hKzero,
        add_zero] at hrepτ
      have := (abs_le.mp hNτ).2
      simp only [hMτ] at this
      linarith
    · have hall (u : ℝ) (hu : u ∈ Icc t0 t) : 0 < x u := by
        by_contra hn
        rw [not_lt] at hn
        exact hZe ⟨u, hu, hn⟩
      have hflat0 (u : ℝ) (hu : u ∈ Icc t0 t) : G.realPush u d = G.realPush t0 d :=
        (hrefl.2.2.2 t0 u h0 hu.1 (fun v hv ↦ hall v ⟨hv.1, hv.2.trans hu.2⟩)).symm
      have hKzero : Kt t - ν * ∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt u = 0 := by
        have hint : (∫ u in t0..t, Real.exp (-ν * (t - u)) * Kt u) = 0 := by
          rw [← intervalIntegral.integral_zero (a := t0) (b := t)]
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le ht.1] at hu
          simp [hKt, hflat0 u hu]
        rw [hint]
        simp [hKt, hflat0 t ⟨ht.1, le_rfl⟩]
      change x t = _ at hrep
      simp only [hKt] at hKzero
      rw [hKzero, add_zero] at hrep
      have := (abs_le.mp hN).2
      simp only [hMt] at this
      linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩


/-- 05.21 (21.5): the comparison trace of rate λ driven by the activity
x0·exp(-ν τ) from trace r0 after elapsed time τ: r0e^{-λτ}+λx0(e^{-ντ}-e^{-λτ})/(λ-ν)
for λ≠ν, and r0e^{-λτ}+λx0τe^{-λτ} for λ=ν. -/
def traceDecay (lr ν r0 x0 τ : ℝ) : ℝ :=
  if lr = ν then r0 * Real.exp (-lr * τ) + lr * x0 * τ * Real.exp (-lr * τ)
  else r0 * Real.exp (-lr * τ) + lr * x0 * (Real.exp (-ν * τ) - Real.exp (-lr * τ)) / (lr - ν)

/-- 05.21 (21.5): the comparison trace solves D4 with the decaying comparison
activity, τ ↦ λ(x0·e^{-ντ}-traceDecay), in both the equal and unequal rate cases. -/
theorem traceDecay_deriv (lr ν r0 x0 τ : ℝ) :
    HasDerivAt (traceDecay lr ν r0 x0) (lr * (x0 * Real.exp (-ν * τ) -
      traceDecay lr ν r0 x0 τ)) τ := by
  by_cases he : lr = ν
  · subst he
    have hfun : traceDecay lr lr r0 x0 = fun τ ↦ r0 * Real.exp (-lr * τ) +
        lr * x0 * τ * Real.exp (-lr * τ) := by
      funext τ; simp [traceDecay]
    rw [hfun]
    have h1 : HasDerivAt (fun τ ↦ Real.exp (-lr * τ)) (Real.exp (-lr * τ) * (-lr)) τ := by
      have := ((hasDerivAt_id τ).const_mul (-lr)).exp
      simpa using this
    have h2 := (h1.const_mul r0).add (((hasDerivAt_id τ).const_mul (lr * x0)).mul h1)
    convert h2 using 1
    · funext τ; simp only [Pi.add_apply, Pi.mul_apply, id]
    · simp only [id]; ring
  · have hfun : traceDecay lr ν r0 x0 = fun τ ↦ r0 * Real.exp (-lr * τ) +
        lr * x0 * (Real.exp (-ν * τ) - Real.exp (-lr * τ)) / (lr - ν) := by
      funext τ; simp [traceDecay, he]
    rw [hfun]
    exact fading_trace_solves he r0 x0 τ

/-- 05.21 (21.5): if on [t0,t1] a content's actual activity stays within e of
x0·exp(-ν(t-t0)), each of its traces stays within e(1-exp(-λ(t-t0))) of the
comparison trace traceDecay started from its own value at t0; traces carry
no innovation. -/
theorem actual_trace_decay (G : PhysicalGlobalData N n T Λ) (d : Fin N) (l : Λ)
    {t0 t1 e : ℝ} (h0 : 0 ≤ t0)
    (hx : ∀ u ∈ Icc t0 t1, |mindActivity (G.state u) d - mindActivity (G.state t0) d *
      Real.exp (-G.data.activity.ν * (u - t0))| ≤ e)
    (t : ℝ) (ht : t ∈ Icc t0 t1) :
    |mindTrace (G.state t) d l - traceDecay (G.data.rate l) G.data.activity.ν
      (mindTrace (G.state t0) d l) (mindActivity (G.state t0) d) (t - t0)| ≤
      e * (1 - Real.exp (-(G.data.rate l) * (t - t0))) := by
  set lr := G.data.rate l with hlr
  set ν := G.data.activity.ν with hν
  set r0 := mindTrace (G.state t0) d l with hr0
  set x0 := mindActivity (G.state t0) d with hx0
  have hl0 : 0 ≤ lr := G.rate_nonneg l
  set r : ℝ → ℝ := fun u ↦ mindTrace (G.state u) d l with hr
  have hrc : Continuous r := (continuous_apply _).comp G.state.continuous
  set rb : ℝ → ℝ := fun u ↦ traceDecay lr ν r0 x0 (u - t0) with hrb
  have hrbd (u : ℝ) : HasDerivAt rb (lr * (x0 * Real.exp (-ν * (u - t0)) - rb u)) u := by
    have h := (traceDecay_deriv lr ν r0 x0 (u - t0)).comp u ((hasDerivAt_id u).sub_const t0)
    rw [mul_one] at h
    exact h
  have hrbc : Continuous rb := continuous_iff_continuousAt.mpr (fun u ↦ (hrbd u).continuousAt)
  have hEd (u : ℝ) : HasDerivAt (fun u ↦ Real.exp (lr * (u - t0))) (Real.exp (lr * (u - t0)) * lr)
      u := by
    have h1 : HasDerivAt (fun u ↦ lr * (u - t0)) lr u := by
      simpa using ((hasDerivAt_id u).sub_const t0).const_mul lr
    exact h1.exp
  have hEc : Continuous (fun u ↦ Real.exp (lr * (u - t0))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hrd (u : ℝ) (hu : t0 < u) : HasDerivAt r (lr * (mindActivity (G.state u) d - r u)) u :=
    (physicalGlobal_trace_derivative G u (h0.trans hu.le) d l).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt h0 hu))
  have hrb0 : rb t0 = r0 := by simp [hrb, traceDecay]
  -- the two monotone envelopes
  let fp : ℝ → ℝ := fun u ↦ Real.exp (lr * (u - t0)) * (r u - rb u) -
    e * (Real.exp (lr * (u - t0)) - 1)
  let fm : ℝ → ℝ := fun u ↦ Real.exp (lr * (u - t0)) * (r u - rb u) +
    e * (Real.exp (lr * (u - t0)) - 1)
  have hcp : ContinuousOn fp (Icc t0 t) :=
    ((hEc.mul (hrc.sub hrbc)).sub (continuous_const.mul (hEc.sub continuous_const))).continuousOn
  have hcm : ContinuousOn fm (Icc t0 t) :=
    ((hEc.mul (hrc.sub hrbc)).add (continuous_const.mul (hEc.sub continuous_const))).continuousOn
  have hdiff (u : ℝ) (hu : t0 < u) :
      HasDerivAt (fun u ↦ Real.exp (lr * (u - t0)) * (r u - rb u))
        (Real.exp (lr * (u - t0)) * lr * (mindActivity (G.state u) d - x0 *
          Real.exp (-ν * (u - t0)))) u := by
    convert (hEd u).mul ((hrd u hu).sub (hrbd u)) using 1
    simp only [Pi.sub_apply]
    ring
  have hfp := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t0 t) hcp
    (f' := fun u ↦ Real.exp (lr * (u - t0)) * lr * (mindActivity (G.state u) d - x0 *
      Real.exp (-ν * (u - t0))) - e * (Real.exp (lr * (u - t0)) * lr))
    (by
      intro u hu
      rw [interior_Icc] at hu
      exact ((hdiff u hu.1).sub (((hEd u).sub_const 1).const_mul e)).hasDerivWithinAt)
    (by
      intro u hu
      rw [interior_Icc] at hu
      have hb := (abs_le.mp (hx u ⟨hu.1.le, hu.2.le.trans ht.2⟩)).2
      have hE := Real.exp_pos (lr * (u - t0))
      nlinarith [mul_nonneg hE.le hl0])
  have hfm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t0 t) hcm
    (f' := fun u ↦ Real.exp (lr * (u - t0)) * lr * (mindActivity (G.state u) d - x0 *
      Real.exp (-ν * (u - t0))) + e * (Real.exp (lr * (u - t0)) * lr))
    (by
      intro u hu
      rw [interior_Icc] at hu
      exact ((hdiff u hu.1).add (((hEd u).sub_const 1).const_mul e)).hasDerivWithinAt)
    (by
      intro u hu
      rw [interior_Icc] at hu
      have hb := (abs_le.mp (hx u ⟨hu.1.le, hu.2.le.trans ht.2⟩)).1
      have hE := Real.exp_pos (lr * (u - t0))
      nlinarith [mul_nonneg hE.le hl0])
  have h1 := hfp ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have h2 := hfm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [fp, fm, sub_self, mul_zero, Real.exp_zero, one_mul, hrb0] at h1 h2
  replace h1 : Real.exp (lr * (t - t0)) * (r t - rb t) -
      e * (Real.exp (lr * (t - t0)) - 1) ≤ 0 := by
    linarith
  replace h2 : 0 ≤ Real.exp (lr * (t - t0)) * (r t - rb t) +
      e * (Real.exp (lr * (t - t0)) - 1) := by
    linarith
  have hinv : Real.exp (-lr * (t - t0)) * Real.exp (lr * (t - t0)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hpos := Real.exp_pos (-lr * (t - t0))
  have k1 := mul_le_mul_of_nonneg_left h1 hpos.le
  have k2 := mul_le_mul_of_nonneg_left h2 hpos.le
  have expand (A : ℝ) : Real.exp (-lr * (t - t0)) * (Real.exp (lr * (t - t0)) * A) = A := by
    rw [← mul_assoc, hinv, one_mul]
  have e1 : Real.exp (-lr * (t - t0)) * (Real.exp (lr * (t - t0)) * (r t - rb t) -
      e * (Real.exp (lr * (t - t0)) - 1)) = (r t - rb t) - e * (1 - Real.exp (-lr * (t - t0))) := by
    rw [mul_sub, expand]
    have : Real.exp (-lr * (t - t0)) * (e * (Real.exp (lr * (t - t0)) - 1)) =
        e * (1 - Real.exp (-lr * (t - t0))) := by
      rw [mul_comm e, ← mul_assoc, mul_sub, hinv, mul_one]; ring
    rw [this]
  have e2 : Real.exp (-lr * (t - t0)) * (Real.exp (lr * (t - t0)) * (r t - rb t) +
      e * (Real.exp (lr * (t - t0)) - 1)) = (r t - rb t) + e * (1 - Real.exp (-lr * (t - t0))) := by
    rw [mul_add, expand]
    have : Real.exp (-lr * (t - t0)) * (e * (Real.exp (lr * (t - t0)) - 1)) =
        e * (1 - Real.exp (-lr * (t - t0))) := by
      rw [mul_comm e, ← mul_assoc, mul_sub, hinv, mul_one]; ring
    rw [this]
  rw [e1, mul_zero] at k1
  rw [e2, mul_zero] at k2
  change |r t - rb t| ≤ _
  rw [show -(G.data.rate l) * (t - t0) = -lr * (t - t0) from rfl]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end MindFormal
