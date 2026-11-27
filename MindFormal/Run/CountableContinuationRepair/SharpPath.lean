import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Pathwise native equations for the ordinary activity-floor branch of RP9.
There is no noise-index parameter or solver in this contract. The original
complete history discharges it; probability is proved separately from rows. -/
structure SharpPath (N n : ℕ) (T Λ : Type*) [Fintype T] [Fintype Λ] where
  data : MindDriftData (Fin N) n T Λ
  state : C(ℝ, MindState (Fin N) n T Λ)
  input : ℝ → Fin N → ℝ
  pulse : ℝ → Fin N → ℝ
  driver : ℝ≥0 → MindState (Fin N) n T Λ
  realPush : C(ℝ, Fin N → ℝ)
  physical : ∀ t, PhysicalMindState (state t)
  rate_nonneg : ∀ l, 0 ≤ data.rate l
  input_nonneg : ∀ t, 0 ≤ input t
  pulse_mem : ∀ t j, pulse t j ∈ ({0, 1} : Set ℝ)
  driver_zero : driver 0 = 0
  driver_trace : ∀ t i l, mindTrace (driver t) i l = 0
  drift_integrable : ∀ (j : CoordinateIndex (Fin N) n T Λ) {a b : ℝ},
    0 ≤ a → a ≤ b → IntervalIntegrable
      (fun s ↦ assembledDrift data (input s) (pulse s) (state s) j) volume a b
  increment : ∀ (j : CoordinateIndex (Fin N) n T Λ), mindFloor j = false →
    ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → state b j - state a j =
      (∫ s in a..b, assembledDrift data (input s) (pulse s) (state s) j) +
        (driver b.toNNReal j - driver a.toNNReal j)
  activity_increment_raw : ∀ (i : Fin N) {a b : ℝ}, 0 ≤ a → a ≤ b →
    mindActivity (state b) i - mindActivity (state a) i =
      (∫ s in a..b, data.activity.ν *
        (normalizedTarget data.activity.σ data.activity.g
          (assembledInputs data (input s) (pulse s) (state s)) i - mindActivity (state s) i)) +
      (driver b.toNNReal (.inr (.inl i)) - driver a.toNNReal (.inr (.inl i))) +
      (realPush b i - realPush a i)
  reflection_field : ∀ i, realPush 0 i = 0 ∧
    ContinuousOn (fun t ↦ realPush t i) (Ici 0) ∧
    MonotoneOn (fun t ↦ realPush t i) (Ici 0) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      (∀ t ∈ Icc a b, 0 < mindActivity (state t) i) → realPush a i = realPush b i

/-- 02.20: content i's complete target on the run at real time s, with the run's own input, native
focus pulse, links, values and traces. -/
def SharpPath.target (G : SharpPath N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) i

/-- 02.20 (RP5): the exponential convolution of content i's own actual target from its start. -/
def SharpPath.targetConv (G : SharpPath N n T Λ) (i : Fin N) (t : ℝ) : ℝ :=
  expConv G.data.activity.ν (mindActivity (G.state 0) i) (G.target i) t

theorem SharpPath.target_bounds (G : SharpPath N n T Λ) (i : Fin N) (s : ℝ) :
    0 ≤ G.target i s ∧ G.target i s < 1 - G.data.activity.g :=
  assembledTarget_bounds _ _ _ _ i

theorem SharpPath.target_integrable (G : SharpPath N n T Λ) (i : Fin N)
    {b : ℝ} (hb : 0 ≤ b) : IntervalIntegrable (G.target i) volume 0 b := by
  have hd := G.drift_integrable (.inr (.inl i)) le_rfl hb
  have hx : IntervalIntegrable (fun s ↦ mindActivity (G.state s) i) volume 0 b :=
    ((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _
  have hν : G.data.activity.ν ≠ 0 := G.data.activity.ν_pos.ne'
  have heq : G.target i = fun s ↦ G.data.activity.ν⁻¹ *
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)) +
        mindActivity (G.state s) i := by
    funext s
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, SharpPath.target]
    field_simp
    ring
  rw [heq]
  exact (hd.const_mul _).add hx

theorem SharpPath.activity_increment (G : SharpPath N n T Λ) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mindActivity (G.state b) i - mindActivity (G.state a) i =
      (∫ s in a..b, G.data.activity.ν * (G.target i s - mindActivity (G.state s) i)) +
      (G.driver b.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) +
      (G.realPush b i - G.realPush a i) := G.activity_increment_raw i ha hab

/-- 02.20 (RP5): the convolution of a target below 1 − g from x₀ stays at most max(x₀, 1 − g). -/
theorem SharpPath.targetConv_le (G : SharpPath N n T Λ) (i : Fin N) {t : ℝ}
    (ht : 0 ≤ t) :
    G.targetConv i t ≤ max (mindActivity (G.state 0) i) (1 - G.data.activity.g) := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set M := max (mindActivity (G.state 0) i) (1 - G.data.activity.g)
  unfold SharpPath.targetConv
  rw [expConv_eq]
  have hint : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * G.target i w ≤
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * M := by
    apply intervalIntegral.integral_mono_on ht
    · exact (G.target_integrable i ht).continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w)) * M).intervalIntegrable _ _
    · intro w _
      exact mul_le_mul_of_nonneg_left ((G.target_bounds i w).2.le.trans (le_max_right _ _))
        (Real.exp_pos _).le
  have hexp : ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * M = M * (1 - Real.exp (-ν * t)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ w ∈ uIcc (0:ℝ) t, HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)) / ν)
        (Real.exp (-ν * (t - w))) w := by
      intro w _
      have h1 : HasDerivAt (fun w ↦ -ν * (t - w)) ν w := by
        have := ((hasDerivAt_id w).const_sub t).const_mul (-ν)
        simpa using this
      have h2 := h1.exp.div_const ν
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp
  have he0 : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hx0 : mindActivity (G.state 0) i ≤ M := le_max_left _ _
  nlinarith [mul_le_mul_of_nonneg_left hint hν.le]

/-- The RP7 trace bound after a nonnegative cut, with its original D4 equation
and zero trace innovation. This extends the original proof in place. -/
theorem SharpPath.trace_le_from (G : SharpPath N n T Λ)
    {a t X Xr : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state a) i l ≤ Xr)
    (hx : ∀ s ∈ Icc a t, ∀ i, mindActivity (G.state s) i ≤ X) (i : Fin N) (l : Λ) :
    mindTrace (G.state t) i l ≤ Xr := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ mindTrace (G.state s) i l - Xr)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (((continuous_apply _).comp G.state.continuous).sub continuous_const).continuousOn
    (G.drift_integrable _ ha ht) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := G.increment (.inr (.inr (.inr (i, l)))) rfl
        (ha.trans ha'.1) ha'.2
      have hd0 (u : ℝ) : G.driver u.toNNReal (.inr (.inr (.inr (i, l)))) = 0 :=
        G.driver_trace u.toNNReal i l
      rw [hd0, hd0] at hinc
      change mindTrace (G.state t) i l - mindTrace (G.state a') i l = _ at hinc
      simp only [sub_zero, add_zero] at hinc ⊢
      linarith)
    (fun s hs hpos ↦ by
      simp only [assembledDrift, Sum.elim_inr]
      have := hx s hs i
      have hr := G.rate_nonneg l
      nlinarith)
    (sub_nonpos.mpr (hr0 i l))
  simpa using hw

/-- 02.20 (RP7): with activity at most X ≤ X_r on [0,t] and the start's traces at most X_r, D4 keeps
every trace in [0,X_r] through t; traces carry no innovation. -/
theorem SharpPath.trace_le (G : SharpPath N n T Λ) {t X Xr : ℝ} (ht : 0 ≤ t)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity (G.state s) i ≤ X) (i : Fin N) (l : Λ) :
    mindTrace (G.state t) i l ≤ Xr :=
  G.trace_le_from le_rfl ht hXr hr0 hx i l


/-- 02.20 (RP5), THE CORRIDOR THAT KEEPS REFLECTION. If content i's innovation stays within ϖ in
absolute value on [0,t1], its activity stays within 2ϖ of the exponential convolution of its own
actual target there: |x_i(t) − m_i(t)| ≤ 2ϖ. -/
theorem SharpPath.activity_near_targetConv (G : SharpPath N n T Λ) (i : Fin N)
    {t1 ϖ : ℝ} (hξ : ∀ s ∈ Icc 0 t1, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖ) :
    ∀ t ∈ Icc 0 t1, |mindActivity (G.state t) i - G.targetConv i t| ≤ 2 * ϖ := by
  set ν := G.data.activity.ν with hνdef
  have hν : 0 < ν := G.data.activity.ν_pos
  set x : ℝ → ℝ := fun s ↦ mindActivity (G.state s) i with hx
  set m : ℝ → ℝ := G.targetConv i with hm
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inl i)) with hξdef
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hxnn (s : ℝ) : 0 ≤ x s := (G.physical s).1 i
  have hrefl := G.reflection_field i
  intro t ht
  have hTint := G.target_integrable i ht.1
  obtain ⟨hmac, hmeq0⟩ := expConv_integral (ν := ν) (x₀ := mindActivity (G.state 0) i) ht.1 hTint
  have hmeq : ∀ a t', 0 ≤ a → a ≤ t' → t' ≤ t →
      m t' - m a = ∫ w in a..t', ν * (G.target i w - m w) := hmeq0
  have hmc : ContinuousOn m (Icc 0 t) := by
    have := hmac.continuousOn
    rwa [uIcc_of_le ht.1] at this
  have hm0 : m 0 = x 0 := expConv_zero _ _ _
  have hmnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ m s := by
    simp only [hm, SharpPath.targetConv, expConv]
    apply mul_nonneg (Real.exp_pos _).le
    have h1 : 0 ≤ ∫ w in (0:ℝ)..s, Real.exp (ν * w) * G.target i w :=
      intervalIntegral.integral_nonneg hs fun w _ ↦
        mul_nonneg (Real.exp_pos _).le (G.target_bounds i w).1
    have := hxnn 0
    positivity
  have hxint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ ν * (G.target i s - x s)) volume a b := by
    have := G.drift_integrable (.inr (.inl i)) ha hab
    exact this
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : uIcc a b ⊆ uIcc 0 t := by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc ha hb
  have hmint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (fun s ↦ ν * (G.target i s - m s)) volume a b := by
    refine ((hTint.mono_set (hsub ha hab hb)).sub ?_).const_mul ν
    exact (hmc.mono (by rw [← uIcc_of_le ht.1]; exact hsub ha hab hb)).intervalIntegrable
  have hD (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (fun s ↦ -ν * (x s - m s)) volume a b := by
    refine ((hxc.continuousOn.sub (hmc.mono ?_)).const_mul (-ν)).intervalIntegrable_of_Icc hab
    exact Icc_subset_Icc ha hb
  have hpush_flat (a : ℝ) (ha : a ∈ Icc 0 t) (hpos : ∀ s ∈ Ioc a t, 0 < x s) :
      G.realPush a i = G.realPush t i := by
    rcases eq_or_lt_of_le ha.2 with he | hlt
    · rw [he]
    · have hflat (u : ℝ) (hu : u ∈ Ioc a t) : G.realPush u i = G.realPush t i :=
        hrefl.2.2.2 u t (ha.1.trans hu.1.le) hu.2
          (fun v hv ↦ hpos v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
      have hcont : ContinuousWithinAt (fun u ↦ G.realPush u i) (Ioi a) a :=
        ((continuous_apply i).comp G.realPush.continuous).continuousWithinAt
      have hlim : Filter.Tendsto (fun u ↦ G.realPush u i) (nhdsWithin a (Ioi a))
          (nhds (G.realPush t i)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
        exact (hflat u ⟨hu.1, hu.2.le⟩).symm
      exact tendsto_nhds_unique hcont hlim
  have hupper : x t - m t ≤ 2 * ϖ := by
    have hw := barrier_upper_le ht.1 (fun s ↦ x s - m s) (fun s ↦ -ν * (x s - m s)) (fun _ ↦ 0) ξ
      (hxc.continuousOn.sub hmc) (hD 0 t le_rfl ht.1 le_rfl) intervalIntegrable_const
      (fun _ _ ↦ le_rfl) (fun s hs ↦ hξ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun a ha hpos ↦ by
        have hxpos (s : ℝ) (hs : s ∈ Ioc a t) : 0 < x s := by
          have := hpos s hs
          have := hmnn s (ha.1.trans hs.1.le)
          linarith
        have hinc := G.activity_increment i ha.1 ha.2
        have hpa := hpush_flat a ha hxpos
        have hma := hmeq a t ha.1 ha.2 le_rfl
        have hs1 := intervalIntegral.integral_sub (hxint a t ha.1 ha.2) (hmint a t ha.1 ha.2 le_rfl)
        have hcomb : (∫ s in a..t, -ν * (x s - m s)) =
            (∫ s in a..t, ν * (G.target i s - x s)) - ∫ s in a..t, ν * (G.target i s - m s) := by
          rw [← hs1]; congr 1; funext s; ring
        change x t - x a = _ at hinc
        rw [hpa] at hinc
        rw [hcomb]
        linarith)
      (fun s _ hpos ↦ by nlinarith) (by simp [hm0])
    simpa using hw
  have hlower : m t - x t ≤ 2 * ϖ := by
    have hw := barrier_upper_le ht.1 (fun s ↦ m s - x s) (fun s ↦ -ν * (m s - x s)) (fun _ ↦ 0)
      (fun s ↦ -ξ s) (hmc.sub hxc.continuousOn)
      (by
        have := hD 0 t le_rfl ht.1 le_rfl
        have h2 := this.neg
        refine h2.congr ?_
        intro s _
        simp only [Pi.neg_apply]
        ring)
      intervalIntegrable_const (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by rw [abs_neg]; exact hξ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun a ha _ ↦ by
        have hinc := G.activity_increment i ha.1 ha.2
        have hma := hmeq a t ha.1 ha.2 le_rfl
        have hpush : G.realPush a i ≤ G.realPush t i :=
          hrefl.2.2.1 (mem_Ici.mpr ha.1) (mem_Ici.mpr (ha.1.trans ha.2)) ha.2
        have hs1 := intervalIntegral.integral_sub (hmint a t ha.1 ha.2 le_rfl) (hxint a t ha.1 ha.2)
        have hcomb : (∫ s in a..t, -ν * (m s - x s)) =
            (∫ s in a..t, ν * (G.target i s - m s)) - ∫ s in a..t, ν * (G.target i s - x s) := by
          rw [← hs1]; congr 1; funext s; ring
        change x t - x a = _ at hinc
        rw [hcomb]
        linarith)
      (fun s _ hpos ↦ by nlinarith) (by simp [hm0])
    simpa using hw
  rw [abs_le]
  constructor <;> linarith

/-- A nonreflecting coordinate's full drift bound on any nonnegative
window bounds its increment, with its original restarted innovation. -/
theorem SharpPath.coord_bound_from (G : SharpPath N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hK : ∀ s ∈ Ioo a t, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j| ≤ K) :
    |G.state t j-G.state a j| ≤ K*(t-a)+|G.driver t.toNNReal j-G.driver a.toNNReal j| := by
  rw [G.increment j hj ha hat]
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by rw [ae_iff]; simp
  have hI : ‖∫ s in a..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j‖ ≤
      K*|t-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hne] with s hst hs
    rw [uIoc_of_le hat] at hs
    exact hK s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hat)] at hI
  exact (abs_add_le _ _).trans (add_le_add hI le_rfl)

/-- 02.20 (RP7): a relation, value or trace coordinate moves from its start by at most K·t plus its
own innovation, when its complete drift is at most K in absolute value inside (0,t). -/
theorem SharpPath.coord_bound (G : SharpPath N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false) {t K : ℝ} (ht : 0 ≤ t)
    (hK : ∀ s ∈ Ioo 0 t, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j| ≤ K) :
    |G.state t j - G.state 0 j| ≤ K * t + |G.driver t.toNNReal j| := by
  simpa only [sub_zero, Real.toNNReal_zero, G.driver_zero, Pi.zero_apply] using
    G.coord_bound_from j hj le_rfl ht hK

/-- 02.20 (RP7), THE BOX CLOSES. On [0,t₁] ⊆ [0,H], let the run's input stay in a region U, each
activity, link and value innovation stay within ϖ_x, ϖ_W, ϖ_v, the trace rates be at most λ_*, and
K_W, K_v ≥ 0 bound the absolute II and III drift coordinates on the box (activities in [0,X], traces
in [0,X_r], links within ρ_W and values within ρ_v of the start's) at every input of the region and
every binary focus. If the start's traces are at most X_r ≥ X and the closure inequalities K_W·H +
ϖ_W < ρ_W, K_v·H + ϖ_v < ρ_v and max(x_i(0), 1 − g) + 2ϖ_x ≤ X hold, the run stays in the box
through t₁, with activity at most max(x_i(0), 1 − g) + 2ϖ_x, links within K_W·t + ϖ_W, values within
K_v·t + ϖ_v and traces within min(X_r, λ_*X_r t) of the start. -/
theorem SharpPath.box_closure (G : SharpPath N n T Λ)
    {t1 H X Xr ρW ρv KW Kv ϖx ϖW ϖv lam : ℝ} {Ureg : Set (Fin N → ℝ)} (ht1H : t1 ≤ H)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (hlam : ∀ l, G.data.rate l ≤ lam) (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hU : ∀ s ∈ Icc 0 t1, G.input s ∈ Ureg)
    (hKW : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift G.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift G.data u q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hξx : ∀ s ∈ Icc 0 t1, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖx)
    (hξW : ∀ s ∈ Icc 0 t1, ∀ i j, |G.driver s.toNNReal (.inl (i, j))| ≤ ϖW)
    (hξv : ∀ s ∈ Icc 0 t1, ∀ i b τ, |G.driver s.toNNReal (.inr (.inr (.inl (i, b, τ))))| ≤ ϖv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx ≤ X) :
    ∀ t ∈ Icc 0 t1, InCorridorBox (G.state 0) X Xr ρW ρv (G.state t) ∧
      (∀ i, mindActivity (G.state t) i ≤
        max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx) ∧
      (∀ i j, |mindRelation (G.state t) i j - mindRelation (G.state 0) i j| ≤ KW * t + ϖW) ∧
      (∀ i b τ, |mindValue (G.state t) i b τ - mindValue (G.state 0) i b τ| ≤ Kv * t + ϖv) ∧
      (∀ i l, |mindTrace (G.state t) i l - mindTrace (G.state 0) i l| ≤ min Xr (lam * Xr * t)) := by
  -- activities and traces need no box
  have hact (t : ℝ) (ht : t ∈ Icc 0 t1) (i : Fin N) : mindActivity (G.state t) i ≤
      max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx := by
    have h1 := G.activity_near_targetConv i (fun s hs ↦ hξx s hs i) t ht
    have h2 := G.targetConv_le i ht.1
    linarith [(abs_le.mp h1).2]
  have hactX (t : ℝ) (ht : t ∈ Icc 0 t1) (i : Fin N) : mindActivity (G.state t) i ≤ X :=
    (hact t ht i).trans (hcx i)
  have hxnn (t : ℝ) (i : Fin N) : 0 ≤ mindActivity (G.state t) i := (G.physical t).1 i
  have hrnn (t : ℝ) (i : Fin N) (l : Λ) : 0 ≤ mindTrace (G.state t) i l :=
    (G.physical t).2 i l
  have htr (t : ℝ) (ht : t ∈ Icc 0 t1) (i : Fin N) (l : Λ) : mindTrace (G.state t) i l ≤ Xr :=
    G.trace_le ht.1 hXr hr0 (fun s hs i ↦ hactX s ⟨hs.1, hs.2.trans ht.2⟩ i) i l
  -- the drift bounds hold at every time the links and values are within their radii
  have hinbox (s : ℝ) (hs : s ∈ Icc 0 t1)
      (hW : ∀ i j, |mindRelation (G.state s) i j - mindRelation (G.state 0) i j| ≤ ρW)
      (hv : ∀ i b τ, |mindValue (G.state s) i b τ - mindValue (G.state 0) i b τ| ≤ ρv) :
      InCorridorBox (G.state 0) X Xr ρW ρv (G.state s) :=
    ⟨fun i ↦ ⟨hxnn s i, hactX s hs i⟩, fun i l ↦ ⟨hrnn s i l, htr s hs i l⟩, hW, hv⟩
  have hdrifts (s : ℝ) (hs : s ∈ Icc 0 t1) (hb : InCorridorBox (G.state 0) X Xr ρW ρv (G.state s)) :
      (∀ i j, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j))| ≤ KW) ∧
      ∀ i b τ, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv :=
    ⟨hKW _ hb _ _ (G.input_nonneg s) (hU s hs) (G.pulse_mem s),
      hKv _ hb _ _ (G.input_nonneg s) (hU s hs) (G.pulse_mem s)⟩
  -- the first time a link or a value reaches its radius does not exist
  set Bad : Set ℝ := Icc 0 t1 ∩ ((⋃ i, ⋃ j, {s | ρW ≤
      |mindRelation (G.state s) i j - mindRelation (G.state 0) i j|}) ∪
    (⋃ i, ⋃ b, ⋃ τ, {s | ρv ≤ |mindValue (G.state s) i b τ - mindValue (G.state 0) i b τ|}))
    with hBad
  have hcoord (c : CoordinateIndex (Fin N) n T Λ) : Continuous fun s ↦ G.state s c :=
    (continuous_apply c).comp G.state.continuous
  have hBadc : IsClosed Bad := by
    refine isClosed_Icc.inter (IsClosed.union ?_ ?_)
    · exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
        isClosed_le continuous_const (((hcoord _).sub continuous_const).abs)
    · exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun b ↦
        isClosed_iUnion_of_finite fun τ ↦
        isClosed_le continuous_const (((hcoord _).sub continuous_const).abs)
  have hempty : Bad = ∅ := by
    by_contra hne
    obtain ⟨t0, ht0⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩
    set σ := sInf Bad with hσ
    have hσB : σ ∈ Bad := hBadc.csInf_mem ⟨t0, ht0⟩ hbdd
    have hσI : σ ∈ Icc 0 t1 := hσB.1
    have hbefore (s : ℝ) (hs : s ∈ Ioo 0 σ) : InCorridorBox (G.state 0) X Xr ρW ρv (G.state s) := by
      have hsI : s ∈ Icc 0 t1 := ⟨hs.1.le, hs.2.le.trans hσI.2⟩
      have hnot : s ∉ Bad := fun h ↦ absurd (csInf_le hbdd h) (not_le.mpr hs.2)
      refine hinbox s hsI (fun i j ↦ ?_) (fun i b τ ↦ ?_)
      · by_contra hc
        exact hnot ⟨hsI, Or.inl (Set.mem_iUnion₂.mpr ⟨i, j, (not_le.mp hc).le⟩)⟩
      · by_contra hc
        exact hnot ⟨hsI, Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr
          ⟨b, τ, (not_le.mp hc).le⟩⟩)⟩
    have hW (i j : Fin N) : |mindRelation (G.state σ) i j - mindRelation (G.state 0) i j| < ρW := by
      have h := G.coord_bound (.inl (i, j)) rfl hσI.1 (K := KW) (fun s hs ↦
        (hdrifts s ⟨hs.1.le, hs.2.le.trans hσI.2⟩ (hbefore s hs)).1 i j)
      have hξ := hξW σ hσI i j
      have : KW * σ ≤ KW * H := mul_le_mul_of_nonneg_left (hσI.2.trans ht1H) hKW0
      change |G.state σ (.inl (i, j)) - G.state 0 (.inl (i, j))| < ρW
      linarith
    have hv (i : Fin N) (b : Fin n) (τ : T) :
        |mindValue (G.state σ) i b τ - mindValue (G.state 0) i b τ| < ρv := by
      have h := G.coord_bound (.inr (.inr (.inl (i, b, τ)))) rfl hσI.1 (K := Kv) (fun s hs ↦
        (hdrifts s ⟨hs.1.le, hs.2.le.trans hσI.2⟩ (hbefore s hs)).2 i b τ)
      have hξ := hξv σ hσI i b τ
      have : Kv * σ ≤ Kv * H := mul_le_mul_of_nonneg_left (hσI.2.trans ht1H) hKv0
      change |G.state σ (.inr (.inr (.inl (i, b, τ)))) -
        G.state 0 (.inr (.inr (.inl (i, b, τ))))| < ρv
      linarith
    rcases hσB.2 with h | h
    · obtain ⟨i, j, hij⟩ := Set.mem_iUnion₂.mp h
      exact absurd hij (not_le.mpr (hW i j))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨b, τ, hbτ⟩ := Set.mem_iUnion₂.mp hi
      exact absurd hbτ (not_le.mpr (hv i b τ))
  have hgood (s : ℝ) (hs : s ∈ Icc 0 t1) : InCorridorBox (G.state 0) X Xr ρW ρv (G.state s) := by
    have hnot : s ∉ Bad := by rw [hempty]; exact Set.notMem_empty s
    refine hinbox s hs (fun i j ↦ ?_) (fun i b τ ↦ ?_)
    · by_contra hc
      exact hnot ⟨hs, Or.inl (Set.mem_iUnion₂.mpr ⟨i, j, (not_le.mp hc).le⟩)⟩
    · by_contra hc
      exact hnot ⟨hs, Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr
        ⟨b, τ, (not_le.mp hc).le⟩⟩)⟩
  intro t ht
  refine ⟨hgood t ht, hact t ht, fun i j ↦ ?_, fun i b τ ↦ ?_, fun i l ↦ ?_⟩
  · have h := G.coord_bound (.inl (i, j)) rfl ht.1 (K := KW) (fun s hs ↦
      (hdrifts s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (hgood s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).1 i j)
    have hξ := hξW t ht i j
    change |G.state t (.inl (i, j)) - G.state 0 (.inl (i, j))| ≤ _
    linarith
  · have h := G.coord_bound (.inr (.inr (.inl (i, b, τ)))) rfl ht.1 (K := Kv) (fun s hs ↦
      (hdrifts s ⟨hs.1.le, hs.2.le.trans ht.2⟩ (hgood s ⟨hs.1.le, hs.2.le.trans ht.2⟩)).2 i b τ)
    have hξ := hξv t ht i b τ
    change |G.state t (.inr (.inr (.inl (i, b, τ)))) - G.state 0 (.inr (.inr (.inl (i, b, τ))))| ≤ _
    linarith
  · refine le_min ?_ ?_
    · have h1 := hrnn t i l
      have h2 := htr t ht i l
      have h3 := hrnn 0 i l
      have h4 := hr0 i l
      rw [abs_le]; constructor <;> linarith
    · have h := G.coord_bound (.inr (.inr (.inr (i, l)))) rfl ht.1 (K := lam * Xr) (fun s hs ↦ by
        have hsI : s ∈ Icc 0 t1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        simp only [assembledDrift, Sum.elim_inr]
        have hr := G.rate_nonneg l
        have hrl := hlam l
        have hx1 := hxnn s i
        have hx2 := (hactX s hsI i).trans hXr
        have hr1 := hrnn s i l
        have hr2 := htr s hsI i l
        rw [abs_mul, abs_of_nonneg hr]
        have habs : |mindActivity (G.state s) i - mindTrace (G.state s) i l| ≤ Xr := by
          rw [abs_le]; constructor <;> linarith
        calc G.data.rate l * |mindActivity (G.state s) i - mindTrace (G.state s) i l|
            ≤ G.data.rate l * Xr := mul_le_mul_of_nonneg_left habs hr
          _ ≤ lam * Xr := mul_le_mul_of_nonneg_right hrl (by linarith))
      have hd : G.driver t.toNNReal (.inr (.inr (.inr (i, l)))) = 0 := G.driver_trace _ i l
      rw [hd, abs_zero, add_zero] at h
      change |G.state t (.inr (.inr (.inr (i, l)))) - G.state 0 (.inr (.inr (.inr (i, l))))| ≤ _
      linarith


/-- 02.20 (RP9): content k's held target at time w: the target with the declared input ū, binary
attention q̄ and the held state (the start's links, values and traces, the comparison's
activities x̄(w)). -/
def SharpPath.heldTarget (G : SharpPath N n T Λ) (ub qb : ℝ → Fin N → ℝ)
    (xb : ℝ → Fin N → ℝ) (k : Fin N) (w : ℝ) : ℝ :=
  normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (ub w) (qb w) (heldState (G.state 0) (xb w))) k

/-- 02.20 (RP9)–(RP10), THE SHARP CORRIDOR. On [0,t₁] ⊆ [0,H] take the box closure's hypotheses
(`box_closure`), the trace-rate bound λ_* ≥ 0, and a held comparison: a declared input ū in the
input region and binary attention q̄, and activities x̄ from x̄₀ (0 ≤ x̄₀ᵢ, max(x̄₀ᵢ, 1 − g) ≤ X)
equal to the exponential convolution of their own held targets T̄ᵢ (links, values and traces held
at the start's, the held targets integrable), with |xᵢ(0) − x̄₀ᵢ| ≤ d₀. Let L_u, L_q, L_v ≥ 0 bound
the drive's change in input, binary attention and value at the start's value on the compared
ranges, L_R ≥ 0 the residue's at the start's trace, L_ψ ≥ 0 the transform's on the raw inputs of
box states, and Δ_u, Δ_q the convolutions ν∫₀ᵗe^{−ν(t−w)}‖u − ū‖ and the same for the actual native
focus pulse against q̄ (both integrable). Then with ε_W = K_W·H + ϖ_W, ε_v = K_v·H + ϖ_v,
ε_r = min(X_r, λ_*X_r H), L_T = N·L_ψ/σ, L_* = (L_ψ/σ)Σ_{ℓ,j}|W⁰_{ℓj}|,
ε_T = L_T[(L_v ε_v + L_R ε_r + N·X·ε_W)(1 − e^{−νH}) + L_u Δ_u + L_q Δ_q] and
ε_x = (d₀ + 2ϖ_x + ε_T)e^{νL_*H}: every actual activity stays within ε_x of its held comparison
through t₁. -/
theorem SharpPath.sharp_corridor (G : SharpPath N n T Λ)
    {t1 H X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ht1H : t1 ≤ H) (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (hlam0 : 0 ≤ lam) (hlam : ∀ l, G.data.rate l ≤ lam) (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (hU : ∀ s ∈ Icc 0 t1, G.input s ∈ Ureg)
    (hKW : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift G.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox (G.state 0) X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift G.data u q s (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hξx : ∀ s ∈ Icc 0 t1, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖx)
    (hξW : ∀ s ∈ Icc 0 t1, ∀ i j, |G.driver s.toNNReal (.inl (i, j))| ≤ ϖW)
    (hξv : ∀ s ∈ Icc 0 t1, ∀ i b τ, |G.driver s.toNNReal (.inr (.inr (.inl (i, b, τ))))| ≤ ϖv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity (G.state 0) i) (1 - G.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc 0 t1, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc 0 t1, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧ max (xb0 i) (1 - G.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (G.heldTarget ub qb xb i) volume 0 t1)
    (hxb : ∀ t ∈ Icc 0 t1, ∀ i, xb t i = expConv G.data.activity.ν (xb0 i)
      (G.heldTarget ub qb xb i) t)
    (hd0 : ∀ i, |mindActivity (G.state 0) i - xb0 i| ≤ d0)
    (hLD : ∀ w ∈ Icc 0 t1, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue (G.state 0) ℓ b τ| ≤ ρv) →
      |G.data.drive (G.input w ℓ) (G.pulse w ℓ) v -
        G.data.drive (ub w ℓ) (qb w ℓ) (mindValue (G.state 0) ℓ)| ≤
        Lu * |G.input w ℓ - ub w ℓ| + Lq * |G.pulse w ℓ - qb w ℓ| +
          Lv * ‖v - mindValue (G.state 0) ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |G.data.residue r - G.data.residue (mindTrace (G.state 0) ℓ)| ≤
        LR * ‖r - mindTrace (G.state 0) ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox (G.state 0) X Xr ρW ρv s →
      InCorridorBox (G.state 0) X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |G.data.transform.ψ (corridorRaw G.data u q s ℓ) -
        G.data.transform.ψ (corridorRaw G.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw G.data u q s ℓ - corridorRaw G.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : IntervalIntegrable (fun w ↦ ‖G.input w - ub w‖) volume 0 t1)
    (hqi : IntervalIntegrable (fun w ↦ ‖G.pulse w - qb w‖) volume 0 t1)
    (hΔu : ∀ t ∈ Icc 0 t1, G.data.activity.ν * ∫ w in (0:ℝ)..t,
      Real.exp (-G.data.activity.ν * (t - w)) * ‖G.input w - ub w‖ ≤ Δu)
    (hΔq : ∀ t ∈ Icc 0 t1, G.data.activity.ν * ∫ w in (0:ℝ)..t,
      Real.exp (-G.data.activity.ν * (t - w)) * ‖G.pulse w - qb w‖ ≤ Δq) :
    let ν := G.data.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / G.data.activity.σ
    let Lstar := Lψ / G.data.activity.σ * ∑ ℓ, ∑ j, |mindRelation (G.state 0) ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    ∀ t ∈ Icc 0 t1, ∀ i,
      |mindActivity (G.state t) i - xb t i| ≤ (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H) := by
  intro ν εW εv εr LT Lstar εT t ht i
  have hν : 0 < ν := G.data.activity.ν_pos
  set σ := G.data.activity.σ with hσdef
  set g := G.data.activity.g with hgdef
  have hσ : 0 < σ := G.data.activity.σ_pos
  have ht1 : 0 ≤ t1 := ht.1.trans ht.2
  have hH : 0 ≤ H := ht1.trans ht1H
  have hbox := G.box_closure ht1H hXr hr0 hlam hKW0 hKv0 hU hKW hKv hξx hξW hξv hcW hcv hcx
  set s0 := G.state 0 with hs0
  set Nc : ℝ := (Fintype.card (Fin N) : ℝ) with hNc
  have hNc0 : 0 ≤ Nc := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by
    have := hcx i
    have := le_max_right (mindActivity s0 i) (1 - g)
    have := G.data.activity.g_lt_one
    linarith
  have hKWH : 0 ≤ KW * H := mul_nonneg hKW0 hH
  have hKvH : 0 ≤ Kv * H := mul_nonneg hKv0 hH
  have hρW : 0 ≤ ρW := by linarith
  have hρv : 0 ≤ ρv := by linarith
  have hεW : 0 ≤ εW := by positivity
  have hεv : 0 ≤ εv := by positivity
  have hεr : 0 ≤ εr := le_min (hX0.trans hXr) (mul_nonneg (mul_nonneg hlam0 (hX0.trans hXr)) hH)
  set C0 : ℝ := Lv * εv + LR * εr + Nc * X * εW with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hLT0 : 0 ≤ LT := by positivity
  have hLstar0 : 0 ≤ Lstar := by positivity
  set Tb : Fin N → ℝ → ℝ := G.heldTarget ub qb xb with hTbdef
  let xs : ℝ → Fin N → ℝ := fun w j ↦ mindActivity (G.state w) j
  have hxs_c : Continuous xs := continuous_pi fun j ↦ (continuous_apply _).comp G.state.continuous
  -- the held activities stay in [0,X]
  have hxbb : ∀ w ∈ Icc 0 t1, ∀ k, 0 ≤ xb w k ∧ xb w k ≤ X := by
    intro w hw k
    rw [hxb w hw k]
    have hsub : uIcc 0 w ⊆ uIcc 0 t1 := by
      rw [uIcc_of_le hw.1, uIcc_of_le ht1]; exact Icc_subset_Icc le_rfl hw.2
    have hb := expConv_bounds (M := 1 - g) hν hw.1 (hxb0 k).1 ((hTbi k).mono_set hsub)
      (fun w' _ ↦ (assembledTarget_bounds G.data (ub w') (qb w') _ k).1)
      (fun w' _ ↦ (assembledTarget_bounds G.data (ub w') (qb w') _ k).2.le)
    exact ⟨hb.1, hb.2.trans (hxb0 k).2⟩
  -- the pointwise target discrepancy
  have hbound (w : ℝ) (hw : w ∈ Icc 0 t1) (k : Fin N) :
      |G.target k w - Tb k w| ≤ LT * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
        Lstar * ‖xs w - xb w‖ := by
    obtain ⟨hbx, -, hWb, hvb, hrb⟩ := hbox w hw
    have hwH : w ≤ H := hw.2.trans ht1H
    have hWε (ℓ j : Fin N) : |mindRelation (G.state w) ℓ j - mindRelation s0 ℓ j| ≤ εW :=
      (hWb ℓ j).trans (by have := mul_le_mul_of_nonneg_left hwH hKW0; linarith)
    have hvε (ℓ : Fin N) (b : Fin n) (τ : T) :
        |mindValue (G.state w) ℓ b τ - mindValue s0 ℓ b τ| ≤ εv :=
      (hvb ℓ b τ).trans (by have := mul_le_mul_of_nonneg_left hwH hKv0; linarith)
    have hrε (ℓ : Fin N) (l : Λ) : |mindTrace (G.state w) ℓ l - mindTrace s0 ℓ l| ≤ εr :=
      (hrb ℓ l).trans (min_le_min le_rfl
        (mul_le_mul_of_nonneg_left hwH (mul_nonneg hlam0 (hX0.trans hXr))))
    have hheld : InCorridorBox s0 X Xr ρW ρv (heldState s0 (xb w)) :=
      ⟨fun j ↦ hxbb w hw j, fun j l ↦ ⟨(G.physical 0).2 j l, hr0 j l⟩,
        fun ℓ j ↦ by
          change |mindRelation s0 ℓ j - mindRelation s0 ℓ j| ≤ ρW
          simp [hρW],
        fun ℓ b τ ↦ by
          change |mindValue s0 ℓ b τ - mindValue s0 ℓ b τ| ≤ ρv
          simp [hρv]⟩
    have hφ (j : Fin N) : |mindActivity (G.state w) j - xb w j| ≤ ‖xs w - xb w‖ := by
      have := norm_le_pi_norm (xs w - xb w) j
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have hraw (ℓ : Fin N) :
        |corridorRaw G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          corridorRaw G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ| ≤
        Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
      have hu1 : |G.input w ℓ - ub w ℓ| ≤ ‖G.input w - ub w‖ := by
        have := norm_le_pi_norm (G.input w - ub w) ℓ
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have hq1 : |G.pulse w ℓ - qb w ℓ| ≤ ‖G.pulse w - qb w‖ := by
        have := norm_le_pi_norm (G.pulse w - qb w) ℓ
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have hvn : ‖mindValue (G.state w) ℓ - mindValue s0 ℓ‖ ≤ εv := by
        refine (pi_norm_le_iff_of_nonneg hεv).mpr fun b ↦ ?_
        refine (pi_norm_le_iff_of_nonneg hεv).mpr fun τ ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
        exact hvε ℓ b τ
      have hrn : ‖mindTrace (G.state w) ℓ - mindTrace s0 ℓ‖ ≤ εr := by
        refine (pi_norm_le_iff_of_nonneg hεr).mpr fun l ↦ ?_
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hrε ℓ l
      have hD := hLD w hw ℓ (mindValue (G.state w) ℓ)
        (fun b τ ↦ (hvε ℓ b τ).trans (by linarith))
      have hR := hLR ℓ (mindTrace (G.state w) ℓ) (fun l ↦ ⟨(G.physical w).2 ℓ l,
        (hbx.2.1 ℓ l).2⟩)
      have hdiff := corridorRaw_diff G.data (G.state w) s0 (G.input w) (ub w) (G.pulse w) (qb w)
        (xb w) ℓ (X := X) (εW := εW) (εv := εv) (εr := εr)
        (hD.trans (by gcongr))
        (hR.trans (mul_le_mul_of_nonneg_left hrn hLR0))
        (fun j ↦ hbx.1 j) (fun j ↦ hWε ℓ j)
      have hsumφ : ∑ j, |mindRelation s0 ℓ j| * |mindActivity (G.state w) j - xb w j| ≤
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hφ j) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hu1 hLu0
      have := mul_le_mul_of_nonneg_left hq1 hLq0
      linarith
    have hJ (ℓ : Fin N) :
        |assembledInputs G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ| ≤
        Lψ * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
          (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) :=
      (hLψ _ _ _ _ _ _ hbx hheld (G.input_nonneg w) (hU w hw) (hub w hw).1 (hub w hw).2
        (G.pulse_mem w) (hqb w hw) ℓ).trans (mul_le_mul_of_nonneg_left (hraw ℓ) hLψ0)
    have hT := normalizedTarget_lipschitz (g := g) hσ
      (assembledInputs G.data (G.input w) (G.pulse w) (G.state w))
      (assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)))
      (fun _ ↦ G.data.transform.nonneg _) (fun _ ↦ G.data.transform.nonneg _) k
    have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Fin N))) ↦ hJ ℓ
    have hrw : ∑ ℓ : Fin N, Lψ * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0 +
        (∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) =
        Lψ * Nc * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lψ * (∑ ℓ, ∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖ := by
      set A := Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0
      rw [Finset.sum_congr rfl (fun ℓ _ ↦ mul_add Lψ A _), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hrw] at hsum
    change |G.target k w - Tb k w| ≤ _
    refine hT.trans ?_
    have h1σ : 0 ≤ 1 / σ := by positivity
    calc 1 / σ * ∑ ℓ, |assembledInputs G.data (G.input w) (G.pulse w) (G.state w) ℓ -
          assembledInputs G.data (ub w) (qb w) (heldState s0 (xb w)) ℓ|
        ≤ 1 / σ * (Lψ * Nc * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lψ * (∑ ℓ, ∑ j, |mindRelation s0 ℓ j|) * ‖xs w - xb w‖) :=
          mul_le_mul_of_nonneg_left hsum h1σ
      _ = LT * (Lu * ‖G.input w - ub w‖ + Lq * ‖G.pulse w - qb w‖ + C0) +
          Lstar * ‖xs w - xb w‖ := by
        have hLT : LT = Nc * Lψ / σ := rfl
        have hLs : Lstar = Lψ / σ * ∑ ℓ, ∑ j, |mindRelation s0 ℓ j| := rfl
        rw [hLT, hLs]
        field_simp
  -- the comparison's activities are continuous on [0,t1]
  have hxbc : ContinuousOn xb (Icc 0 t1) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    have hac := (expConv_integral (ν := ν) (x₀ := xb0 k) ht1 (hTbi k)).1
    have hc := hac.continuousOn
    rw [uIcc_of_le ht1] at hc
    exact hc.congr fun w hw ↦ hxb w hw k
  set φ : ℝ → ℝ := fun w ↦ ‖xs w - xb w‖ with hφdef
  have hφc : ContinuousOn φ (Icc 0 t1) := ((hxs_c.continuousOn).sub hxbc).norm
  have hφ0 (w : ℝ) : 0 ≤ φ w := norm_nonneg _
  have hΔu0 : 0 ≤ Δu := by simpa using hΔu 0 ⟨le_rfl, ht1⟩
  have hΔq0 : 0 ≤ Δq := by simpa using hΔq 0 ⟨le_rfl, ht1⟩
  have hd00 : 0 ≤ d0 := (abs_nonneg _).trans (hd0 i)
  have hεTe : εT = LT * Lu * Δu + LT * Lq * Δq + LT * C0 * (1 - Real.exp (-ν * H)) := by
    change LT * (C0 * (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq) = _
    ring
  have hεT : 0 ≤ εT := by
    have h1 : Real.exp (-ν * H) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg hν.le hH; linarith)
    have h2 : 0 ≤ 1 - Real.exp (-ν * H) := by linarith
    rw [hεTe]
    have := mul_nonneg (mul_nonneg hLT0 hLu0) hΔu0
    have := mul_nonneg (mul_nonneg hLT0 hLq0) hΔq0
    have := mul_nonneg (mul_nonneg hLT0 hC00) h2
    linarith
  -- the integral inequality for the discrepancy
  have hineq (t' : ℝ) (ht' : t' ∈ Icc 0 t1) :
      φ t' ≤ (d0 + 2 * ϖx + εT) + ν * Lstar * ∫ w in (0:ℝ)..t', φ w := by
    have hsub : uIcc 0 t' ⊆ uIcc 0 t1 := by
      rw [uIcc_of_le ht'.1, uIcc_of_le ht1]; exact Icc_subset_Icc le_rfl ht'.2
    have hIcc : Icc 0 t' ⊆ Icc 0 t1 := Icc_subset_Icc le_rfl ht'.2
    have hφi : IntervalIntegrable φ volume 0 t' :=
      (hφc.mono hIcc).intervalIntegrable_of_Icc ht'.1
    have hφint0 : 0 ≤ ∫ w in (0:ℝ)..t', φ w :=
      intervalIntegral.integral_nonneg ht'.1 fun w _ ↦ hφ0 w
    have hR0 : 0 ≤ (d0 + 2 * ϖx + εT) + ν * Lstar * ∫ w in (0:ℝ)..t', φ w := by
      have h1 : 0 ≤ ν * Lstar * ∫ w in (0:ℝ)..t', φ w :=
        mul_nonneg (mul_nonneg hν.le hLstar0) hφint0
      linarith
    change ‖xs t' - xb t'‖ ≤ _
    refine (pi_norm_le_iff_of_nonneg hR0).mpr fun k ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hRP5 := G.activity_near_targetConv k (fun s hs ↦ hξx s hs k) t' ht'
    have hTk := (G.target_integrable k ht1).mono_set hsub
    have hTbk : IntervalIntegrable (Tb k) volume 0 t' := (hTbi k).mono_set hsub
    have hgap := expConv_sub_le hν ht'.1 hTk hTbk (hd0 k)
    have hxbk : expConv ν (xb0 k) (Tb k) t' = xb t' k := (hxb t' ht' k).symm
    rw [hxbk] at hgap
    have hwb := expConv_weighted_le (f := fun w ↦ G.target k w - Tb k w)
      (a := fun w ↦ ‖G.input w - ub w‖) (b := fun w ↦ ‖G.pulse w - qb w‖) (φ := φ)
      (Ca := LT * Lu) (Cb := LT * Lq) (C0 := LT * C0) (Cφ := Lstar) hν ht'.1
      (ht'.2.trans ht1H) (mul_nonneg hLT0 hLu0) (mul_nonneg hLT0 hLq0) (mul_nonneg hLT0 hC00)
      hLstar0 (hTk.sub hTbk) (hui.mono_set hsub) (hqi.mono_set hsub) hφi (fun w _ ↦ hφ0 w)
      (fun w hw ↦ by
        have hb := hbound w (hIcc hw) k
        change |G.target k w - Tb k w| ≤ _
        linarith)
      (hΔu t' ht') (hΔq t' ht')
    have hm : |mindActivity (G.state t') k - G.targetConv k t'| ≤ 2 * ϖx := hRP5
    unfold SharpPath.targetConv at hm
    have h1 := abs_sub_le (mindActivity (G.state t') k)
      (expConv ν (mindActivity s0 k) (G.target k) t') (xb t' k)
    rw [hεTe]
    change |xs t' k - xb t' k| ≤ _
    change |mindActivity (G.state t') k - xb t' k| ≤ _
    linarith
  -- Grönwall on the clamped discrepancy
  set π : ℝ → ℝ := fun w ↦ max 0 (min w t1) with hπ
  have hπc : Continuous π := by fun_prop
  have hπmem (w : ℝ) : π w ∈ Icc 0 t1 := ⟨le_max_left _ _, max_le ht1 (min_le_right _ _)⟩
  have hπid (w : ℝ) (hw : w ∈ Icc 0 t1) : π w = w := by
    simp only [hπ, min_eq_left hw.2, max_eq_right hw.1]
  set ψ : ℝ → ℝ := fun w ↦ φ (π w) with hψ
  have hψc : Continuous ψ := hφc.comp_continuous hπc hπmem
  have hψle : ∀ t' ∈ Icc 0 t1,
      ψ t' ≤ (d0 + 2 * ϖx + εT) + ν * Lstar * ∫ w in (0:ℝ)..t', ψ w := by
    intro t' ht'
    have hint : ∫ w in (0:ℝ)..t', ψ w = ∫ w in (0:ℝ)..t', φ w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le ht'.1] at hw
      simp only [hψ, hπid w ⟨hw.1, hw.2.trans ht'.2⟩]
    rw [hint]
    simp only [hψ, hπid t' ht']
    exact hineq t' ht'
  have hgr := le_mul_exp_of_le_add_integral (mul_nonneg hν.le hLstar0) hψc (fun w ↦ hφ0 _)
    hψle t ht
  have hit : |mindActivity (G.state t) i - xb t i| ≤ φ t := by
    have := norm_le_pi_norm (xs t - xb t) i
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hψt : ψ t = φ t := by simp only [hψ, hπid t ht]
  have hexp : Real.exp (ν * Lstar * t) ≤ Real.exp (ν * Lstar * H) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans ht1H) (mul_nonneg hν.le hLstar0))
  have hA : 0 ≤ d0 + 2 * ϖx + εT := by linarith
  calc |mindActivity (G.state t) i - xb t i| ≤ φ t := hit
    _ = ψ t := hψt.symm
    _ ≤ (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * t) := hgr
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hA


end
end MindFormal.CountableContinuationRepair
