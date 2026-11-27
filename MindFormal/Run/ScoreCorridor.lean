import MindFormal.Run.ActualWriting
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Tools.ActivityConvolution
import MindFormal.Equations.TargetLipschitz
import MindFormal.Run.ChapterBundles
import MindFormal.Tools.LoadedBrownian
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20 (RP5)–(RP10) on one realization of the run: the activity corridor that does not suppress
reflection, the box closure for both writers, III and the traces, and the activity-only Grönwall
comparison with a held-coefficient reference, with the sharp error (2ϖ_x + ε_T)e^{νL_*H}.

(RP5): each activity stays within twice its innovation's excursion of the exponential convolution of
its own actual target; above it the floor's push is flat and the drift pulls down, below it the push
only helps. (RP7): with the drift bounds K_W, K_v on the box and the closure inequalities, the run
never leaves the box. (RP8)–(RP9): the actual and held targets differ by at most (L_ψ/σ) times the
summed raw-input differences, which the drive, residue, writer and activity discrepancies bound;
Grönwall's bound closes the activity comparison.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20: content i's complete target on the run at real time s, with the run's own input, native
focus pulse, links, values and traces. -/
def PhysicalGlobalData.target (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget G.data.activity.σ G.data.activity.g
    (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) i

/-- 02.20 (RP5): the exponential convolution of content i's own actual target from its start. -/
def PhysicalGlobalData.targetConv (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ) : ℝ :=
  expConv G.data.activity.ν (mindActivity (G.state 0) i) (G.target i) t

theorem PhysicalGlobalData.target_bounds (G : PhysicalGlobalData N n T Λ) (i : Fin N) (s : ℝ) :
    0 ≤ G.target i s ∧ G.target i s < 1 - G.data.activity.g :=
  assembledTarget_bounds _ _ _ _ i

theorem PhysicalGlobalData.target_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {b : ℝ} (hb : 0 ≤ b) : IntervalIntegrable (G.target i) volume 0 b := by
  have hd := physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) le_rfl hb
  have hx : IntervalIntegrable (fun s ↦ mindActivity (G.state s) i) volume 0 b :=
    ((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _
  have hν : G.data.activity.ν ≠ 0 := G.data.activity.ν_pos.ne'
  have heq : G.target i = fun s ↦ G.data.activity.ν⁻¹ *
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)) +
        mindActivity (G.state s) i := by
    funext s
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, PhysicalGlobalData.target]
    field_simp
    ring
  rw [heq]
  exact (hd.const_mul _).add hx

/-- 02.20 (RP5): on the run, a content's activity changes from a to t (0 ≤ a ≤ t) by the integral
of ν(T − x), its own innovation's increment and its floor push's increment. -/
theorem PhysicalGlobalData.activity_increment (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    mindActivity (G.state t) i - mindActivity (G.state a) i =
      (∫ s in a..t, G.data.activity.ν * (G.target i s - mindActivity (G.state s) i)) +
      (G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))) +
      (G.realPush t i - G.realPush a i) := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) le_rfl ha)
    (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha hat)
  have e1 := physicalGlobal_coordinate_equation G t (ha.trans hat) (.inr (.inl i))
  have e0 := physicalGlobal_coordinate_equation G a ha (.inr (.inl i))
  dsimp only at e1 e0
  have hd : (∫ s in a..t, G.data.activity.ν * (G.target i s - mindActivity (G.state s) i)) =
      ∫ s in a..t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)) := rfl
  rw [hd]
  change G.state t (.inr (.inl i)) - G.state a (.inr (.inl i)) = _
  rw [e1, e0]
  linarith

/-- 02.20: the run's input is nonnegative at every time. -/
theorem PhysicalGlobalData.input_nonneg (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    0 ≤ G.input t :=
  G.nonnegative _ ((G.toFinite t.toNNReal).coupledHistory false).property (max t 0)
    (le_max_right _ _)

/-- 02.20: the run's native focus pulse is binary. -/
theorem PhysicalGlobalData.pulse_mem (G : PhysicalGlobalData N n T Λ) (t : ℝ) (j : Fin N) :
    G.pulse t j ∈ ({0, 1} : Set ℝ) := by
  unfold PhysicalGlobalData.pulse nativeFocusPulse
  split_ifs <;> simp

/-- 02.20 (RP7): the box of the corridor around a start s₀: activities in [0,X], traces in [0,X_r],
links within ρ_W of s₀'s and values within ρ_v of s₀'s. -/
def InCorridorBox (s₀ : MindState (Fin N) n T Λ) (X Xr ρW ρv : ℝ)
    (s : MindState (Fin N) n T Λ) : Prop :=
  (∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ X) ∧
  (∀ i l, 0 ≤ mindTrace s i l ∧ mindTrace s i l ≤ Xr) ∧
  (∀ i j, |mindRelation s i j - mindRelation s₀ i j| ≤ ρW) ∧
  (∀ i b τ, |mindValue s i b τ - mindValue s₀ i b τ| ≤ ρv)

/-- 02.20 (RP5): the convolution of a target below 1 − g from x₀ stays at most max(x₀, 1 − g). -/
theorem PhysicalGlobalData.targetConv_le (G : PhysicalGlobalData N n T Λ) (i : Fin N) {t : ℝ}
    (ht : 0 ≤ t) :
    G.targetConv i t ≤ max (mindActivity (G.state 0) i) (1 - G.data.activity.g) := by
  set ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  set M := max (mindActivity (G.state 0) i) (1 - G.data.activity.g)
  unfold PhysicalGlobalData.targetConv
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
theorem PhysicalGlobalData.trace_le_from (G : PhysicalGlobalData N n T Λ)
    {a t X Xr : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state a) i l ≤ Xr)
    (hx : ∀ s ∈ Icc a t, ∀ i, mindActivity (G.state s) i ≤ X) (i : Fin N) (l : Λ) :
    mindTrace (G.state t) i l ≤ Xr := by
  have hw := barrier_upper_le (b := 0) ht (fun s ↦ mindTrace (G.state s) i l - Xr)
    (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inr (.inr (i, l)))))
    (fun _ ↦ 0) (fun _ ↦ 0)
    (((continuous_apply _).comp G.state.continuous).sub continuous_const).continuousOn
    (physicalGlobal_drift_coordinate_integrable G _ ha ht) intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun a' ha' _ ↦ by
      have hinc := physicalGlobal_increment G (.inr (.inr (.inr (i, l)))) rfl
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
theorem PhysicalGlobalData.trace_le (G : PhysicalGlobalData N n T Λ) {t X Xr : ℝ} (ht : 0 ≤ t)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace (G.state 0) i l ≤ Xr)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity (G.state s) i ≤ X) (i : Fin N) (l : Λ) :
    mindTrace (G.state t) i l ≤ Xr :=
  G.trace_le_from le_rfl ht hXr hr0 hx i l


/-- 02.20 (RP9): the held state: the start s₀ with its activities replaced by x; links, values and
traces held at s₀'s. -/
def heldState (s₀ : MindState (Fin N) n T Λ) (x : Fin N → ℝ) : MindState (Fin N) n T Λ :=
  fun c ↦ match c with
    | .inr (.inl i) => x i
    | c => s₀ c

/-- 02.20 (RP8): the raw input of content ℓ at input u, focus q and state s. -/
def corridorRaw (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (ℓ : Fin N) : ℝ :=
  rawInput (fun j ↦ d.drive (u j) (q j) (mindValue s j)) (fun j ↦ d.residue (mindTrace s j))
    (mindRelation s) (mindActivity s) ℓ

omit [Fintype T] [Fintype Λ] in
/-- 02.20 (RP8): at the same row, the actual raw input differs from the held one by at most the
drive's input, focus and value changes, the residue's trace change, the links' displacement
times the activity bound, and the held links times the activity discrepancies. -/
theorem corridorRaw_diff (d : MindDriftData (Fin N) n T Λ) (s s₀ : MindState (Fin N) n T Λ)
    (u ub q qb xb : Fin N → ℝ) (ℓ : Fin N) {X εW εv εr Lu Lq Lv LR : ℝ}
    (hD : |d.drive (u ℓ) (q ℓ) (mindValue s ℓ) - d.drive (ub ℓ) (qb ℓ) (mindValue s₀ ℓ)| ≤
      Lu * |u ℓ - ub ℓ| + Lq * |q ℓ - qb ℓ| + Lv * εv)
    (hR : |d.residue (mindTrace s ℓ) - d.residue (mindTrace s₀ ℓ)| ≤ LR * εr)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j ≤ X)
    (hW : ∀ j, |mindRelation s ℓ j - mindRelation s₀ ℓ j| ≤ εW) :
    |corridorRaw d u q s ℓ - corridorRaw d ub qb (heldState s₀ xb) ℓ| ≤
      Lu * |u ℓ - ub ℓ| + Lq * |q ℓ - qb ℓ| + Lv * εv + LR * εr + Fintype.card (Fin N) * X * εW +
        ∑ j, |mindRelation s₀ ℓ j| * |mindActivity s j - xb j| := by
  unfold corridorRaw rawInput
  change |d.drive (u ℓ) (q ℓ) (mindValue s ℓ) + d.residue (mindTrace s ℓ) +
      ∑ j, mindRelation s ℓ j * mindActivity s j - (d.drive (ub ℓ) (qb ℓ) (mindValue s₀ ℓ) +
        d.residue (mindTrace s₀ ℓ) + ∑ j, mindRelation s₀ ℓ j * xb j)| ≤ _
  have hsum : ∑ j, mindRelation s ℓ j * mindActivity s j - ∑ j, mindRelation s₀ ℓ j * xb j =
      ∑ j, (mindRelation s ℓ j - mindRelation s₀ ℓ j) * mindActivity s j +
        ∑ j, mindRelation s₀ ℓ j * (mindActivity s j - xb j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : |∑ j, (mindRelation s ℓ j - mindRelation s₀ ℓ j) * mindActivity s j| ≤
      Fintype.card (Fin N) * X * εW := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        |(mindRelation s ℓ j - mindRelation s₀ ℓ j) * mindActivity s j| ≤ X * εW := by
      intro j _
      rw [abs_mul, abs_of_nonneg (hx j).1, mul_comm]
      exact mul_le_mul (hx j).2 (hW j) (abs_nonneg _) ((hx j).1.trans (hx j).2)
    calc _ ≤ ∑ _j : Fin N, X * εW := Finset.sum_le_sum this
      _ = _ := by simp; ring
  have h2 : |∑ j, mindRelation s₀ ℓ j * (mindActivity s j - xb j)| ≤
      ∑ j, |mindRelation s₀ ℓ j| * |mindActivity s j - xb j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul]
  have key : d.drive (u ℓ) (q ℓ) (mindValue s ℓ) + d.residue (mindTrace s ℓ) +
        ∑ j, mindRelation s ℓ j * mindActivity s j -
      (d.drive (ub ℓ) (qb ℓ) (mindValue s₀ ℓ) + d.residue (mindTrace s₀ ℓ) +
        ∑ j, mindRelation s₀ ℓ j * xb j) =
      (d.drive (u ℓ) (q ℓ) (mindValue s ℓ) - d.drive (ub ℓ) (qb ℓ) (mindValue s₀ ℓ)) +
      (d.residue (mindTrace s ℓ) - d.residue (mindTrace s₀ ℓ)) +
      (∑ j, (mindRelation s ℓ j - mindRelation s₀ ℓ j) * mindActivity s j +
        ∑ j, mindRelation s₀ ℓ j * (mindActivity s j - xb j)) := by
    rw [← hsum]; ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  linarith


/-- 02.20 (RP5), THE CORRIDOR THAT KEEPS REFLECTION. If content i's innovation stays within ϖ in
absolute value on [0,t1], its activity stays within 2ϖ of the exponential convolution of its own
actual target there: |x_i(t) − m_i(t)| ≤ 2ϖ. -/
theorem PhysicalGlobalData.activity_near_targetConv (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {t1 ϖ : ℝ} (hξ : ∀ s ∈ Icc 0 t1, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖ) :
    ∀ t ∈ Icc 0 t1, |mindActivity (G.state t) i - G.targetConv i t| ≤ 2 * ϖ := by
  set ν := G.data.activity.ν with hνdef
  have hν : 0 < ν := G.data.activity.ν_pos
  set x : ℝ → ℝ := fun s ↦ mindActivity (G.state s) i with hx
  set m : ℝ → ℝ := G.targetConv i with hm
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inl i)) with hξdef
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hxnn (s : ℝ) : 0 ≤ x s := (G.realPath s).property.1 i
  have hrefl := physicalGlobal_reflection_field G i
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
    simp only [hm, PhysicalGlobalData.targetConv, expConv]
    apply mul_nonneg (Real.exp_pos _).le
    have h1 : 0 ≤ ∫ w in (0:ℝ)..s, Real.exp (ν * w) * G.target i w :=
      intervalIntegral.integral_nonneg hs fun w _ ↦
        mul_nonneg (Real.exp_pos _).le (G.target_bounds i w).1
    have := hxnn 0
    positivity
  have hxint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ ν * (G.target i s - x s)) volume a b := by
    have := physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha hab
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
theorem PhysicalGlobalData.coord_bound_from (G : PhysicalGlobalData N n T Λ)
    (j : CoordinateIndex (Fin N) n T Λ) (hj : mindFloor j = false)
    {a t K : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hK : ∀ s ∈ Ioo a t, |assembledDrift G.data (G.input s) (G.pulse s) (G.state s) j| ≤ K) :
    |G.state t j-G.state a j| ≤ K*(t-a)+|G.driver t.toNNReal j-G.driver a.toNNReal j| := by
  rw [physicalGlobal_increment G j hj ha hat]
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
theorem PhysicalGlobalData.coord_bound (G : PhysicalGlobalData N n T Λ)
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
theorem PhysicalGlobalData.box_closure (G : PhysicalGlobalData N n T Λ)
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
  have hxnn (t : ℝ) (i : Fin N) : 0 ≤ mindActivity (G.state t) i := (G.realPath t).property.1 i
  have hrnn (t : ℝ) (i : Fin N) (l : Λ) : 0 ≤ mindTrace (G.state t) i l :=
    (G.realPath t).property.2 i l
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
def PhysicalGlobalData.heldTarget (G : PhysicalGlobalData N n T Λ) (ub qb : ℝ → Fin N → ℝ)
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
theorem PhysicalGlobalData.sharp_corridor (G : PhysicalGlobalData N n T Λ)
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
      ⟨fun j ↦ hxbb w hw j, fun j l ↦ ⟨(G.realPath 0).property.2 j l, hr0 j l⟩,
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
      have hR := hLR ℓ (mindTrace (G.state w) ℓ) (fun l ↦ ⟨(G.realPath w).property.2 ℓ l,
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
    unfold PhysicalGlobalData.targetConv at hm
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


section Constant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 02.20 (RP6): on a good realization of constant noise, the run's driver is the constant loading
of the ground's sources. -/
theorem admitted_driver_eq {J : Type*} [Fintype J] (experiment : AdmittedExperiment Ω N n T Λ J)
    {z : Ω} (hz : experiment.data.toPhysicalBrownianData.Good z) (t : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) :
    (experiment.data.toPhysicalBrownianData.globalData z).driver t c =
      loadedSum (experiment.constant.matrix c) experiment.ground.brownian t z := by
  simp only [PhysicalNoiseData.globalData, hz, dite_true]
  rfl

/-- 02.20 (RP6)–(RP10), THE EVENT OF THE SHARP CORRIDOR, for constant noise. Let every coordinate c
have an allowance ϖ_c > 0 and a bound G_c on its loading row's Euclidean norm, the activity, link
and value allowances at most ϖ_x, ϖ_W, ϖ_v, and let E_u be a measurable event of mass at least 1 −
ε_u (the world keeping the run's input in its region through H > 0, say). Then the realizations of
E_u on which the run is well constructed and every coordinate's innovation stays below its allowance
through H form a measurable event of mass at least 1 − min(1, ε_u + Σ over the coordinates with a
nonzero row of 2·exp(−ϖ_c²/(2G_c²H))). -/
theorem admitted_allowance_event {J : Type*} [Fintype J]
    (experiment : AdmittedExperiment Ω N n T Λ J) {H : ℝ≥0} (hH : 0 < H) {εu : ℝ}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ Eu ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∀ s ∈ Icc (0 : ℝ) H, ∀ c,
        |(experiment.data.toPhysicalBrownianData.globalData z).driver s.toNNReal c| < ϖ c := by
  set S := experiment.data.toPhysicalBrownianData with hS
  set μ := experiment.ground.μ with hμ
  have : IsProbabilityMeasure μ := experiment.ground.probability
  set M := experiment.constant.matrix
  set B := experiment.ground.brownian
  set Exc : Set Ω := {z | ∃ c, ∃ t ≤ H, ϖ c ≤ |loadedSum (M c) B t z|} with hExc
  have hExcμ : μ.real Exc ≤ ∑ c ∈ Finset.univ.filter (fun c ↦ M c ≠ 0),
      2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H))) :=
    loaded_excursion_union experiment.ground.isBrownian experiment.ground.joint_independent M H hH
      ϖ Gd hϖ hGd
  set bad := toMeasurable μ Exc
  have hbad : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hbadμ : μ.real bad = μ.real Exc := by simp only [bad, measureReal_def, measure_toMeasurable]
  have hgood_ae : μ {z | ¬ S.Good z} = 0 := ae_iff.mp (physicalBrownian_good_ae S)
  have hgm : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  set good := (Eu ∩ {z | S.Good z}) \ bad
  have hgoodm : MeasurableSet good := (hEu.inter hgm).diff hbad
  refine ⟨good, hgoodm, fun z hz ↦ hz.1.1, ?_, fun z hz s hs c ↦ ?_⟩
  · have hc : μ.real goodᶜ ≤ εu + μ.real Exc := by
      have hsub : goodᶜ ⊆ Euᶜ ∪ {z | ¬ S.Good z} ∪ bad := by
        intro z hz
        by_contra hn
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hn
        exact hz ⟨⟨hn.1.1, hn.1.2⟩, hn.2⟩
      have h1 := measureReal_mono hsub (μ := μ)
      have h2 := measureReal_union_le (μ := μ) (Euᶜ ∪ {z | ¬ S.Good z}) bad
      have h3 := measureReal_union_le (μ := μ) Euᶜ {z | ¬ S.Good z}
      have h4 : μ.real {z | ¬ S.Good z} = 0 := by rw [measureReal_def, hgood_ae]; rfl
      have h5 : μ.real Euᶜ ≤ εu := by
        have := probReal_add_probReal_compl (μ := μ) hEu
        linarith
      linarith
    have hcomp := probReal_add_probReal_compl (μ := μ) hgoodm
    by_cases hmin : 1 ≤ εu + ∑ c ∈ Finset.univ.filter (fun c ↦ M c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))
    · rw [min_eq_left hmin, sub_self]; exact measureReal_nonneg
    · rw [min_eq_right (le_of_not_ge hmin)]
      linarith
  · have hzG : S.Good z := hz.1.2
    have hnot : z ∉ Exc := fun h ↦ hz.2 (subset_toMeasurable μ Exc h)
    simp only [hExc, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    rw [admitted_driver_eq experiment hzG]
    exact hnot c s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)


/-- 02.20 (RP5)–(RP10), THE SHARP CORRIDOR ON AN EVENT, for any case of noise. For the experiment
from a fixed start s₀, the input event E_u, the box, drift and closure hypotheses of `box_closure`,
the held comparison and the Lipschitz and discrepancy bounds of `sharp_corridor` (the input and
attention discrepancies on every realization of E_u), and any event inside E_u on which every
coordinate's innovation stays below its allowance ϖ_c through H: on that event, at every time of
[0,H], every activity is within ε_x = (d₀ + 2ϖ_x + ε_T)e^{νL_*H} of its held comparison, every link
within ε_W, value within ε_v and trace within ε_r of the start's, and every score whose Lipschitz
constants on the box are L_Sx, L_Sv is within L_Sx·ε_x + L_Sv·ε_v of its held value. -/
theorem sharp_corridor_of_event {J : Type*} [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (s0 : PhysicalState N n T Λ)
    (hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0}
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalNoiseData.globalData z).input s ∈ Ureg)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l, experiment.data.toPhysicalNoiseData.data.rate l ≤ lam)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalNoiseData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalNoiseData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalNoiseData.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalNoiseData.data.activity.σ
      experiment.data.toPhysicalNoiseData.data.activity.g
      (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalNoiseData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalNoiseData.data.activity.σ
          experiment.data.toPhysicalNoiseData.data.activity.g
          (assembledInputs experiment.data.toPhysicalNoiseData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalNoiseData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalNoiseData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalNoiseData.data.residue r -
        experiment.data.toPhysicalNoiseData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ) -
        experiment.data.toPhysicalNoiseData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalNoiseData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalNoiseData.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖) volume 0 H)
    (hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖) volume 0 H)
    (hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).input w - ub w‖ ≤ Δu)
    (hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalNoiseData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalNoiseData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalNoiseData.globalData z).pulse w - qb w‖ ≤ Δq)
    (good : Set Ω) (hgsub : good ⊆ Eu)
    (hgξ : ∀ z ∈ good, ∀ s ∈ Icc (0 : ℝ) H, ∀ c,
      |(experiment.data.toPhysicalNoiseData.globalData z).driver s.toNNReal c| < ϖ c) :
    let d := experiment.data.toPhysicalNoiseData.data
    let ν := d.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ
    let Lstar := Lψ / d.activity.σ * ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    let εx := (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H)
    ∀ z ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        let st := (experiment.data.toPhysicalNoiseData.globalData z).state t
        (∀ i, |mindActivity st i - xb t i| ≤ εx) ∧
        (∀ i j, |mindRelation st i j - mindRelation s0.val i j| ≤ εW) ∧
        (∀ i b τ, |mindValue st i b τ - mindValue s0.val i b τ| ≤ εv) ∧
        (∀ i l, |mindTrace st i l - mindTrace s0.val i l| ≤ εr) ∧
        ∀ (Sc : ℝ → (Fin n → T → ℝ) → ℝ) (LSx LSv : ℝ), 0 ≤ LSx → 0 ≤ LSv →
          (∀ i x x' (v : Fin n → T → ℝ), 0 ≤ x → x ≤ X → 0 ≤ x' → x' ≤ X →
            (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ ρv) →
            |Sc x v - Sc x' (mindValue s0.val i)| ≤
              LSx * |x - x'| + LSv * ‖v - mindValue s0.val i‖) →
          ∀ i, |Sc (mindActivity st i) (mindValue st i) - Sc (xb t i) (mindValue s0.val i)| ≤
            LSx * εx + LSv * εv := by
  intro d ν εW εv εr LT Lstar εT εx z hz t ht
  set G := experiment.data.toPhysicalNoiseData.globalData z with hGdef
  have h0 : G.state 0 = s0.val := by
    rw [physicalGlobal_state_zero]
    change (experiment.start.state z).val = s0.val
    rw [hstart z]
  have hzE := hgsub hz
  have hξx : ∀ s ∈ Icc (0 : ℝ) H, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ ϖx :=
    fun s hs i ↦ (hgξ z hz s hs _).le.trans (hϖx i)
  have hξW : ∀ s ∈ Icc (0 : ℝ) H, ∀ i j, |G.driver s.toNNReal (.inl (i, j))| ≤ ϖW :=
    fun s hs i j ↦ (hgξ z hz s hs _).le.trans (hϖW i j)
  have hξv : ∀ s ∈ Icc (0 : ℝ) H, ∀ i b τ,
      |G.driver s.toNNReal (.inr (.inr (.inl (i, b, τ))))| ≤ ϖv :=
    fun s hs i b τ ↦ (hgξ z hz s hs _).le.trans (hϖv i b τ)
  have hLD' : ∀ w ∈ Icc (0 : ℝ) H, ∀ (ℓ : Fin N) (v : Fin n → T → ℝ),
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |G.data.drive (G.input w ℓ) (G.pulse w ℓ) v -
        G.data.drive (ub w ℓ) (qb w ℓ) (mindValue s0.val ℓ)| ≤
        Lu * |G.input w ℓ - ub w ℓ| + Lq * |G.pulse w ℓ - qb w ℓ| +
          Lv * ‖v - mindValue s0.val ℓ‖ :=
    fun w hw ℓ v hv ↦ hLD ℓ (G.input w) (ub w) (G.pulse w ℓ) (qb w ℓ) v (hEuU z hzE w hw)
      (hub w hw).2 (G.pulse_mem w ℓ) (hqb w hw ℓ) hv
  have hbox := G.box_closure (t1 := H) (H := H) le_rfl hXr (by rw [h0]; exact hr0) hlam hKW0 hKv0
    (hEuU z hzE) (by rw [h0]; exact hKW) (by rw [h0]; exact hKv) hξx hξW hξv hcW hcv
    (by rw [h0]; exact hcx) t ht
  have hcorr := G.sharp_corridor (t1 := H) (H := H) le_rfl hXr (by rw [h0]; exact hr0) hlam0
    hlam hKW0 hKv0 hϖx0 hϖW0 hϖv0 (hEuU z hzE) (by rw [h0]; exact hKW) (by rw [h0]; exact hKv)
    hξx hξW hξv hcW hcv (by rw [h0]; exact hcx) ub qb xb0 xb hub hqb hxb0
    (by unfold PhysicalGlobalData.heldTarget; rw [h0]; exact hTbi)
    (by unfold PhysicalGlobalData.heldTarget; rw [h0]; exact hxb)
    (by rw [h0]; exact hd0)
    (by rw [h0]; exact hLD')
    (by rw [h0]; exact hLR)
    (by rw [h0]; exact hLψ) hLu0 hLq0 hLv0 hLR0 hLψ0 (hui z hzE) (hqi z hzE) (hΔu z hzE)
    (hΔq z hzE)
  rw [h0] at hcorr hbox
  obtain ⟨hbx, -, hWb, hvb, hrb⟩ := hbox
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have hact : ∀ i, |mindActivity (G.state t) i - xb t i| ≤ εx := fun i ↦ hcorr t ht i
  have hval : ∀ i b τ, |mindValue (G.state t) i b τ - mindValue s0.val i b τ| ≤ εv :=
    fun i b τ ↦ (hvb i b τ).trans (by
      have := mul_le_mul_of_nonneg_left ht.2 hKv0; linarith)
  refine ⟨hact, fun i j ↦ (hWb i j).trans (by
      have := mul_le_mul_of_nonneg_left ht.2 hKW0; linarith), hval,
    fun i l ↦ (hrb i l).trans (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hlam0 ((hbx.1 i).1.trans
        ((hbx.1 i).2.trans hXr))))), fun Sc LSx LSv hLSx hLSv hSc i ↦ ?_⟩
  have hxbt : 0 ≤ xb t i ∧ xb t i ≤ X := by
    rw [hxb t ht i]
    have hsub : uIcc 0 t ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH0]; exact Icc_subset_Icc le_rfl ht.2
    have hb := expConv_bounds (M := 1 - d.activity.g) d.activity.ν_pos ht.1 (hxb0 i).1
      ((hTbi i).mono_set hsub)
      (fun w _ ↦ (assembledTarget_bounds d (ub w) (qb w) _ i).1)
      (fun w _ ↦ (assembledTarget_bounds d (ub w) (qb w) _ i).2.le)
    exact ⟨hb.1, hb.2.trans (hxb0 i).2⟩
  have hvn : ‖mindValue (G.state t) i - mindValue s0.val i‖ ≤ εv := by
    have hεv : 0 ≤ εv := by have := mul_nonneg hKv0 hH0; change 0 ≤ Kv * H + ϖv; linarith
    refine (pi_norm_le_iff_of_nonneg hεv).mpr fun b ↦ ?_
    refine (pi_norm_le_iff_of_nonneg hεv).mpr fun τ ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    exact hval i b τ
  have hS := hSc i (mindActivity (G.state t) i) (xb t i) (mindValue (G.state t) i) (hbx.1 i).1
    (hbx.1 i).2 hxbt.1 hxbt.2 (fun b τ ↦ (hvb i b τ).trans (by
      have := mul_le_mul_of_nonneg_left ht.2 hKv0; linarith))
  calc _ ≤ LSx * |mindActivity (G.state t) i - xb t i| +
        LSv * ‖mindValue (G.state t) i - mindValue s0.val i‖ := hS
    _ ≤ LSx * εx + LSv * εv := by gcongr; exact hact i


/-- 02.20 (RP5)–(RP10), THE SHARP CORRIDOR FOR CONSTANT NOISE. For the admitted experiment from a
fixed start s₀, with the per-coordinate allowances and loading-norm bounds of
`admitted_allowance_event`, the input event E_u, the box, drift and closure hypotheses of
`box_closure`, the held comparison and the Lipschitz and discrepancy bounds of `sharp_corridor`
(the input and attention discrepancies on every realization of E_u): on one measurable event of
mass at least 1 − min(1, ε_u + Σ_c 2exp(−ϖ_c²/(2G_c²H))), at every time of [0,H] every activity
is within ε_x = (d₀ + 2ϖ_x + ε_T)e^{νL_*H} of its held comparison, every link within ε_W, value
within ε_v and trace within ε_r of the start's, and every score S(x, v) whose activity and
value-array Lipschitz constants on the box are L_Sx, L_Sv is within L_Sx·ε_x + L_Sv·ε_v of its held
value S(x̄, v⁰). -/
theorem admitted_sharp_corridor {J : Type*} [Fintype J]
    (experiment : AdmittedExperiment Ω N n T Λ J) (s0 : PhysicalState N n T Λ)
    (hstart : ∀ z, experiment.start.state z = s0) {H : ℝ≥0} (hH : 0 < H)
    {X Xr ρW ρv KW Kv ϖx ϖW ϖv lam Lu Lq Lv LR Lψ Δu Δq d0 εu : ℝ}
    {Ureg : Set (Fin N → ℝ)}
    (ϖ Gd : CoordinateIndex (Fin N) n T Λ → ℝ) (hϖ : ∀ c, 0 < ϖ c)
    (hGd : ∀ c, Real.sqrt (loadNormSq (experiment.constant.matrix c)) ≤ Gd c)
    (hϖx : ∀ i, ϖ (.inr (.inl i)) ≤ ϖx) (hϖW : ∀ i j, ϖ (.inl (i, j)) ≤ ϖW)
    (hϖv : ∀ i b τ, ϖ (.inr (.inr (.inl (i, b, τ)))) ≤ ϖv)
    (hϖx0 : 0 ≤ ϖx) (hϖW0 : 0 ≤ ϖW) (hϖv0 : 0 ≤ ϖv)
    (Eu : Set Ω) (hEu : MeasurableSet Eu) (hEuμ : 1 - εu ≤ experiment.ground.μ.real Eu)
    (hEuU : ∀ z ∈ Eu, ∀ s ∈ Icc (0 : ℝ) H,
      (experiment.data.toPhysicalBrownianData.globalData z).input s ∈ Ureg)
    (hXr : X ≤ Xr) (hr0 : ∀ i l, mindTrace s0.val i l ≤ Xr) (hlam0 : 0 ≤ lam)
    (hlam : ∀ l, experiment.data.toPhysicalBrownianData.data.rate l ≤ lam)
    (hKW0 : 0 ≤ KW) (hKv0 : 0 ≤ Kv)
    (hKW : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i j, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s (.inl (i, j))| ≤ KW)
    (hKv : ∀ s, InCorridorBox s0.val X Xr ρW ρv s → ∀ u q : Fin N → ℝ, 0 ≤ u →
      u ∈ Ureg → (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ i b τ, |assembledDrift experiment.data.toPhysicalBrownianData.data u q s
        (.inr (.inr (.inl (i, b, τ))))| ≤ Kv)
    (hcW : KW * H + ϖW < ρW) (hcv : Kv * H + ϖv < ρv)
    (hcx : ∀ i, max (mindActivity s0.val i)
      (1 - experiment.data.toPhysicalBrownianData.data.activity.g) + 2 * ϖx ≤ X)
    (ub qb : ℝ → Fin N → ℝ) (xb0 : Fin N → ℝ) (xb : ℝ → Fin N → ℝ)
    (hub : ∀ w ∈ Icc (0 : ℝ) H, 0 ≤ ub w ∧ ub w ∈ Ureg)
    (hqb : ∀ w ∈ Icc (0 : ℝ) H, ∀ i, qb w i ∈ ({0, 1} : Set ℝ))
    (hxb0 : ∀ i, 0 ≤ xb0 i ∧
      max (xb0 i) (1 - experiment.data.toPhysicalBrownianData.data.activity.g) ≤ X)
    (hTbi : ∀ i, IntervalIntegrable (fun w ↦ normalizedTarget
      experiment.data.toPhysicalBrownianData.data.activity.σ
      experiment.data.toPhysicalBrownianData.data.activity.g
      (assembledInputs experiment.data.toPhysicalBrownianData.data (ub w) (qb w)
        (heldState s0.val (xb w))) i) volume 0 H)
    (hxb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, xb t i =
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν (xb0 i)
        (fun w ↦ normalizedTarget experiment.data.toPhysicalBrownianData.data.activity.σ
          experiment.data.toPhysicalBrownianData.data.activity.g
          (assembledInputs experiment.data.toPhysicalBrownianData.data (ub w) (qb w)
            (heldState s0.val (xb w))) i) t)
    (hd0 : ∀ i, |mindActivity s0.val i - xb0 i| ≤ d0)
    (hLD : ∀ (ℓ : Fin N) (u u' : Fin N → ℝ) (q q' : ℝ) (v : Fin n → T → ℝ), u ∈ Ureg →
      u' ∈ Ureg → q ∈ ({0, 1} : Set ℝ) → q' ∈ ({0, 1} : Set ℝ) →
      (∀ b τ, |v b τ - mindValue s0.val ℓ b τ| ≤ ρv) →
      |experiment.data.toPhysicalBrownianData.data.drive (u ℓ) q v -
        experiment.data.toPhysicalBrownianData.data.drive (u' ℓ) q' (mindValue s0.val ℓ)| ≤
        Lu * |u ℓ - u' ℓ| + Lq * |q - q'| + Lv * ‖v - mindValue s0.val ℓ‖)
    (hLR : ∀ (ℓ : Fin N) (r : Λ → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ Xr) →
      |experiment.data.toPhysicalBrownianData.data.residue r -
        experiment.data.toPhysicalBrownianData.data.residue (mindTrace s0.val ℓ)| ≤
        LR * ‖r - mindTrace s0.val ℓ‖)
    (hLψ : ∀ s s' (u u' q q' : Fin N → ℝ), InCorridorBox s0.val X Xr ρW ρv s →
      InCorridorBox s0.val X Xr ρW ρv s' → 0 ≤ u → u ∈ Ureg → 0 ≤ u' → u' ∈ Ureg →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ ℓ,
      |experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ) -
        experiment.data.toPhysicalBrownianData.data.transform.ψ
          (corridorRaw experiment.data.toPhysicalBrownianData.data u' q' s' ℓ)| ≤
        Lψ * |corridorRaw experiment.data.toPhysicalBrownianData.data u q s ℓ -
          corridorRaw experiment.data.toPhysicalBrownianData.data u' q' s' ℓ|)
    (hLu0 : 0 ≤ Lu) (hLq0 : 0 ≤ Lq) (hLv0 : 0 ≤ Lv) (hLR0 : 0 ≤ LR) (hLψ0 : 0 ≤ Lψ)
    (hui : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalBrownianData.globalData z).input w - ub w‖) volume 0 H)
    (hqi : ∀ z ∈ Eu, IntervalIntegrable (fun w ↦
      ‖(experiment.data.toPhysicalBrownianData.globalData z).pulse w - qb w‖) volume 0 H)
    (hΔu : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalBrownianData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalBrownianData.globalData z).input w - ub w‖ ≤ Δu)
    (hΔq : ∀ z ∈ Eu, ∀ t ∈ Icc (0 : ℝ) H,
      experiment.data.toPhysicalBrownianData.data.activity.ν * ∫ w in (0:ℝ)..t,
        Real.exp (-experiment.data.toPhysicalBrownianData.data.activity.ν * (t - w)) *
          ‖(experiment.data.toPhysicalBrownianData.globalData z).pulse w - qb w‖ ≤ Δq) :
    let d := experiment.data.toPhysicalBrownianData.data
    let ν := d.activity.ν
    let εW := KW * H + ϖW
    let εv := Kv * H + ϖv
    let εr := min Xr (lam * Xr * H)
    let LT := (Fintype.card (Fin N) : ℝ) * Lψ / d.activity.σ
    let Lstar := Lψ / d.activity.σ * ∑ ℓ, ∑ j, |mindRelation s0.val ℓ j|
    let εT := LT * ((Lv * εv + LR * εr + (Fintype.card (Fin N) : ℝ) * X * εW) *
      (1 - Real.exp (-ν * H)) + Lu * Δu + Lq * Δq)
    let εx := (d0 + 2 * ϖx + εT) * Real.exp (ν * Lstar * H)
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (εu + ∑ c ∈ Finset.univ.filter (fun c ↦ experiment.constant.matrix c ≠ 0),
        2 * Real.exp (-(ϖ c ^ 2 / (2 * Gd c ^ 2 * H)))) ≤ experiment.ground.μ.real good ∧
      ∀ z ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        let st := (experiment.data.toPhysicalBrownianData.globalData z).state t
        (∀ i, |mindActivity st i - xb t i| ≤ εx) ∧
        (∀ i j, |mindRelation st i j - mindRelation s0.val i j| ≤ εW) ∧
        (∀ i b τ, |mindValue st i b τ - mindValue s0.val i b τ| ≤ εv) ∧
        (∀ i l, |mindTrace st i l - mindTrace s0.val i l| ≤ εr) ∧
        ∀ (Sc : ℝ → (Fin n → T → ℝ) → ℝ) (LSx LSv : ℝ), 0 ≤ LSx → 0 ≤ LSv →
          (∀ i x x' (v : Fin n → T → ℝ), 0 ≤ x → x ≤ X → 0 ≤ x' → x' ≤ X →
            (∀ b τ, |v b τ - mindValue s0.val i b τ| ≤ ρv) →
            |Sc x v - Sc x' (mindValue s0.val i)| ≤
              LSx * |x - x'| + LSv * ‖v - mindValue s0.val i‖) →
          ∀ i, |Sc (mindActivity st i) (mindValue st i) - Sc (xb t i) (mindValue s0.val i)| ≤
            LSx * εx + LSv * εv := by
  intro d ν εW εv εr LT Lstar εT εx
  obtain ⟨good, hgm, hgsub, hgμ, hgξ⟩ :=
    admitted_allowance_event experiment hH ϖ Gd hϖ hGd Eu hEu hEuμ
  exact ⟨good, hgm, hgμ, sharp_corridor_of_event experiment.toNoise s0 hstart ϖ hϖx hϖW hϖv
    hϖx0 hϖW0 hϖv0 Eu hEuU hXr hr0 hlam0 hlam hKW0 hKv0 hKW hKv hcW hcv hcx ub qb xb0 xb hub hqb
    hxb0 hTbi hxb hd0 hLD hLR hLψ hLu0 hLq0 hLv0 hLR0 hLψ0 hui hqi hΔu hΔq good hgsub hgξ⟩

end Constant

end
end MindFormal
