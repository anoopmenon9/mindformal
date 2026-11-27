import MindFormal.Chapters.Ch04.LearningWindows
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
04.32 (C1)–(C3) and 04.23 (F5): value writes on a continuing-learning reference. A value
coordinate is its start plus the integral of its complete III drift; with the identity surprise
response that drift is the content's presence times the rate times the complete surprise; the
surprise's part forecast by a chosen set of contents is continuous along the reference.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.32 (C1): content i's value element b at horizon a on the reference of draw z. -/
def LearningRun.refValue (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (b : Fin n)
    (a : T) (t : ℝ) : ℝ :=
  C.refCoordinate z (.inr (.inr (.inl (i, b, a)))) t

/-- 04.32 (C1): III's complete surprise δ for element b at horizon a on the reference of
draw z, with that reference's own input. -/
def LearningRun.refSurprise (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (a : T) (b : Fin n)
    (t : ℝ) : ℝ :=
  assembledResidual C.data.toPhysicalNoiseData.data ((C.reference z).input t) (C.refState z t) a b

/-- 04.32 (C1): the part of the surprise forecast by the contents in M,
Σ_{j∈M}(ṗ_j-p_j/τ)v_j, on the reference of draw z. -/
def LearningRun.refForecast (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (M : Finset (Fin N))
    (a : T) (b : Fin n) (t : ℝ) : ℝ :=
  ∑ j ∈ M, (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z t) j -
    C.refPresence z j t / C.data.toPhysicalNoiseData.data.τ a) * C.refValue z j b a t

/-- 04.32 (C1): on the reference a value coordinate changes by the integral of its complete III
drift; values are not reflected. -/
theorem learningRun_value_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (b : Fin n) (a : T) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    C.refValue z i b a t1 - C.refValue z i b a t0 =
      ∫ s in t0..t1, C.refDrift z s (.inr (.inr (.inl (i, b, a)))) := by
  set R := C.reference z
  have hH := C.horizon.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
  have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
      volume 0 C.horizon :=
    ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have hsub (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ C.horizon) :
      IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a))))) volume 0 u :=
    hall.mono_set (by rw [uIcc_of_le hu0, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hu)
  have hcoord (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ C.horizon) : C.refValue z i b a u =
      R.start.val (.inr (.inr (.inl (i, b, a)))) +
        ∫ s in (0:ℝ)..u, C.refDrift z s (.inr (.inr (.inl (i, b, a)))) := by
    have h := learningReference_coordinate R ⟨u, hu0, hu⟩ (.inr (.inr (.inl (i, b, a))))
    simp only [mindFloor, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ite_false,
      add_zero] at h
    unfold LearningRun.refValue LearningRun.refCoordinate
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨hu0, hu⟩, h]
    rfl
  rw [hcoord t1 (h0.trans h01) h1, hcoord t0 h0 (h01.trans h1)]
  have := intervalIntegral.integral_interval_sub_left (hsub t1 (h0.trans h01) h1)
    (hsub t0 h0 (h01.trans h1))
  linarith

/-- 04.32 (C1): with the identity surprise response, content i's complete III drift on the
reference is its presence times the rate η_b times the complete surprise. -/
theorem learningRun_value_drift (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ) (z : Ω) (i : Fin N)
    (b : Fin n) (a : T) (t : ℝ) :
    C.refDrift z t (.inr (.inr (.inl (i, b, a)))) =
      C.refPresence z i t * C.data.toPhysicalNoiseData.data.η b * C.refSurprise z a b t := by
  simp only [LearningRun.refDrift, assembledDrift, Sum.elim_inr, Sum.elim_inl, hk]
  rfl

/-- 04.32 (C1): along the reference, the presence and the presence rate of every content are
continuous in time: traces stay nonnegative, where the positive-part extension of the regular
coefficient data agrees with the data. -/
theorem learningRun_presence_continuous (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (j : Fin N) :
    Continuous (fun t ↦ C.refPresence z j t) ∧
      Continuous (fun t ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data
        (C.refState z t) j) := by
  set d := C.data.toPhysicalNoiseData.data
  have hd : PhysicalCoefficientRegularity d := C.data.toPhysicalNoiseData.regular
  have hreg := extendMindData_regular d hd
  set x := fun t ↦ C.refState z t
  have hxc : Continuous x := ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have hxr (t : ℝ) (k : Fin N) : 0 ≤ mindTrace (x t) k := by
    simp only [x, LearningRun.refState, ContinuousMap.coe_IccExtend]
    exact ((C.reference z).physical _).2 k
  have htr (t : ℝ) (k : Fin N) : positiveVector (mindTrace (x t) k) = mindTrace (x t) k :=
    positiveVector_properties.2.2.2 _ (hxr t k)
  refine ⟨presence_path_continuous d hd x hxc hxr j, ?_⟩
  have heq : (fun t ↦ assembledPresenceRate d (x t) j) =
      fun t ↦ assembledPresenceRate (extendMindData d) (x t) j := by
    funext t
    simp only [assembledPresenceRate, extendMindData, Function.comp_apply, htr]
  change Continuous (fun t ↦ assembledPresenceRate d (x t) j)
  rw [heq]
  unfold assembledPresenceRate
  apply continuous_finsetSum
  intro l _
  apply Continuous.mul
  · apply Continuous.mul
    · exact (continuous_apply l).comp (hreg.derivative.continuous.comp
        (continuous_pi fun l ↦ (continuous_apply _).comp hxc))
    · exact continuous_const
  · exact ((continuous_apply _).comp hxc).sub ((continuous_apply _).comp hxc)

/-- 04.32 (C1): the forecast part of the surprise is continuous along the reference. -/
theorem learningRun_forecast_continuous (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (M : Finset (Fin N)) (a : T) (b : Fin n) : Continuous (C.refForecast z M a b) := by
  unfold LearningRun.refForecast
  apply continuous_finsetSum
  intro j _
  have hx : Continuous (fun t ↦ C.refState z t) :=
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  exact ((learningRun_presence_continuous C z j).2.sub
    ((learningRun_presence_continuous C z j).1.div_const _)).mul
    ((continuous_apply _).comp hx)

/-- 04.23 (F5): content i's calibrated rating R=ℓ·v_i at horizon a on the reference. -/
def LearningRun.refRating (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (ℓ : Fin n → ℝ) (i : Fin N)
    (a : T) (t : ℝ) : ℝ :=
  ∑ b, ℓ b * C.refValue z i b a t

/-- 04.23 (F5): content i's complete III drift on the reference, for any response k: its
presence times the rate η_b times the response to the complete surprise. -/
theorem learningRun_value_drift_response (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (b : Fin n) (a : T) (t : ℝ) :
    C.refDrift z t (.inr (.inr (.inl (i, b, a)))) =
      C.refPresence z i t * C.data.toPhysicalNoiseData.data.η b *
        C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' t) b := by
  simp only [LearningRun.refDrift, assembledDrift, Sum.elim_inr, Sum.elim_inl]
  rfl

/-- 04.23 (F5): the rating's write rate z=ℓ·(η⊙k(δ)) on the reference, the weighted response
to the surprise, for any response k. -/
def LearningRun.refRatingRate (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (ℓ : Fin n → ℝ) (a : T)
    (t : ℝ) : ℝ :=
  ∑ b, ℓ b * (C.data.toPhysicalNoiseData.data.η b *
    C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' t) b)

/-- 04.23 (F5): for any response, a rating on the reference changes by the integral of the
content's presence times the rating's write rate, which is interval integrable. -/
theorem learningRun_rating_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (ℓ : Fin n → ℝ) (i : Fin N) (a : T) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1)
    (h1 : t1 ≤ C.horizon) :
    IntervalIntegrable (fun s ↦ C.refPresence z i s * C.refRatingRate z ℓ a s) volume t0 t1 ∧
    C.refRating z ℓ i a t1 - C.refRating z ℓ i a t0 =
      ∫ s in t0..t1, C.refPresence z i s * C.refRatingRate z ℓ a s := by
  have hint (b : Fin n) : IntervalIntegrable
      (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a))))) volume t0 t1 := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc h0 h1)
  have hfun : (fun s ↦ C.refPresence z i s * C.refRatingRate z ℓ a s) =
      fun s ↦ ∑ b, ℓ b * C.refDrift z s (.inr (.inr (.inl (i, b, a)))) := by
    funext s
    simp only [LearningRun.refRatingRate, learningRun_value_drift_response C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hsum : IntervalIntegrable
      (fun s ↦ ∑ b, ℓ b * C.refDrift z s (.inr (.inr (.inl (i, b, a))))) volume t0 t1 :=
    (IntervalIntegrable.sum Finset.univ (fun b _ ↦ (hint b).const_mul (ℓ b))).congr
      (fun s _ ↦ by simp)
  rw [hfun]
  refine ⟨hsum, ?_⟩
  rw [intervalIntegral.integral_finsetSum (fun b _ ↦ (hint b).const_mul (ℓ b))]
  simp only [LearningRun.refRating, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [intervalIntegral.integral_const_mul, ← mul_sub,
    learningRun_value_change C z i b a h0 h01 h1]

/-- 04.26 (R2), 04.33 (TC8): on the reference of draw z, at an interior time t∈(0,H), every
trace of content i has derivative its D4 drift λ_l(x_i-r_il): the trace is its start plus the
integral of a continuous drift. -/
theorem learningRun_trace_hasDerivAt (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (l : Λ)
    {t : ℝ} (ht0 : 0 < t) (htH : t < C.horizon) :
    HasDerivAt (fun s ↦ mindTrace (C.refState z s) i l)
      (C.data.toPhysicalNoiseData.data.rate l *
        (C.refAct z i t - mindTrace (C.refState z t) i l)) t := by
  set R := C.reference z
  have hH := C.horizon.coe_nonneg
  set D : ℝ → ℝ := fun u ↦ C.data.toPhysicalNoiseData.data.rate l *
    (C.refAct z i u - mindTrace (C.refState z u) i l)
  have hx : Continuous (fun u ↦ C.refState z u) := (R.path.IccExtend hH).continuous
  have hD : Continuous D := continuous_const.mul
    (((continuous_apply _).comp hx).sub ((continuous_apply _).comp hx))
  have hF := (hD.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add
    (R.start.val (.inr (.inr (.inr (i, l)))))
  apply hF.congr_of_eventuallyEq
  have hnhds : Ioo (0:ℝ) C.horizon ∈ nhds t := Ioo_mem_nhds ht0 htH
  filter_upwards [hnhds] with s hs
  have h := learningReference_coordinate R ⟨s, hs.1.le, hs.2.le⟩ (.inr (.inr (.inr (i, l))))
  simp only [mindFloor, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero] at h
  simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend,
    IccExtend_of_mem _ _ ⟨hs.1.le, hs.2.le⟩]
  rw [h]
  rfl

/-- 04.26 (R2), 04.33 (TC8): at an interior time, a content's presence along the reference has
derivative the presence rate ṗ of D4 (the chain rule through the canonical gradient). -/
theorem learningRun_presence_hasDerivAt (C : LearningRun Ω N n T Λ J 𝒩)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (z : Ω) (i : Fin N) {t : ℝ} (ht0 : 0 < t) (htH : t < C.horizon) :
    HasDerivAt (fun s ↦ C.refPresence z i s)
      (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z t) i) t := by
  have hr : HasDerivAt (fun s ↦ mindTrace (C.refState z s) i)
      (fun l ↦ C.data.toPhysicalNoiseData.data.rate l *
        (C.refAct z i t - mindTrace (C.refState z t) i l)) t :=
    hasDerivAt_pi.mpr fun l ↦ learningRun_trace_hasDerivAt C z i l ht0 htH
  have hnn (s : ℝ) : 0 ≤ mindTrace (C.refState z s) i := fun l ↦ by
    simp only [LearningRun.refState, mindTrace, ContinuousMap.coe_IccExtend]
    exact ((C.reference z).physical _).2 i l
  have hmaps : MapsTo (fun s ↦ mindTrace (C.refState z s) i) univ {r | 0 ≤ r} :=
    fun s _ ↦ hnn s
  have hp := (hc _ (hnn t)).comp_hasDerivWithinAt t hr.hasDerivWithinAt hmaps
  rw [hasDerivWithinAt_univ] at hp
  convert hp using 1
  · rfl
  simp only [presenceDifferential, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, assembledPresenceRate]
  apply Finset.sum_congr rfl
  intro l _
  unfold LearningRun.refAct LearningRun.refCoordinate
  simp only [mindActivity, LearningRun.refState]
  ring

/-- 04.26 (R2), 04.33 (TC8): along the reference, ∫_{t₀}^{t₁} p ṗ = (p(t₁)²-p(t₀)²)/2 on
[t₀,t₁]⊆[0,H]: presence is continuous with derivative ṗ inside. -/
theorem learningRun_presence_sq_integral (C : LearningRun Ω N n T Λ J 𝒩)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (z : Ω) (i : Fin N) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    ∫ s in t0..t1, C.refPresence z i s *
        assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) i =
      (C.refPresence z i t1 ^ 2 - C.refPresence z i t0 ^ 2) / 2 := by
  have hpc := (learningRun_presence_continuous C z i).1
  have hrc := (learningRun_presence_continuous C z i).2
  rw [show (C.refPresence z i t1 ^ 2 - C.refPresence z i t0 ^ 2) / 2 =
    C.refPresence z i t1 ^ 2 / 2 - C.refPresence z i t0 ^ 2 / 2 by ring]
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h01
    ((hpc.pow 2).div_const 2).continuousOn
  · intro x hx
    have hd := learningRun_presence_hasDerivAt C hc z i (h0.trans_lt hx.1) (hx.2.trans_le h1)
    have := (hd.pow 2).div_const 2
    convert this.hasDerivWithinAt using 1
    simp
    ring
  · exact (hpc.mul hrc).intervalIntegrable _ _

/-- 04.26 (R2)–(R3), 04.33 (TC8)–(TC9): with the identity response and no primary delivery to
element b on [0,t]⊆[0,H], content i's value v=v_i(b,a) on the reference satisfies
|v(t)|≤e^{η(p₊²-p(0)²)/2}|v(0)|e^{-(η/τ)∫₀^t p²}+e^{ηp₊²/2}ηp₊Ω₊t, where p≤p₊ is its presence
and |Ω|≤Ω₊ bounds the other contents' forecast Σ_{j≠i}(ṗ_j-p_j/τ)v_j: III's own discount
of either sign, with every other content charged. -/
theorem learningRun_value_bound (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (hη : 0 < C.data.toPhysicalNoiseData.data.η b) (hτ : 0 < C.data.toPhysicalNoiseData.data.τ a)
    (z : Ω) (i : Fin N) (hpres : ∀ s, 0 ≤ C.refPresence z i s) {t pp Om : ℝ} (ht : 0 ≤ t)
    (htH : t ≤ C.horizon)
    (noDelivery : ∀ s ∈ Icc 0 t,
      C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b = 0)
    (presenceCap : ∀ s ∈ Icc 0 t, C.refPresence z i s ≤ pp)
    (otherBound : ∀ s ∈ Icc 0 t, |C.refForecast z (Finset.univ.erase i) a b s| ≤ Om) :
    |C.refValue z i b a t| ≤ Real.exp (C.data.toPhysicalNoiseData.data.η b *
        (pp ^ 2 - C.refPresence z i 0 ^ 2) / 2) * |C.refValue z i b a 0| *
        Real.exp (-(C.data.toPhysicalNoiseData.data.η b / C.data.toPhysicalNoiseData.data.τ a) *
          ∫ s in (0:ℝ)..t, C.refPresence z i s ^ 2) +
      Real.exp (C.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) *
        (C.data.toPhysicalNoiseData.data.η b * pp * Om * t) := by
  set d := C.data.toPhysicalNoiseData.data
  set η := d.η b
  set τ := d.τ a
  set p := fun s ↦ C.refPresence z i s
  set pr := fun s ↦ assembledPresenceRate d (C.refState z s) i
  set Ωo := fun s ↦ C.refForecast z (Finset.univ.erase i) a b s
  set v := fun s ↦ C.refValue z i b a s
  have hpc : Continuous p := (learningRun_presence_continuous C z i).1
  have hrc : Continuous pr := (learningRun_presence_continuous C z i).2
  have hΩc : Continuous Ωo := learningRun_forecast_continuous C z _ a b
  have hvc : Continuous v := ((continuous_apply _).comp
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous)
  -- the surprise splits into i's own discount and the other contents' forecast
  have hsurp : ∀ s ∈ Icc 0 t, C.refSurprise z a b s = (pr s - p s / τ) * v s + Ωo s := by
    intro s hs
    simp only [LearningRun.refSurprise, assembledResidual, noDelivery s hs, zero_add, Ωo,
      LearningRun.refForecast, pr, p, v, LearningRun.refValue, LearningRun.refPresence]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rfl
  set μ := fun s ↦ -(η * p s * (pr s - p s / τ))
  set F := fun s ↦ η * p s * Ωo s
  have hμc : Continuous μ := ((continuous_const.mul hpc).mul (hrc.sub (hpc.div_const _))).neg
  have hFc : Continuous F := (continuous_const.mul hpc).mul hΩc
  have hw : ∀ s ∈ Icc 0 t,
      v s = v 0 + (∫ u in (0:ℝ)..s, (F u - μ u * v u)) + (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have hch := learningRun_value_change C z i b a le_rfl hs.1 (hs.2.trans htH)
    simp only [add_zero]
    have : (∫ u in (0:ℝ)..s, (F u - μ u * v u)) =
        ∫ u in (0:ℝ)..s, C.refDrift z u (.inr (.inr (.inl (i, b, a)))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hs.1] at hu
      dsimp only
      rw [learningRun_value_drift C hk, hsurp u ⟨hu.1, hu.2.trans hs.2⟩]
      simp only [F, μ, p, v]
      ring
    rw [this]
    simp only [v] at hch ⊢
    linarith
  have hlv := linear_variation ht v (fun _ ↦ 0) μ F (hμc.intervalIntegrable _ _)
    (hFc.intervalIntegrable _ _) hvc continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at hlv
  -- the integrating exponent: -∫_s^t μ = η(p(t)²-p(s)²)/2-(η/τ)∫_s^t p²
  have hexpo : ∀ s ∈ Icc 0 t, -(∫ u in s..t, μ u) =
      η * (p t ^ 2 - p s ^ 2) / 2 - η / τ * ∫ u in s..t, p u ^ 2 := by
    intro s hs
    have hsq := learningRun_presence_sq_integral C hc z i hs.1 hs.2 htH
    have i1 : IntervalIntegrable (fun u ↦ -(η * (p u * pr u))) volume s t :=
      (continuous_const.mul (hpc.mul hrc)).neg.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u ↦ η / τ * p u ^ 2) volume s t :=
      (continuous_const.mul (hpc.pow 2)).intervalIntegrable _ _
    have : (∫ u in s..t, μ u) = -(η * ∫ u in s..t, p u * pr u) + η / τ * ∫ u in s..t, p u ^ 2 := by
      have hc' : (∫ u in s..t, μ u) =
          ∫ u in s..t, (-(η * (p u * pr u)) + η / τ * p u ^ 2) :=
        intervalIntegral.integral_congr (fun u _ ↦ by simp only [μ]; field_simp; ring)
      rw [hc', intervalIntegral.integral_add i1 i2, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [this]
    simp only [p, pr] at hsq ⊢
    rw [hsq]
    ring
  have hsplit : ∀ s ∈ Icc 0 t,
      (∫ u in (0:ℝ)..s, μ u) - ∫ u in (0:ℝ)..t, μ u = -(∫ u in s..t, μ u) := by
    intro s _
    have := intervalIntegral.integral_interval_sub_left (μ := volume)
      (hμc.intervalIntegrable 0 t) (hμc.intervalIntegrable 0 s)
    linarith
  have hterm : Real.exp (-∫ u in (0:ℝ)..t, μ u) * (∫ s in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) =
      ∫ s in (0:ℝ)..t, Real.exp (-(∫ u in s..t, μ u)) * F s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [← mul_assoc, ← Real.exp_add, ← hsplit s hs]
    ring_nf
  have hpt : p t ^ 2 ≤ pp ^ 2 := by
    have h1 := hpres t
    have h2 := presenceCap t ⟨ht, le_rfl⟩
    nlinarith
  have hfirst : Real.exp (-∫ u in (0:ℝ)..t, μ u) ≤ Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) *
      Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, p s ^ 2) := by
    rw [← Real.exp_add, hexpo 0 ⟨le_rfl, ht⟩]
    apply Real.exp_le_exp.mpr
    have : η * (p t ^ 2 - p 0 ^ 2) / 2 ≤ η * (pp ^ 2 - p 0 ^ 2) / 2 := by nlinarith
    linarith
  have hOm : 0 ≤ Om := (abs_nonneg _).trans (otherBound 0 ⟨le_rfl, ht⟩)
  have hsecond : ‖∫ s in (0:ℝ)..t, Real.exp (-(∫ u in s..t, μ u)) * F s‖ ≤
      Real.exp (η * pp ^ 2 / 2) * (η * pp * Om) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le ht] at hs
    have hsI : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(∫ u in s..t, μ u)) ≤ Real.exp (η * pp ^ 2 / 2) := by
      rw [hexpo s hsI]
      apply Real.exp_le_exp.mpr
      have hint : 0 ≤ ∫ u in s..t, p u ^ 2 :=
        intervalIntegral.integral_nonneg hsI.2 (fun u _ ↦ sq_nonneg _)
      have hps := sq_nonneg (p s)
      have : 0 ≤ η / τ * ∫ u in s..t, p u ^ 2 := mul_nonneg (div_pos hη hτ).le hint
      nlinarith
    have hF : |F s| ≤ η * pp * Om := by
      have hps : |p s| = p s := abs_of_nonneg (hpres s)
      simp only [F, abs_mul, abs_of_pos hη, hps]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (presenceCap s hsI) hη.le) (otherBound s hsI)
        (abs_nonneg _) (mul_nonneg hη.le ((hpres s).trans (presenceCap s hsI)))
    exact mul_le_mul he hF (abs_nonneg _) (Real.exp_pos _).le
  rw [sub_zero, abs_of_nonneg ht] at hsecond
  rw [Real.norm_eq_abs] at hsecond
  simp only [v] at hlv ⊢
  rw [hlv, mul_add, hterm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-∫ u in (0:ℝ)..t, μ u) * |C.refValue z i b a 0| ≤
        Real.exp (η * (pp ^ 2 - p 0 ^ 2) / 2) *
          Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, p s ^ 2) * |C.refValue z i b a 0| :=
          mul_le_mul_of_nonneg_right hfirst (abs_nonneg _)
      _ = _ := by simp only [p]; ring
  · calc |∫ s in (0:ℝ)..t, Real.exp (-(∫ u in s..t, μ u)) * F s| ≤
        Real.exp (η * pp ^ 2 / 2) * (η * pp * Om) * t := hsecond
      _ = _ := by ring

/-- 04.26 (R5): on the reference a trace changes by the integral of its D4 drift; traces are
not reflected. -/
theorem learningRun_trace_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (l : Λ)
    {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    C.refCoordinate z (.inr (.inr (.inr (i, l)))) t1 -
        C.refCoordinate z (.inr (.inr (.inr (i, l)))) t0 =
      ∫ s in t0..t1, C.refDrift z s (.inr (.inr (.inr (i, l)))) := by
  set R := C.reference z
  have hH := C.horizon.coe_nonneg
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inr (.inr (i, l))))
  have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inr (i, l)))))
      volume 0 C.horizon :=
    ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have hsub (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ C.horizon) :
      IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inr (i, l))))) volume 0 u :=
    hall.mono_set (by rw [uIcc_of_le hu0, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl hu)
  have hcoord (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ C.horizon) :
      C.refCoordinate z (.inr (.inr (.inr (i, l)))) u =
      R.start.val (.inr (.inr (.inr (i, l)))) +
        ∫ s in (0:ℝ)..u, C.refDrift z s (.inr (.inr (.inr (i, l)))) := by
    have h := learningReference_coordinate R ⟨u, hu0, hu⟩ (.inr (.inr (.inr (i, l))))
    simp only [mindFloor, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero] at h
    unfold LearningRun.refCoordinate
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨hu0, hu⟩, h]
    rfl
  rw [hcoord t1 (h0.trans h01) h1, hcoord t0 h0 (h01.trans h1)]
  have := intervalIntegral.integral_interval_sub_left (hsub t1 (h0.trans h01) h1)
    (hsub t0 h0 (h01.trans h1))
  linarith

/-- 04.26 (R5), 04.33 (TC10): on the reference, a trace r_il obeys r(t)≥r(0)e^{-λ_l t}: its D4
drift λ_l(x_i-r) is at least -λ_l r because activity is nonnegative. -/
theorem learningRun_trace_lower (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (l : Λ)
    (hlr : 0 < C.data.toPhysicalNoiseData.data.rate l) {t : ℝ} (ht : 0 ≤ t)
    (htH : t ≤ C.horizon) :
    C.refCoordinate z (.inr (.inr (.inr (i, l)))) 0 *
        Real.exp (-C.data.toPhysicalNoiseData.data.rate l * t) ≤
      C.refCoordinate z (.inr (.inr (.inr (i, l)))) t := by
  set lr := C.data.toPhysicalNoiseData.data.rate l
  set r := fun s ↦ C.refCoordinate z (.inr (.inr (.inr (i, l)))) s
  set x := fun s ↦ C.refAct z i s
  have hx : Continuous (fun u ↦ C.refState z u) :=
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous
  have hrc : Continuous r := (continuous_apply _).comp hx
  have hxc : Continuous x := (continuous_apply _).comp hx
  have hw : ∀ s ∈ Icc 0 t, r s = r 0 + (∫ u in (0:ℝ)..s, (lr * x u - lr * r u)) +
      (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have h := learningRun_trace_change C z i l le_rfl hs.1 (hs.2.trans htH)
    simp only [add_zero, r, x]
    have hint : (∫ u in (0:ℝ)..s, (lr * C.refAct z i u -
        lr * C.refCoordinate z (.inr (.inr (.inr (i, l)))) u)) =
        ∫ u in (0:ℝ)..s, C.refDrift z u (.inr (.inr (.inr (i, l)))) :=
      intervalIntegral.integral_congr (fun u _ ↦ by
        simp only [lr, LearningRun.refDrift, assembledDrift, Sum.elim_inr, LearningRun.refAct,
          LearningRun.refCoordinate, LearningRun.refState, mindActivity, mindTrace]
        ring)
    rw [hint, ← h]
    ring
  have hlv := linear_variation ht r (fun _ ↦ 0) (fun _ ↦ lr) (fun u ↦ lr * x u)
    intervalIntegrable_const ((continuous_const.mul hxc).intervalIntegrable _ _) hrc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hlv
  change r t = _ at hlv
  change r 0 * _ ≤ r t
  rw [hlv]
  have hint : 0 ≤ ∫ s in (0:ℝ)..t, Real.exp (s * lr) * (lr * x s) :=
    intervalIntegral.integral_nonneg ht (fun s _ ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg hlr.le (learningRun_refAct_nonneg C z i s)))
  have he : Real.exp (-(t * lr)) = Real.exp (-lr * t) := by congr 1; ring
  rw [he]
  have hep := Real.exp_pos (-lr * t)
  nlinarith

/-- 04.26 (R5): ∫₀^t C₀²e^{-2λs}ds=C₀²(1-e^{-2λt})/(2λ). -/
theorem exposure_integral {lr C0 t : ℝ} (hlr0 : 0 < lr) :
    ∫ s in (0:ℝ)..t, C0 ^ 2 * Real.exp (-2 * lr * s) =
      C0 ^ 2 * (1 - Real.exp (-2 * lr * t)) / (2 * lr) := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ -(C0 ^ 2 * Real.exp (-2 * lr * s)) / (2 * lr))
      (C0 ^ 2 * Real.exp (-2 * lr * x)) x := by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-2 * lr * s)) (Real.exp (-2 * lr * x) * (-2 * lr)) x :=
      ((hasDerivAt_id x).const_mul (-2 * lr)).exp.congr_deriv (by simp)
    convert ((h1.const_mul (C0 ^ 2)).neg).div_const (2 * lr) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      continuous_id))).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- 04.26 (R4)–(R6), 04.33 (TC10): on the reference of draw z, in the scalar-value class (identity
response, no delivery to b, presence the single trace r_il with rate λ>0), with attention read
Y=x+ζv, activity at most x₊ and presence at most p₊ through [0,H], start presence at least C₀≥0
and start value at most V₀ in magnitude, other contents' forecast at most Ω₊, the exposure
level Q>0 with |ζ|e^{η(p₊²-C₀²)/2}V₀e^{-(η/τ)Q}+x₊+|ζ|e^{ηp₊²/2}ηp₊Ω₊H≤ι-γ and Q<C₀²/(2λ):
from t_end=-(1/2λ)log(1-2λQ/C₀²) through H the reference attention score is at most ι-γ. -/
theorem learningRun_attention_end (C : LearningRun Ω N n T Λ J 𝒩)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ = δ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (hη : 0 < C.data.toPhysicalNoiseData.data.η b) (hτ : 0 < C.data.toPhysicalNoiseData.data.τ a)
    (z : Ω) (i : Fin N) (l : Λ) (hpres : ∀ s, 0 ≤ C.refPresence z i s)
    (hlr : 0 < C.data.toPhysicalNoiseData.data.rate l) {ζ xp pp C0 V0 Om Q ι γ : ℝ}
    (hC0 : 0 ≤ C0)
    (noDelivery : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b = 0)
    (presenceTrace : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.refPresence z i s = C.refCoordinate z (.inr (.inr (.inr (i, l)))) s)
    (attentionRead : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      C.refAttention z i s = C.refAct z i s + ζ * C.refValue z i b a s)
    (activityCap : ∀ s ∈ Icc 0 (C.horizon : ℝ), C.refAct z i s ≤ xp)
    (presenceCap : ∀ s ∈ Icc 0 (C.horizon : ℝ), C.refPresence z i s ≤ pp)
    (presenceStart : C0 ≤ C.refPresence z i 0) (valueStart : |C.refValue z i b a 0| ≤ V0)
    (otherBound : ∀ s ∈ Icc 0 (C.horizon : ℝ),
      |C.refForecast z (Finset.univ.erase i) a b s| ≤ Om)
    (hQ : 0 < Q) (hQC : Q < C0 ^ 2 / (2 * C.data.toPhysicalNoiseData.data.rate l))
    (exposureMargin : |ζ| * Real.exp (C.data.toPhysicalNoiseData.data.η b * (pp ^ 2 - C0 ^ 2) / 2) *
        V0 * Real.exp (-(C.data.toPhysicalNoiseData.data.η b /
          C.data.toPhysicalNoiseData.data.τ a) * Q) + xp +
        |ζ| * (Real.exp (C.data.toPhysicalNoiseData.data.η b * pp ^ 2 / 2) *
          (C.data.toPhysicalNoiseData.data.η b * pp * Om * C.horizon)) ≤ ι - γ) :
    ∀ t ∈ Icc (-(1 / (2 * C.data.toPhysicalNoiseData.data.rate l)) *
        Real.log (1 - 2 * C.data.toPhysicalNoiseData.data.rate l * Q / C0 ^ 2))
        (C.horizon : ℝ), C.refAttention z i t ≤ ι - γ := by
  intro t ht
  set lr := C.data.toPhysicalNoiseData.data.rate l
  set η := C.data.toPhysicalNoiseData.data.η b
  set τ := C.data.toPhysicalNoiseData.data.τ a
  have hC0p : 0 < C0 := by
    by_contra h
    have : C0 = 0 := le_antisymm (not_lt.mp h) hC0
    rw [this] at hQC
    simp at hQC
    linarith
  have harg : 0 < 1 - 2 * lr * Q / C0 ^ 2 := by
    have : 2 * lr * Q / C0 ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * lr)).mp hQC
      linarith
    linarith
  have ht0 : 0 ≤ t := by
    have hl : Real.log (1 - 2 * lr * Q / C0 ^ 2) ≤ 0 := Real.log_nonpos harg.le (by
      have : 0 ≤ 2 * lr * Q / C0 ^ 2 := by positivity
      linarith)
    have : 0 ≤ -(1 / (2 * lr)) * Real.log (1 - 2 * lr * Q / C0 ^ 2) := by
      have : 0 < 1 / (2 * lr) := by positivity
      nlinarith
    linarith [ht.1]
  have htH := ht.2
  -- exposure: ∫₀^t p² ≥ Q
  have hlower : ∀ s ∈ Icc 0 t, C0 ^ 2 * Real.exp (-2 * lr * s) ≤ C.refPresence z i s ^ 2 := by
    intro s hs
    have hsH : s ∈ Icc 0 (C.horizon : ℝ) := ⟨hs.1, hs.2.trans htH⟩
    have htr := learningRun_trace_lower C z i l hlr hs.1 hsH.2
    rw [← presenceTrace s hsH, ← presenceTrace 0 ⟨le_rfl, C.horizon.coe_nonneg⟩] at htr
    have h1 : C0 * Real.exp (-lr * s) ≤ C.refPresence z i s :=
      (mul_le_mul_of_nonneg_right presenceStart (Real.exp_pos _).le).trans htr
    have h2 : 0 ≤ C0 * Real.exp (-lr * s) := mul_nonneg hC0 (Real.exp_pos _).le
    have h3 : (C0 * Real.exp (-lr * s)) ^ 2 = C0 ^ 2 * Real.exp (-2 * lr * s) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [← h3]
    exact pow_le_pow_left₀ h2 h1 2
  have hexposure : Q ≤ ∫ s in (0:ℝ)..t, C.refPresence z i s ^ 2 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun s ↦ C0 ^ 2 * Real.exp (-2 * lr * s)) (g := fun s ↦ C.refPresence z i s ^ 2) ht0
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        continuous_id))).intervalIntegrable _ _)
      (((learningRun_presence_continuous C z i).1.pow 2).intervalIntegrable _ _) hlower
    rw [exposure_integral hlr] at hm
    have he : Real.exp (-2 * lr * t) ≤ 1 - 2 * lr * Q / C0 ^ 2 := by
      have : -2 * lr * t ≤ Real.log (1 - 2 * lr * Q / C0 ^ 2) := by
        have h1 := ht.1
        have : 0 < 1 / (2 * lr) := by positivity
        field_simp at h1 ⊢
        nlinarith
      calc Real.exp (-2 * lr * t) ≤ Real.exp (Real.log (1 - 2 * lr * Q / C0 ^ 2)) :=
            Real.exp_le_exp.mpr this
        _ = _ := Real.exp_log harg
    have : Q ≤ C0 ^ 2 * (1 - Real.exp (-2 * lr * t)) / (2 * lr) := by
      rw [le_div_iff₀ (by positivity)]
      have : 2 * lr * Q / C0 ^ 2 * C0 ^ 2 = 2 * lr * Q := by field_simp
      nlinarith
    linarith
  -- the value bound and the read
  have hv := learningRun_value_bound C hk hc hη hτ z i hpres ht0 htH
    (fun s hs ↦ noDelivery s ⟨hs.1, hs.2.trans htH⟩)
    (fun s hs ↦ presenceCap s ⟨hs.1, hs.2.trans htH⟩)
    (fun s hs ↦ otherBound s ⟨hs.1, hs.2.trans htH⟩)
  have hA : Real.exp (η * (pp ^ 2 - C.refPresence z i 0 ^ 2) / 2) ≤
      Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    have : C0 ^ 2 ≤ C.refPresence z i 0 ^ 2 := pow_le_pow_left₀ hC0 presenceStart 2
    nlinarith
  have hE : Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, C.refPresence z i s ^ 2) ≤
      Real.exp (-(η / τ) * Q) := by
    apply Real.exp_le_exp.mpr
    have : 0 < η / τ := div_pos hη hτ
    nlinarith
  have hOm : 0 ≤ Om := (abs_nonneg _).trans (otherBound 0 ⟨le_rfl, C.horizon.coe_nonneg⟩)
  have hpp : 0 ≤ pp := (hpres 0).trans (presenceCap 0 ⟨le_rfl, C.horizon.coe_nonneg⟩)
  have hrest : Real.exp (η * pp ^ 2 / 2) * (η * pp * Om * t) ≤
      Real.exp (η * pp ^ 2 / 2) * (η * pp * Om * C.horizon) := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have : 0 ≤ η * pp * Om := by positivity
    nlinarith
  have hvb : |C.refValue z i b a t| ≤ Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) * V0 *
      Real.exp (-(η / τ) * Q) + Real.exp (η * pp ^ 2 / 2) * (η * pp * Om * C.horizon) := by
    have hV0 : 0 ≤ V0 := (abs_nonneg _).trans valueStart
    have h1 : Real.exp (η * (pp ^ 2 - C.refPresence z i 0 ^ 2) / 2) * |C.refValue z i b a 0| *
        Real.exp (-(η / τ) * ∫ s in (0:ℝ)..t, C.refPresence z i s ^ 2) ≤
        Real.exp (η * (pp ^ 2 - C0 ^ 2) / 2) * V0 * Real.exp (-(η / τ) * Q) := by
      apply mul_le_mul (mul_le_mul hA valueStart (abs_nonneg _) (Real.exp_pos _).le) hE
        (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hV0)
    linarith
  have hread := attentionRead t ⟨ht0, htH⟩
  have hx := activityCap t ⟨ht0, htH⟩
  have hzv : ζ * C.refValue z i b a t ≤ |ζ| * |C.refValue z i b a t| := by
    rw [← abs_mul]; exact le_abs_self _
  have := mul_le_mul_of_nonneg_left hvb (abs_nonneg ζ)
  rw [hread]
  nlinarith

end
end MindFormal
