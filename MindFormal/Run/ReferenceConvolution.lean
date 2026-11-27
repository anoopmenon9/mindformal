import MindFormal.Run.ChapterBundles
import MindFormal.Run.AssembledContinuation
import MindFormal.Run.LearningReference
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
ORDER O01 additive module. Exact deterministic identities for a verified
continuing reference of the admitted constant-amplitude mind: each activity
coordinate is the exponential convolution of its complete target, with the
activity-floor regulator proved inactive; every signed coordinate is its start
plus the integral of its complete drift coordinate. No run, corridor or
behavioral conclusion is assumed.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 05.26 (HW7): for a scalar path p reflected at zero from
x0+integral(nu(T-p)), the product rule for the absolutely continuous free
input gives exp(nu t)F(t)=x0+nu integral exp(nu s)(T-k) with k the regulator. -/
theorem reflected_linear_weighted {H ν x0 : ℝ} (hH : 0 ≤ H)
    (Tg : ℝ → ℝ) (p Fc : C(HorizonTime H, ℝ))
    (hint : IntervalIntegrable (fun s ↦ ν * (Tg s - p.IccExtend hH s)) volume 0 H)
    (hF : ∀ τ : HorizonTime H, Fc τ = x0 + ∫ s in (0:ℝ)..τ, ν * (Tg s - p.IccExtend hH s))
    (hp : ∀ τ, p τ = Fc τ + floorRegulator Fc τ) (τ : HorizonTime H) :
    Real.exp (ν * τ) * Fc τ = x0 + ν * ∫ s in (0:ℝ)..τ,
      Real.exp (ν * s) * (Tg s - (floorRegulatorCM Fc).IccExtend hH s) := by
  set h : ℝ → ℝ := fun s ↦ ν * (Tg s - p.IccExtend hH s) with hh
  have hτ0 : (0:ℝ) ≤ τ := τ.property.1
  have hint' : IntervalIntegrable h volume 0 τ :=
    hint.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl τ.property.2)
  set G : ℝ → ℝ := fun s ↦ x0 + ∫ u in (0:ℝ)..s, h u with hG
  have hGac : AbsolutelyContinuousOnInterval G 0 τ := by
    have h1 := hint'.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x0) 0 τ :=
      (LipschitzWith.const x0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.add h1
  set E : ℝ → ℝ := fun s ↦ Real.exp (ν * s) with hE
  have hEd (x : ℝ) : HasDerivAt E (ν * Real.exp (ν * x)) x := by
    have := ((hasDerivAt_id x).const_mul ν).exp
    simpa [hE, mul_comm] using this
  have hEac : AbsolutelyContinuousOnInterval E 0 τ := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hprod := hGac.integral_deriv_mul_eq_sub hEac
  have hderiv : ∀ᵐ x, x ∈ uIoc (0:ℝ) τ →
      deriv G x * E x + G x * deriv E x =
        ν * (Real.exp (ν * x) * (Tg x - (floorRegulatorCM Fc).IccExtend hH x)) := by
    filter_upwards [hint'.ae_hasDerivAt_integral] with x hx hxI
    have hxc : x ∈ uIcc (0:ℝ) τ := uIoc_subset_uIcc hxI
    have hd := (hx hxc 0 left_mem_uIcc).const_add x0
    rw [hd.deriv, (hEd x).deriv]
    have hxH : x ∈ Icc 0 H := by
      rw [uIoc_of_le hτ0] at hxI
      exact ⟨hxI.1.le, hxI.2.trans τ.property.2⟩
    have hpe : p.IccExtend hH x = G x + (floorRegulatorCM Fc).IccExtend hH x := by
      rw [ContinuousMap.coe_IccExtend, ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ hxH,
        IccExtend_of_mem hH _ hxH, hp, hF]
      rfl
    simp only [hh, hE]
    rw [hpe]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_const_mul] at hprod
  have hGτ : G τ = Fc τ := (hF τ).symm
  have hG0 : G 0 = x0 := by simp [hG]
  rw [hGτ, hG0] at hprod
  simp only [hE, mul_zero, Real.exp_zero, mul_one] at hprod
  linarith

/-- 05.26 (HW7): for any rate nu and horizon point, the integral of
nu exp(nu s) over [0,t] is exp(nu t)-1. -/
theorem exp_rate_integral (ν t : ℝ) :
    ν * ∫ s in (0:ℝ)..t, Real.exp (ν * s) = Real.exp (ν * t) - 1 := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (ν * s)) (ν * Real.exp (ν * x)) x := by
    have := ((hasDerivAt_id x).const_mul ν).exp
    simpa [mul_comm] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  simp

/-- 02.20, 05.26 (HW7): the floor never acts on a scalar path reflected at zero from
x0+integral(nu(T-p)) with nu>0, x0>=0 and a nonnegative target T: its regulator is zero at every
time. At zero the drift nu(T-0) points inward. The weighted identity gives
exp(nu s)F(s) >= -k(s)(exp(nu s)-1) for the free input F and regulator k; at the time where k(t)
is attained, -F(s)=k(t)>0 would then force k(t)<=0. -/
theorem reflected_linear_regulator_zero {H ν x0 : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hx0 : 0 ≤ x0)
    (Tg : ℝ → ℝ) (hT : ∀ s ∈ Icc 0 H, 0 ≤ Tg s) (p Fc : C(HorizonTime H, ℝ))
    (hint : IntervalIntegrable (fun s ↦ ν * (Tg s - p.IccExtend hH s)) volume 0 H)
    (hF : ∀ τ : HorizonTime H, Fc τ = x0 + ∫ s in (0:ℝ)..τ, ν * (Tg s - p.IccExtend hH s))
    (hp : ∀ τ, p τ = Fc τ + floorRegulator Fc τ) (τ : HorizonTime H) :
    floorRegulator Fc τ = 0 := by
  set k : C(HorizonTime H, ℝ) := floorRegulatorCM Fc with hk
  have hpe_cont : Continuous (p.IccExtend hH) := (p.IccExtend hH).continuous
  have hTint : IntervalIntegrable Tg volume 0 H := by
    have h1 := (hint.const_mul (1/ν)).add (hpe_cont.intervalIntegrable 0 H)
    refine h1.congr ?_
    intro s _
    field_simp
    ring
  have hexpc : Continuous (fun s : ℝ ↦ Real.exp (ν * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hkc : Continuous (k.IccExtend hH) := (k.IccExtend hH).continuous
  have hkm : Monotone k := floorRegulator_monotone Fc
  have hW := reflected_linear_weighted hH Tg p Fc hint hF hp
  have hlow (σ : HorizonTime H) :
      -(k σ * (Real.exp (ν * σ) - 1)) ≤ Real.exp (ν * σ) * Fc σ := by
    have hσ0 : (0:ℝ) ≤ σ := σ.property.1
    have hTσ : IntervalIntegrable Tg volume 0 σ := hTint.mono_set (by
      rw [uIcc_of_le hσ0, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl σ.property.2)
    have hsplit : (∫ s in (0:ℝ)..σ, Real.exp (ν * s) * (Tg s - k.IccExtend hH s)) =
        (∫ s in (0:ℝ)..σ, Real.exp (ν * s) * Tg s) -
          ∫ s in (0:ℝ)..σ, Real.exp (ν * s) * k.IccExtend hH s := by
      rw [← intervalIntegral.integral_sub]
      · congr 1
        funext s
        ring
      · exact hTσ.continuousOn_mul hexpc.continuousOn
      · exact (hexpc.mul hkc).intervalIntegrable _ _
    have hTpos : 0 ≤ ∫ s in (0:ℝ)..σ, Real.exp (ν * s) * Tg s := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hσ0
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_nonneg (Real.exp_pos _).le (hT s ⟨hs.1, hs.2.trans σ.property.2⟩)
    have hkle : (∫ s in (0:ℝ)..σ, Real.exp (ν * s) * k.IccExtend hH s) ≤
        ∫ s in (0:ℝ)..σ, Real.exp (ν * s) * k σ := by
      apply intervalIntegral.integral_mono_on hσ0 ((hexpc.mul hkc).intervalIntegrable _ _)
        ((hexpc.mul continuous_const).intervalIntegrable _ _)
      intro s hs
      have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans σ.property.2⟩
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ hsH]
      exact hkm (show (⟨s, hsH⟩ : HorizonTime H) ≤ σ from hs.2)
    have hconst : ν * (∫ s in (0:ℝ)..σ, Real.exp (ν * s) * k σ) =
        k σ * (Real.exp (ν * σ) - 1) := by
      rw [intervalIntegral.integral_mul_const, ← exp_rate_integral ν σ]
      ring
    have hWσ := hW σ
    rw [hsplit] at hWσ
    nlinarith [mul_le_mul_of_nonneg_left hkle hν.le]
  obtain ⟨s, hsτ, hks⟩ := floorRegulator_attained Fc τ
  have hkτ : floorRegulator Fc τ = k τ := rfl
  have hks' : floorRegulator Fc s = k s := rfl
  rw [hkτ] at hks ⊢
  by_contra hne
  have hpos : 0 < k τ := lt_of_le_of_ne (floorReflection_nonnegative Fc τ).1 (Ne.symm hne)
  have hFs : k τ = -(Fc s) := by
    rw [hks] at hpos ⊢
    exact max_eq_left (not_lt.mp fun h ↦ (lt_irrefl _) (by
      rw [max_eq_right h.le] at hpos; exact hpos))
  have hls := hlow s
  have hmono : k s ≤ k τ := hkm hsτ
  have he : 1 ≤ Real.exp (ν * s) := Real.one_le_exp (mul_nonneg hν.le s.property.1)
  nlinarith [mul_le_mul_of_nonneg_right hmono (sub_nonneg.mpr he)]

/-- 05.26 (HW7): a scalar path reflected at zero from x0+integral(nu(T-p)),
with nu>0, x0>=0 and nonnegative target T, never uses its regulator, and is the
exponential convolution exp(-nu t)x0+nu integral exp(-nu(t-s))T(s). -/
theorem reflected_linear_convolution {H ν x0 : ℝ} (hH : 0 ≤ H) (hν : 0 < ν) (hx0 : 0 ≤ x0)
    (Tg : ℝ → ℝ) (hT : ∀ s ∈ Icc 0 H, 0 ≤ Tg s) (p Fc : C(HorizonTime H, ℝ))
    (hint : IntervalIntegrable (fun s ↦ ν * (Tg s - p.IccExtend hH s)) volume 0 H)
    (hF : ∀ τ : HorizonTime H, Fc τ = x0 + ∫ s in (0:ℝ)..τ, ν * (Tg s - p.IccExtend hH s))
    (hp : ∀ τ, p τ = Fc τ + floorRegulator Fc τ) (τ : HorizonTime H) :
    p τ = Real.exp (-ν * τ) * x0 +
      ν * ∫ s in (0:ℝ)..τ, Real.exp (-ν * (τ - s)) * Tg s := by
  set k : C(HorizonTime H, ℝ) := floorRegulatorCM Fc with hk
  have hkzero (σ : HorizonTime H) : k σ = 0 :=
    reflected_linear_regulator_zero hH hν hx0 Tg hT p Fc hint hF hp σ
  have hW := reflected_linear_weighted hH Tg p Fc hint hF hp
  -- the final convolution
  have hWτ := hW τ
  have hkeτ : ∀ s ∈ uIcc (0:ℝ) τ, Real.exp (ν * s) * (Tg s - k.IccExtend hH s) =
      Real.exp (ν * s) * Tg s := by
    intro s hs
    rw [uIcc_of_le τ.property.1] at hs
    have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans τ.property.2⟩
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ hsH, hkzero, sub_zero]
  rw [intervalIntegral.integral_congr hkeτ] at hWτ
  have hpτ : p τ = Fc τ := by
    rw [hp τ]
    change Fc τ + k τ = Fc τ
    rw [hkzero, add_zero]
  have hinv : Real.exp (-ν * τ) * Real.exp (ν * τ) = 1 := by
    rw [← Real.exp_add]
    simp
  have hconv : (∫ s in (0:ℝ)..τ, Real.exp (-ν * (τ - s)) * Tg s) =
      Real.exp (-ν * τ) * ∫ s in (0:ℝ)..τ, Real.exp (ν * s) * Tg s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hpτ, hconv]
  calc Fc τ = Real.exp (-ν * τ) * (Real.exp (ν * τ) * Fc τ) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hWτ]; ring

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 05.26 (HW1--HW7): the free reference input whose coordinatewise
reflection at the activity floor is the verified continuing reference path. -/
def LearningReference.free {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  forcingInput H.coe_nonneg (learningForcing d H.coe_nonneg R.input R.mode R.path)
    R.integrable R.start.val 0

/-- 05.26 (HW7): the complete normalized target of a content along a verified
continuing reference, using that reference's own input and binary mode. -/
def LearningReference.target {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s)) i

/-- 05.26 (HW2, HW3, HW7): every coordinate of a verified continuing reference
equals its start plus the integral of its complete drift coordinate, plus the
floor regulator of its free input exactly on activity coordinates. -/
theorem learningReference_coordinate {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (τ : HorizonTime (H : ℝ)) (j : CoordinateIndex (Fin N) n T Λ) :
    R.path τ j = R.start.val j +
      (∫ s in (0 : ℝ)..(τ : ℝ), learningForcing d H.coe_nonneg R.input R.mode R.path s j) +
      if mindFloor j then floorRegulator (pathCoordinate R.free j) τ else 0 := by
  have hi : IntervalIntegrable (learningForcing d H.coe_nonneg R.input R.mode R.path)
      volume 0 τ := R.integrable.mono_set (by
        rw [uIcc_of_le τ.property.1, uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc le_rfl τ.property.2)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..(τ : ℝ), learningForcing d H.coe_nonneg R.input R.mode R.path s j) =
    (∫ s in (0 : ℝ)..(τ : ℝ), learningForcing d H.coe_nonneg R.input R.mode R.path s) j at hc
  have he := congrArg (fun x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ x τ j)
    R.equation
  change (if mindFloor j = true then floorReflection (pathCoordinate R.free j)
      else pathCoordinate R.free j) τ = R.path τ j at he
  cases hj : mindFloor j
  · rw [hj] at he
    change R.start.val j + (∫ s in (0 : ℝ)..(τ : ℝ),
      learningForcing d H.coe_nonneg R.input R.mode R.path s) j + 0 = _ at he
    simp only [Bool.false_eq_true, ite_false, add_zero] at he ⊢
    rw [hc]
    exact he.symm
  · rw [hj] at he
    change R.start.val j + (∫ s in (0 : ℝ)..(τ : ℝ),
      learningForcing d H.coe_nonneg R.input R.mode R.path s) j + 0 +
      floorRegulator (pathCoordinate R.free j) τ = _ at he
    simp only [ite_true, add_zero] at he ⊢
    rw [hc]
    exact he.symm

/-- 05.26 (HW7): an activity coordinate of a verified continuing reference solves the scalar
reflected equation: its free input is the start plus the integral of ν(T−x) with T the complete
target, and the path is that input plus its floor regulator. -/
theorem learningReference_activity_reflected {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) :
    IntervalIntegrable (fun s ↦ d.activity.ν * (R.target i s -
      (pathCoordinate R.path (.inr (.inl i))).IccExtend H.coe_nonneg s)) volume 0 H ∧
    (∀ σ : HorizonTime (H : ℝ), pathCoordinate R.free (.inr (.inl i)) σ =
      R.start.val (.inr (.inl i)) + ∫ s in (0:ℝ)..σ, d.activity.ν * (R.target i s -
        (pathCoordinate R.path (.inr (.inl i))).IccExtend H.coe_nonneg s)) ∧
    (∀ σ, pathCoordinate R.path (.inr (.inl i)) σ = pathCoordinate R.free (.inr (.inl i)) σ +
      floorRegulator (pathCoordinate R.free (.inr (.inl i))) σ) := by
  have hH := H.coe_nonneg
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl i) with ha
  have hforce (s : ℝ) : learningForcing d hH R.input R.mode R.path s a =
      d.activity.ν * (R.target i s - (pathCoordinate R.path a).IccExtend hH s) := rfl
  refine ⟨?_, ?_, ?_⟩
  · let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have : IntervalIntegrable (fun s ↦ proj (learningForcing d hH R.input R.mode R.path s))
        volume 0 H := ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
    refine this.congr ?_
    intro s _
    exact hforce s
  · intro σ
    change R.free σ a = _
    change R.start.val a + (horizonPrimitive hH _ R.integrable σ) a + 0 = _
    have hi : IntervalIntegrable (learningForcing d hH R.input R.mode R.path) volume 0 σ :=
      R.integrable.mono_set (by
        rw [uIcc_of_le σ.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl σ.property.2)
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have hc := proj.intervalIntegral_comp_comm hi
    change (∫ s in (0 : ℝ)..(σ : ℝ), learningForcing d hH R.input R.mode R.path s a) =
      (∫ s in (0 : ℝ)..(σ : ℝ), learningForcing d hH R.input R.mode R.path s) a at hc
    change R.start.val a + (∫ s in (0 : ℝ)..(σ : ℝ),
      learningForcing d hH R.input R.mode R.path s) a + 0 = _
    rw [← hc, add_zero]
    simp only [hforce]
  · intro σ
    have h1 := learningReference_coordinate R σ a
    simp only [ha, mindFloor, Sum.elim_inr, Sum.elim_inl, ite_true] at h1
    change R.path σ a = R.free σ a + floorRegulator (pathCoordinate R.free a) σ
    rw [h1]
    congr 1
    change _ = R.start.val a + (horizonPrimitive hH _ R.integrable σ) a + 0
    have hi : IntervalIntegrable (learningForcing d hH R.input R.mode R.path) volume 0 σ :=
      R.integrable.mono_set (by
        rw [uIcc_of_le σ.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl σ.property.2)
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have hc := proj.intervalIntegral_comp_comm hi
    change (∫ s in (0 : ℝ)..(σ : ℝ), learningForcing d hH R.input R.mode R.path s a) =
      (∫ s in (0 : ℝ)..(σ : ℝ), learningForcing d hH R.input R.mode R.path s) a at hc
    change _ = R.start.val a + (∫ s in (0 : ℝ)..(σ : ℝ),
      learningForcing d hH R.input R.mode R.path s) a + 0
    rw [← hc, add_zero]

/-- 05.26 (HW7), 05.15, 05.17, 05.21: every activity coordinate of a verified
continuing reference is the exponential convolution of its complete target
along that reference; the activity-floor regulator never acts. -/
theorem learningReference_activity_convolution {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (τ : HorizonTime (H : ℝ)) :
    R.path τ (.inr (.inl i)) = Real.exp (-d.activity.ν * τ) * R.start.val (.inr (.inl i)) +
      d.activity.ν * ∫ s in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - s)) * R.target i s := by
  have h := learningReference_activity_reflected R i
  exact reflected_linear_convolution H.coe_nonneg d.activity.ν_pos (R.start.property.1 i)
    (R.target i) (fun s _ ↦ (assembledTarget_bounds d _ _ _ i).1) (pathCoordinate R.path _)
    (pathCoordinate R.free _) h.1 h.2.1 h.2.2 τ

/-- 02.20, 05.26 (HW7): a verified continuing reference never uses the floor's reflection: its
path is its free input, the start plus the integral of its complete drift. At zero activity the
activity drift ν·T is at least zero, since every complete target is. -/
theorem learningReference_floor_inactive {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) : R.path = R.free := by
  ext τ j
  have he := congrArg (fun x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ x τ j)
    R.equation
  change (if mindFloor j = true then floorReflection (pathCoordinate R.free j)
      else pathCoordinate R.free j) τ = R.path τ j at he
  cases hj : mindFloor j
  · rw [hj] at he
    exact he.symm
  · rw [hj] at he
    rcases j with ij | (i | (iba | il))
    · simp [mindFloor] at hj
    · have h := learningReference_activity_reflected R i
      have hz := reflected_linear_regulator_zero H.coe_nonneg d.activity.ν_pos
        (R.start.property.1 i) (R.target i) (fun s _ ↦ (assembledTarget_bounds d _ _ _ i).1)
        (pathCoordinate R.path _) (pathCoordinate R.free _) h.1 h.2.1 h.2.2 τ
      change R.free τ _ + floorRegulator (pathCoordinate R.free _) τ = R.path τ _ at he
      rw [hz, add_zero] at he
      exact he.symm
    · simp [mindFloor] at hj
    · simp [mindFloor] at hj

/-- 05.26 (HW7): the complete target of a content along a verified continuing
reference is interval integrable on the reference horizon; this follows from
integrability of the verified complete forcing and continuity of the path. -/
theorem learningReference_target_integrable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) :
    IntervalIntegrable (R.target i) volume 0 H := by
  have hH := H.coe_nonneg
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl i) with ha
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have h1 : IntervalIntegrable (fun s ↦ proj (learningForcing d hH R.input R.mode R.path s))
      volume 0 H := ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have hc : Continuous (fun s ↦ (R.path.IccExtend hH s) a) :=
    (continuous_apply a).comp (R.path.IccExtend hH).continuous
  have h2 := (h1.const_mul (1 / d.activity.ν)).add (hc.intervalIntegrable 0 H)
  refine h2.congr ?_
  intro s _
  have hν := d.activity.ν_pos.ne'
  change 1 / d.activity.ν * (d.activity.ν * (R.target i s - (R.path.IccExtend hH s) a)) +
    (R.path.IccExtend hH s) a = R.target i s
  field_simp
  ring

/-- 05.26 (HW7, HW8), 05.15, 05.17: from any earlier time t0 to a later time t
in the horizon, a reference activity is its value at t0 decayed by exp(-ν(t-t0))
plus the exponential convolution of its complete target over (t0,t]. -/
theorem learningReference_activity_shift {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) =
      Real.exp (-d.activity.ν * (t - t0)) * R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)) +
        d.activity.ν * ∫ s in t0..t, Real.exp (-d.activity.ν * (t - s)) * R.target i s := by
  have hHn := H.coe_nonneg
  set ν := d.activity.ν with hνdef
  have hmem (u : ℝ) (hu0 : 0 ≤ u) (huH : u ≤ H) :
      R.path.IccExtend hHn u (.inr (.inl i)) = R.path ⟨u, hu0, huH⟩ (.inr (.inl i)) := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hHn _ ⟨hu0, huH⟩]
  have hTint := learningReference_target_integrable R i
  have hexpT (u : ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ Real.exp (-ν * (u - s)) * R.target i s) volume a b := by
    apply IntervalIntegrable.continuousOn_mul
    · exact hTint.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hHn]
        exact Icc_subset_Icc ha hb)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
  rw [hmem t (h0.trans ht) hH, hmem t0 h0 (ht.trans hH)]
  rw [learningReference_activity_convolution R i ⟨t, h0.trans ht, hH⟩,
    learningReference_activity_convolution R i ⟨t0, h0, ht.trans hH⟩]
  simp only []
  rw [← intervalIntegral.integral_add_adjacent_intervals (hexpT t 0 t0 le_rfl (ht.trans hH) h0)
    (hexpT t t0 t h0 hH ht)]
  have hsplit : (∫ s in (0:ℝ)..t0, Real.exp (-ν * (t - s)) * R.target i s) =
      Real.exp (-ν * (t - t0)) * ∫ s in (0:ℝ)..t0, Real.exp (-ν * (t0 - s)) * R.target i s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hsplit]
  have he : Real.exp (-ν * t) = Real.exp (-ν * (t - t0)) * Real.exp (-ν * t0) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  ring

/-- 05.15, 05.17, 05.26 (HW9): for any rate ν and times t0,t, the integral
of ν·exp(-ν(t-s)) over [t0,t] equals 1-exp(-ν(t-t0)). -/
theorem exp_decay_integral (ν t0 t : ℝ) :
    ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) = 1 - Real.exp (-ν * (t - t0)) := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (-ν * (t - s)))
      (ν * Real.exp (-ν * (t - x))) x := by
    have h1 : HasDerivAt (fun s ↦ -ν * (t - s)) ν x := by
      have := ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-ν)
      simpa using this
    simpa [mul_comm] using h1.exp
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))).intervalIntegrable _ _)]
  simp

/-- 05.15, 05.17, 05.26 (HW9, HW17): if a reference content's complete target
equals c throughout (t0,t], its activity at t is the held-target curve
c+(x(t0)-c)exp(-ν(t-t0)) started from its activity at t0. -/
theorem learningReference_activity_const {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {t0 t c : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) (hc : ∀ s ∈ Ioc t0 t, R.target i s = c) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) = referenceActivity d.activity.ν c
      (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (t - t0) := by
  rw [learningReference_activity_shift R i h0 ht hH]
  have hint : (∫ s in t0..t, Real.exp (-d.activity.ν * (t - s)) * R.target i s) =
      ∫ s in t0..t, Real.exp (-d.activity.ν * (t - s)) * c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [uIoc_of_le ht] at hs
    rw [hc s hs]
  rw [hint, intervalIntegral.integral_mul_const]
  have hval := exp_decay_integral d.activity.ν t0 t
  unfold referenceActivity
  linear_combination c * hval

/-- 05.15, 05.26 (HW9, HW17): a complete target bounded below by c on (t0,t]
keeps the reference activity at t at least the held-target curve toward c
from its activity at t0; bounded above by c, at most that curve. -/
theorem learningReference_activity_bounds {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) {t0 t c : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) :
    ((∀ s ∈ Ioc t0 t, c ≤ R.target i s) → referenceActivity d.activity.ν c
      (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (t - t0) ≤
        R.path.IccExtend H.coe_nonneg t (.inr (.inl i))) ∧
    ((∀ s ∈ Ioc t0 t, R.target i s ≤ c) → R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) ≤
      referenceActivity d.activity.ν c (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
        (t - t0)) := by
  have hHn := H.coe_nonneg
  set ν := d.activity.ν with hνdef
  have hν : 0 < ν := d.activity.ν_pos
  have hTint := learningReference_target_integrable R i
  have hTsub : IntervalIntegrable (R.target i) volume t0 t := hTint.mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le hHn]
    exact Icc_subset_Icc h0 hH)
  have hEc : Continuous (fun s ↦ Real.exp (-ν * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hval : ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * c =
      c * (1 - Real.exp (-ν * (t - t0))) := by
    rw [intervalIntegral.integral_mul_const]
    linear_combination c * exp_decay_integral ν t0 t
  rw [learningReference_activity_shift R i h0 ht hH]
  unfold referenceActivity
  have hshape : c + (R.path.IccExtend hHn t0 (.inr (.inl i)) - c) * Real.exp (-ν * (t - t0)) =
      Real.exp (-ν * (t - t0)) * R.path.IccExtend hHn t0 (.inr (.inl i)) +
        ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * c := by
    rw [hval]
    ring
  constructor
  · intro hlow
    rw [hshape]
    gcongr
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht
      ((hEc.mul continuous_const).intervalIntegrable _ _)
      (hTsub.continuousOn_mul hEc.continuousOn)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hlow s ⟨hs.1, hs.2.le⟩) (Real.exp_pos _).le
  · intro hup
    rw [hshape]
    gcongr
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht
      (hTsub.continuousOn_mul hEc.continuousOn)
      ((hEc.mul continuous_const).intervalIntegrable _ _)
    intro s hs
    exact mul_le_mul_of_nonneg_left (hup s ⟨hs.1, hs.2.le⟩) (Real.exp_pos _).le

end
end MindFormal
