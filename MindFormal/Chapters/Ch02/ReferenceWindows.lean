import MindFormal.Run.ReferenceConvolution
import MindFormal.Chapters.Ch02.Responses
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 2's race windows derived from the entries' own closed-form premises. On a verified
frozen reference each activity is the exponential convolution of its complete target, so bounds
on that target bound the activity by the held-target curve; with the output read equal to
activity along the reference, those bounds give the native score window that the corridor carries
to the actual native record. No score window is supplied.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.15–02.20: the free input whose coordinatewise reflection at the activity floor is
the verified frozen reference path. -/
def FrozenReference.free {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  forcingInput H.coe_nonneg (frozenForcing d H.coe_nonneg R.input R.mode R.path)
    R.integrable R.start.val 0

/-- 02.15–02.20: the complete normalized target of a content along a verified frozen
reference, with the reference's own input and binary mode and its frozen writers. -/
def FrozenReference.target {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s)) i

/-- 02.15–02.20: every coordinate of a verified frozen reference is its start plus the
integral of its frozen forcing coordinate, plus the floor regulator on activity. -/
theorem frozenReference_coordinate {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (τ : HorizonTime (H : ℝ)) (j : CoordinateIndex (Fin N) n T Λ) :
    R.path τ j = R.start.val j +
      (∫ s in (0 : ℝ)..(τ : ℝ), frozenForcing d H.coe_nonneg R.input R.mode R.path s j) +
      if mindFloor j then floorRegulator (pathCoordinate R.free j) τ else 0 := by
  have hi : IntervalIntegrable (frozenForcing d H.coe_nonneg R.input R.mode R.path)
      volume 0 τ := R.integrable.mono_set (by
        rw [uIcc_of_le τ.property.1, uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc le_rfl τ.property.2)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..(τ : ℝ), frozenForcing d H.coe_nonneg R.input R.mode R.path s j) =
    (∫ s in (0 : ℝ)..(τ : ℝ), frozenForcing d H.coe_nonneg R.input R.mode R.path s) j at hc
  have he := congrArg (fun x : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ x τ j)
    R.equation
  change (if mindFloor j = true then floorReflection (pathCoordinate R.free j)
      else pathCoordinate R.free j) τ = R.path τ j at he
  cases hj : mindFloor j
  · rw [hj] at he
    change R.start.val j + (∫ s in (0 : ℝ)..(τ : ℝ),
      frozenForcing d H.coe_nonneg R.input R.mode R.path s) j + 0 = _ at he
    simp only [Bool.false_eq_true, ite_false, add_zero] at he ⊢
    rw [hc]
    exact he.symm
  · rw [hj] at he
    change R.start.val j + (∫ s in (0 : ℝ)..(τ : ℝ),
      frozenForcing d H.coe_nonneg R.input R.mode R.path s) j + 0 +
      floorRegulator (pathCoordinate R.free j) τ = _ at he
    simp only [ite_true, add_zero] at he ⊢
    rw [hc]
    exact he.symm

/-- 02.15–02.20: every activity coordinate of a verified frozen reference is the
exponential convolution of its complete target along that reference; the floor never acts. -/
theorem frozenReference_activity_convolution {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) (τ : HorizonTime (H : ℝ)) :
    R.path τ (.inr (.inl i)) = Real.exp (-d.activity.ν * τ) * R.start.val (.inr (.inl i)) +
      d.activity.ν * ∫ s in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - s)) * R.target i s := by
  have hH := H.coe_nonneg
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl i) with ha
  have hforce (s : ℝ) : frozenForcing d hH R.input R.mode R.path s a =
      d.activity.ν * (R.target i s - (pathCoordinate R.path a).IccExtend hH s) := rfl
  have hint : IntervalIntegrable (fun s ↦ d.activity.ν *
      (R.target i s - (pathCoordinate R.path a).IccExtend hH s)) volume 0 H := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have : IntervalIntegrable (fun s ↦ proj (frozenForcing d hH R.input R.mode R.path s))
        volume 0 H := ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
    refine this.congr ?_
    intro s _
    exact hforce s
  apply reflected_linear_convolution hH d.activity.ν_pos (R.start.property.1 i) (R.target i)
    (fun s _ ↦ (assembledTarget_bounds d _ _ _ i).1) (pathCoordinate R.path a)
    (pathCoordinate R.free a) hint
  · intro σ
    change R.start.val a + (horizonPrimitive hH _ R.integrable σ) a + 0 = _
    have hi : IntervalIntegrable (frozenForcing d hH R.input R.mode R.path) volume 0 σ :=
      R.integrable.mono_set (by
        rw [uIcc_of_le σ.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl σ.property.2)
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have hc := proj.intervalIntegral_comp_comm hi
    change (∫ s in (0 : ℝ)..(σ : ℝ), frozenForcing d hH R.input R.mode R.path s a) =
      (∫ s in (0 : ℝ)..(σ : ℝ), frozenForcing d hH R.input R.mode R.path s) a at hc
    change R.start.val a + (∫ s in (0 : ℝ)..(σ : ℝ),
      frozenForcing d hH R.input R.mode R.path s) a + 0 = _
    rw [← hc, add_zero]
    simp only [hforce]
    rfl
  · intro σ
    have h1 := frozenReference_coordinate R σ a
    simp only [ha, mindFloor, Sum.elim_inr, Sum.elim_inl, ite_true] at h1
    change R.path σ a = R.free σ a + floorRegulator (pathCoordinate R.free a) σ
    rw [h1]
    congr 1
    change _ = R.start.val a + (horizonPrimitive hH _ R.integrable σ) a + 0
    have hi : IntervalIntegrable (frozenForcing d hH R.input R.mode R.path) volume 0 σ :=
      R.integrable.mono_set (by
        rw [uIcc_of_le σ.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl σ.property.2)
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
    have hc := proj.intervalIntegral_comp_comm hi
    change (∫ s in (0 : ℝ)..(σ : ℝ), frozenForcing d hH R.input R.mode R.path s a) =
      (∫ s in (0 : ℝ)..(σ : ℝ), frozenForcing d hH R.input R.mode R.path s) a at hc
    change _ = R.start.val a + (∫ s in (0 : ℝ)..(σ : ℝ),
      frozenForcing d hH R.input R.mode R.path s) a + 0
    rw [← hc, add_zero]

/-- 02.15–02.20: the complete target along a verified frozen reference is interval
integrable on the reference horizon. -/
theorem frozenReference_target_integrable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) :
    IntervalIntegrable (R.target i) volume 0 H := by
  have hH := H.coe_nonneg
  set a : CoordinateIndex (Fin N) n T Λ := .inr (.inl i) with ha
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have h1 : IntervalIntegrable (fun s ↦ proj (frozenForcing d hH R.input R.mode R.path s))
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

/-- 02.15–02.20: from an earlier time t0 to a later t in the horizon, a frozen reference
activity is its value at t0 decayed plus the convolution of its complete target on (t0,t]. -/
theorem frozenReference_activity_shift {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) {t0 t : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) =
      Real.exp (-d.activity.ν * (t - t0)) * R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)) +
        d.activity.ν * ∫ s in t0..t, Real.exp (-d.activity.ν * (t - s)) * R.target i s := by
  have hHn := H.coe_nonneg
  set ν := d.activity.ν with hνdef
  have hmem (u : ℝ) (hu0 : 0 ≤ u) (huH : u ≤ H) :
      R.path.IccExtend hHn u (.inr (.inl i)) = R.path ⟨u, hu0, huH⟩ (.inr (.inl i)) := by
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hHn _ ⟨hu0, huH⟩]
  have hTint := frozenReference_target_integrable R i
  have hexpT (u : ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ H) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ Real.exp (-ν * (u - s)) * R.target i s) volume a b := by
    apply IntervalIntegrable.continuousOn_mul
    · exact hTint.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hHn]
        exact Icc_subset_Icc ha hb)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
  rw [hmem t (h0.trans ht) hH, hmem t0 h0 (ht.trans hH)]
  rw [frozenReference_activity_convolution R i ⟨t, h0.trans ht, hH⟩,
    frozenReference_activity_convolution R i ⟨t0, h0, ht.trans hH⟩]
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

/-- 02.15–02.20: a complete target bounded below by c on (t0,t] keeps the frozen
reference activity at t at least the held-target curve toward c from its value at t0;
bounded above by c, at most that curve. -/
theorem frozenReference_activity_bounds {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) {t0 t c : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) :
    ((∀ s ∈ Ioc t0 t, c ≤ R.target i s) → referenceActivity d.activity.ν c
      (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (t - t0) ≤
        R.path.IccExtend H.coe_nonneg t (.inr (.inl i))) ∧
    ((∀ s ∈ Ioc t0 t, R.target i s ≤ c) → R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) ≤
      referenceActivity d.activity.ν c (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i)))
        (t - t0)) := by
  have hHn := H.coe_nonneg
  set ν := d.activity.ν with hνdef
  have hTint := frozenReference_target_integrable R i
  have hTsub : IntervalIntegrable (R.target i) volume t0 t := hTint.mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le hHn]
    exact Icc_subset_Icc h0 hH)
  have hEc : Continuous (fun s ↦ Real.exp (-ν * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hval : ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * c =
      c * (1 - Real.exp (-ν * (t - t0))) := by
    rw [intervalIntegral.integral_mul_const]
    linear_combination c * exp_decay_integral ν t0 t
  rw [frozenReference_activity_shift R i h0 ht hH]
  unfold referenceActivity
  have hshape : c + (R.path.IccExtend hHn t0 (.inr (.inl i)) - c) * Real.exp (-ν * (t - t0)) =
      Real.exp (-ν * (t - t0)) * R.path.IccExtend hHn t0 (.inr (.inl i)) +
        ν * ∫ s in t0..t, Real.exp (-ν * (t - s)) * c := by
    rw [hval]
    ring
  have hν : 0 < ν := d.activity.ν_pos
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

/-- 02.20 RP16, 02.19 (F4): when a content's complete target along the verified frozen
reference equals c on (0,t], its activity at t is the held-target curve toward c from its
start. Both convolution bounds give the equality. -/
theorem frozenReference_activity_const {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) {t c : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hc : ∀ s ∈ Ioc 0 t, R.target i s = c) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) = referenceActivity d.activity.ν c
      (R.path.IccExtend H.coe_nonneg 0 (.inr (.inl i))) t := by
  have h := frozenReference_activity_bounds R i le_rfl ht hH (c := c)
  simp only [sub_zero] at h
  exact le_antisymm (h.2 fun s hs ↦ (hc s hs).le) (h.1 fun s hs ↦ (hc s hs).ge)

/-- 02.20 RP15: on a Tube's event, every actual hit of a level by a read in [0,H] is a hit of
the lowered level by the reference, and every reference hit of the raised level is an actual
hit; so the first actual hit lies between the reference's first lowered and raised hits
when those sets are nonempty. Hitting times are censored to [0,H]. -/
theorem tube_arrival_bracket {Ω' I : Type*} [MeasurableSpace Ω'] (μ : Measure Ω')
    {actual : Ω' → I → ℝ → ℝ} {reference : I → ℝ → ℝ} {H error ε : ℝ}
    (tube : Tube μ actual reference H error ε) (z : Ω') (hz : z ∈ tube.good) (i : I) (ϑ : ℝ) :
    {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t} ⊆ {t | t ∈ Icc 0 H ∧ ϑ - error ≤ reference i t} ∧
    {t | t ∈ Icc 0 H ∧ ϑ + error ≤ reference i t} ⊆ {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t} ∧
    ({t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t}.Nonempty →
      sInf {t | t ∈ Icc 0 H ∧ ϑ - error ≤ reference i t} ≤
        sInf {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t}) ∧
    ({t | t ∈ Icc 0 H ∧ ϑ + error ≤ reference i t}.Nonempty →
      sInf {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t} ≤
        sInf {t | t ∈ Icc 0 H ∧ ϑ + error ≤ reference i t}) := by
  have hA : {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t} ⊆
      {t | t ∈ Icc 0 H ∧ ϑ - error ≤ reference i t} := by
    intro t ht
    have := (abs_le.mp (tube.distance z hz i t ht.1)).2
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hU : {t | t ∈ Icc 0 H ∧ ϑ + error ≤ reference i t} ⊆
      {t | t ∈ Icc 0 H ∧ ϑ ≤ actual z i t} := by
    intro t ht
    have := (abs_le.mp (tube.distance z hz i t ht.1)).1
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hb (P : ℝ → Prop) : BddBelow {t | t ∈ Icc 0 H ∧ P t} := ⟨0, fun t ht ↦ ht.1.1⟩
  refine ⟨hA, hU, fun hne ↦ csInf_le_csInf (hb _) hne hA, fun hne ↦ csInf_le_csInf (hb _) hne hU⟩

/-- 02.20 RP15: the first time in [0,H] at which a property holds, infinity when it never holds
there: the hitting time censored to the horizon. -/
def firstHit (H : ℝ) (P : ℝ → Prop) : WithTop ℝ :=
  if ∃ t ∈ Icc 0 H, P t then ((sInf {t | t ∈ Icc 0 H ∧ P t} : ℝ) : WithTop ℝ) else ⊤

/-- 02.20 RP15: a property that holds whenever another does (within [0,H]) is first hit no
later; when the other is never hit its hitting time is infinity and the bound is trivial. -/
theorem firstHit_mono {H : ℝ} {P Q : ℝ → Prop} (h : ∀ t ∈ Icc 0 H, P t → Q t) :
    firstHit H Q ≤ firstHit H P := by
  unfold firstHit
  split_ifs with hQ hP hP
  · obtain ⟨t, ht, hp⟩ := hP
    exact WithTop.coe_le_coe.mpr (csInf_le_csInf ⟨0, fun u hu ↦ hu.1.1⟩ ⟨t, ht, hp⟩
      (fun u hu ↦ ⟨hu.1, h u hu.1 hu.2⟩))
  · exact le_top
  · obtain ⟨t, ht, hp⟩ := hP
    exact absurd ⟨t, ht, h t ht hp⟩ hQ
  · exact le_rfl

/-- 02.20 RP15: for any read within its uniform error eps_S of its reference on [0,H], its
first hit of a level lies between the reference's first hits of the level lowered and raised
by eps_S, each censored to [0,H] and infinite when absent. -/
theorem firstHit_bracket {H ϑ εS : ℝ} {Sa Sr : ℝ → ℝ}
    (herr : ∀ t ∈ Icc 0 H, |Sa t - Sr t| ≤ εS) :
    firstHit H (fun t ↦ ϑ - εS ≤ Sr t) ≤ firstHit H (fun t ↦ ϑ ≤ Sa t) ∧
      firstHit H (fun t ↦ ϑ ≤ Sa t) ≤ firstHit H (fun t ↦ ϑ + εS ≤ Sr t) := by
  constructor
  · apply firstHit_mono
    intro t ht hp
    have := (abs_le.mp (herr t ht)).2
    linarith
  · apply firstHit_mono
    intro t ht hp
    have := (abs_le.mp (herr t ht)).1
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.15–02.20: a content's activity on the live bundle's verified frozen reference,
extended constantly outside the horizon; the reference has no innovation. -/
def LiveData.refAct (C : LiveData Ω N n T Λ J 𝒩) (j : Fin N) (t : ℝ) : ℝ :=
  C.reference.path.IccExtend C.horizon.coe_nonneg t (.inr (.inl j))

/-- 02.15 step 3, 02.18 (18.6), 02.19 (F4), 02.20 RP14: a native race window stated by the
entries' own closed-form premises on the verified frozen reference, from phase p to U<=H: the
output read equals activity along the reference for every output (the entries' local readout
O=x); the winner's complete target is at least `winnerTarget` on (p,U] and its activity at p is
at least `winnerStart`, and the held curve from that start toward that target reaches the
action bar plus the computed score error by U; every rival output's target is at most its
`rivalTarget` on (p,U], its activity at p at most its `rivalStart`, and its held curve stays
below the action bar minus the error through U. No score window is a field. -/
structure TargetWindow (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) (p U : ℝ) where
  phase_nonneg : 0 ≤ p
  phase_le : p ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  read : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Icc p U, C.score j t = C.refAct j t
  winnerTarget : ℝ
  winnerStart : ℝ
  winner_start : winnerStart ≤ C.refAct i p
  winner_target : ∀ s ∈ Ioc p U, winnerTarget ≤ C.reference.target i s
  winner_reach : C.data.reads.actionBar + C.error ≤
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν winnerTarget winnerStart (U - p)
  rivalTarget : Fin N → ℝ
  rivalStart : Fin N → ℝ
  rival_start : ∀ j, j ≠ i → C.data.reads.outputs j = true → C.refAct j p ≤ rivalStart j
  rival_target : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ s ∈ Ioc p U,
    C.reference.target j s ≤ rivalTarget j
  rival_below : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc p U,
    referenceActivity C.data.toPhysicalNoiseData.data.activity.ν (rivalTarget j) (rivalStart j)
      (t - p) < C.data.reads.actionBar - C.error

/-- 02.15–02.20: the reference score window derived from a target window: the convolution
bounds turn the target and start bounds into the winner's crossing at U and the rivals'
margin, and the read identity turns activity into score. Nothing is assumed about scores. -/
def TargetWindow.margins {C : LiveData Ω N n T Λ J 𝒩} {i : Fin N} {p U : ℝ}
    (W : TargetWindow C i p U) : LiveWindowMargins C i p U where
  phase := p
  phase_nonneg := W.phase_nonneg
  phase_lower := le_rfl
  lower_nonneg := W.phase_nonneg
  ordered := W.phase_le
  within := W.within
  output := W.output
  winner := by
    rw [W.read i W.output U ⟨W.phase_le, le_rfl⟩]
    have hb := (frozenReference_activity_bounds C.reference i W.phase_nonneg W.phase_le
      W.within).1 W.winner_target
    exact W.winner_reach.trans ((referenceActivity_start_mono W.winner_start).trans hb)
  before := by
    intro j _ t ht
    exact absurd ht.2 (not_lt.mpr ht.1)
  rivals := by
    intro j hj hjo t ht
    rw [W.read j hjo t ht]
    have hb := (frozenReference_activity_bounds C.reference j W.phase_nonneg ht.1
      (ht.2.trans W.within)).2 (fun s hs ↦ W.rival_target j hj hjo s ⟨hs.1, hs.2.trans ht.2⟩)
    exact (hb.trans (referenceActivity_start_mono (W.rival_start j hj hjo))).trans_lt
      (W.rival_below j hj hjo t ht)

/-- 02.15 step 3, 02.19 (F8): at one realization of the corridor event, reference score
margins and that realization's own release bound for slot k give the native label i at a
time in [L,U]. The release bound is needed only at that realization, not on the whole event. -/
theorem live_window_at (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : LiveWindowMargins C i L U) {z : Ω} (hz : z ∈ C.good)
    (hrelease : m.phase ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ U) :
    z ∈ C.act k i L U := by
  let s := (C.schedule z).search k
  have hu0 : 0 ≤ U := m.lower_nonneg.trans m.ordered
  have hd := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
    z hz i U ⟨hu0,m.within⟩)).1
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath U) i := by
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,
      ite_false,m.output,ite_true]
    change 0 ≤ frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i U - _
    have hw := m.winner
    change _ + C.control.scoreError C.data.reads.output C.output_regular ≤
      frozenScoreReference C.reference C.data.reads.output i U at hw
    linarith
  obtain ⟨t,j,he,htu⟩ := native_qualified_by s ⟨hrelease.2,m.within⟩ i hq
  have hat := s.attained t j he
  have htphase : m.phase ≤ t := hrelease.1.trans hat.1
  have ht0 : 0 ≤ t := m.phase_nonneg.trans htphase
  have hout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simp [PhysicalNativeReads.guards,hf] at ha
    norm_num at ha
  have hqual : C.data.reads.actionBar ≤
      frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simpa [PhysicalNativeReads.guards,hout,frozenScoreActual] using ha
  have hdt := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
    z hz j t ⟨ht0,htu.trans m.within⟩)).2
  have hj : j = i := by
    by_contra hn
    have hr := m.rivals j hn hout t ⟨htphase,htu⟩
    change frozenScoreReference C.reference C.data.reads.output j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  have hlt : L ≤ t := by
    by_contra hn
    have hr := m.before j hout t ⟨htphase,lt_of_not_ge hn⟩
    change frozenScoreReference C.reference C.data.reads.output j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  apply (live_act_iff C k i L U z).mpr
  exact ⟨t,hj ▸ he,hlt,htu⟩

/-- 02.20 RP14: the joint focus guard min(x−α, Y−ι) of a content on the verified frozen
reference, with its awareness and attention bars. -/
def LiveData.refFocus (C : LiveData Ω N n T Λ J 𝒩) (k : Fin N) (t : ℝ) : ℝ :=
  min (C.refAct k t - C.data.reads.awarenessBar)
    (frozenScoreReference C.reference C.data.reads.attention k t - C.data.reads.attentionBar)

/-- 02.15 step 3: when the corridor part of an opportunity event of mass a forces the forward
label, and the failure there is at most aε, the forward response probability is at least
a(1−ε) and the backward one at most 1−a(1−ε). Only that inclusion and the masses are used. -/
theorem live_opportunity_of_subset (C : LiveData Ω N n T Λ J 𝒩)
    (k : ℕ) (forward backward : Fin N) (hne : forward ≠ backward)
    (eligible : Set Ω) (he : MeasurableSet eligible) {a ε : ℝ}
    (hmass : C.data.μ.real eligible = a)
    (hfailure : C.data.μ.real (eligible ∩ C.goodᶜ) ≤ a*ε)
    (hg : eligible ∩ C.good ⊆ C.label k forward) :
    a*(1-ε) ≤ C.data.μ.real (C.label k forward) ∧
      C.data.μ.real (C.label k backward) ≤ 1-a*(1-ε) := by
  have hgood := (live_good_spec C).1
  have hd : C.label k backward ⊆ (eligible ∩ C.good)ᶜ := by
    intro z hz hze
    have h := hg hze
    have heq : Sum.inl forward = (Sum.inl backward : Fin N ⊕ Unit) := h.symm.trans hz
    exact hne (Sum.inl.inj heq)
  have hsplit : C.data.μ.real (eligible ∩ C.good) +
      C.data.μ.real (eligible ∩ C.goodᶜ) = a := by
    have hdj : Disjoint (eligible ∩ C.good) (eligible ∩ C.goodᶜ) := by
      exact Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx.2)
    rw [← hmass,← measureReal_union hdj (he.inter hgood.compl)]
    congr 1
    ext z; simp only [mem_union,mem_inter_iff,mem_compl_iff]; tauto
  have hl := measureReal_mono (μ := C.data.μ) hg
  have hu := measureReal_mono (μ := C.data.μ) hd
  have hc := probReal_add_probReal_compl (μ := C.data.μ) (he.inter hgood)
  constructor <;> nlinarith

/-- 02.19 (F4): from a time t0 in the horizon, when a content's complete target along the
verified frozen reference equals c on (t0,t], its activity at t is the held-target curve toward c
from its activity at t0. Both convolution bounds give the equality. -/
theorem frozenReference_activity_held {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : FrozenReference d H) (i : Fin N) {t0 t c : ℝ} (h0 : 0 ≤ t0) (ht : t0 ≤ t)
    (hH : t ≤ H) (hc : ∀ s ∈ Ioc t0 t, R.target i s = c) :
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) = referenceActivity d.activity.ν c
      (R.path.IccExtend H.coe_nonneg t0 (.inr (.inl i))) (t - t0) := by
  have h := frozenReference_activity_bounds R i h0 ht hH (c := c)
  exact le_antisymm (h.2 fun s hs ↦ (hc s hs).le) (h.1 fun s hs ↦ (hc s hs).ge)

/-- 02.19 (F4), 03.19: for a positive rate and start <= target, the held curve stays in
[start, target] at every nonnegative elapsed time. -/
theorem referenceActivity_mem_Icc {ν c z t : ℝ} (hν : 0 < ν) (hz : z ≤ c) (ht : 0 ≤ t) :
    referenceActivity ν c z t ∈ Icc z c := by
  have he : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-ν * t)
  unfold referenceActivity
  constructor <;> nlinarith

/-- 02.19 (F4): with start < b1 <= b2 < target, the held curve reaches b1 no later than b2. -/
theorem passageTime_need_mono {ν c z b1 b2 : ℝ} (hν : 0 < ν) (hz : z < b1) (hb : b1 ≤ b2)
    (hc : b2 < c) : passageTime ν c z b1 ≤ passageTime ν c z b2 := by
  apply (qualification_iff hν hz (hb.trans_lt hc)).mp
  rw [referenceActivity_at_passage hν (hz.trans_le hb) hc]
  exact hb

/-- 02.19 (F4), (F7), (F8): the fan window stated by the entry's own premises: encoding onset
d, a held comparison whose complete target for the probed fact is the constant `target` on
(d,U] from activity `start` at d (the labelled held comparison of F4), an activity-sensitive
recognition read `read` strictly increasing on [start, target] with read(b∓)=action bar ∓ the
computed score error (F7's inverse-read thresholds), headroom start<b−<=b+<target, every
competing output's reference score below the bar minus the error on [d,U] (F8's competitor
check), and F8's remaining-pause bounds d+r−<=release<=d+r+ on the corridor event; U is
d+max(r+, t(b+)) and lies within the horizon. No score window is a field. -/
structure FanTargetWindow (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N) where
  d : ℝ
  target : ℝ
  start : ℝ
  bminus : ℝ
  bplus : ℝ
  rminus : ℝ
  rplus : ℝ
  read : ℝ → ℝ
  onset_nonneg : 0 ≤ d
  release_nonneg : 0 ≤ rminus
  release_order : rminus ≤ rplus
  start_lower : start < bminus
  thresholds : bminus ≤ bplus
  headroom : bplus < target
  output : C.data.reads.outputs i = true
  within : d + max rplus (passageTime C.data.toPhysicalNoiseData.data.activity.ν target start
    bplus) ≤ C.horizon
  held_target : ∀ s ∈ Ioc d (d + max rplus
    (passageTime C.data.toPhysicalNoiseData.data.activity.ν target start bplus)),
      C.reference.target i s = target
  held_start : C.refAct i d = start
  read_score : ∀ t ∈ Icc d (d + max rplus
    (passageTime C.data.toPhysicalNoiseData.data.activity.ν target start bplus)),
      C.score i t = read (C.refAct i t)
  read_mono : StrictMonoOn read (Icc start target)
  read_lower : read bminus = C.data.reads.actionBar - C.error
  read_upper : read bplus = C.data.reads.actionBar + C.error
  rivals : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc d (d + max rplus
    (passageTime C.data.toPhysicalNoiseData.data.activity.ν target start bplus)),
      C.score j t < C.data.reads.actionBar - C.error
  pause : ∀ z ∈ C.good, d + rminus ≤ (C.schedule z).release k ∧
    (C.schedule z).release k ≤ d + rplus

/-- 02.19 (F8): the fan target window gives the fan score calibration: the reference score
crosses exactly at the held comparison's passage times of b− and b+, and the release bounds
are the entry's pause bounds. Nothing about scores is assumed. -/
def FanTargetWindow.toLiveFanWindow {C : LiveData Ω N n T Λ J 𝒩} {k : ℕ} {i : Fin N}
    (W : FanTargetWindow C k i) : LiveFanWindow C k i where
  d := W.d
  ν := C.data.toPhysicalNoiseData.data.activity.ν
  target := W.target
  start := W.start
  bminus := W.bminus
  bplus := W.bplus
  rminus := W.rminus
  rplus := W.rplus
  onset_nonneg := W.onset_nonneg
  rate_pos := C.data.toPhysicalNoiseData.data.activity.ν_pos
  release_nonneg := W.release_nonneg
  release_order := W.release_order
  start_lower := W.start_lower
  thresholds := W.thresholds
  headroom := W.headroom
  fanScoreCalibration := by
    set ν := C.data.toPhysicalNoiseData.data.activity.ν with hνdef
    have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
    set U := W.d + max W.rplus (passageTime ν W.target W.start W.bplus) with hU
    have hzc : W.start ≤ W.target := (W.start_lower.trans_le W.thresholds).le.trans
      W.headroom.le
    have htm := passageTime_pos hν W.start_lower (W.thresholds.trans_lt W.headroom)
    have hmono := passageTime_need_mono hν W.start_lower W.thresholds W.headroom
    have hLU : W.d + passageTime ν W.target W.start W.bminus ≤ U := by
      rw [hU]; linarith [le_max_right W.rplus (passageTime ν W.target W.start W.bplus)]
    have hheld (t : ℝ) (ht : t ∈ Icc W.d U) :
        C.refAct i t = referenceActivity ν W.target W.start (t - W.d) := by
      have h := frozenReference_activity_held C.reference i W.onset_nonneg ht.1
        (ht.2.trans W.within) (fun s hs ↦ W.held_target s ⟨hs.1, hs.2.trans ht.2⟩)
      rw [← W.held_start]
      exact h
    have hrange (t : ℝ) (ht : t ∈ Icc W.d U) : C.refAct i t ∈ Icc W.start W.target := by
      rw [hheld t ht]
      exact referenceActivity_mem_Icc hν hzc (by linarith [ht.1])
    have hbm : W.bminus ∈ Icc W.start W.target :=
      ⟨W.start_lower.le, W.thresholds.trans W.headroom.le⟩
    have hbp : W.bplus ∈ Icc W.start W.target :=
      ⟨(W.start_lower.trans_le W.thresholds).le, W.headroom.le⟩
    exact
      { margins :=
          { phase := W.d
            phase_nonneg := W.onset_nonneg
            phase_lower := by linarith
            lower_nonneg := by linarith [W.onset_nonneg]
            ordered := hLU
            within := W.within
            output := W.output
            winner := by
              have hmx := le_max_left W.rplus (passageTime ν W.target W.start W.bplus)
              have hdU : W.d ≤ U := by
                rw [hU]; linarith [W.release_nonneg, W.release_order]
              have hU' : U ∈ Icc W.d U := ⟨hdU, le_rfl⟩
              rw [W.read_score U hU', ← W.read_upper]
              apply W.read_mono.monotoneOn hbp (hrange U hU')
              rw [hheld U hU']
              apply (qualification_iff hν (W.start_lower.trans_le W.thresholds)
                W.headroom).mpr
              rw [hU]; simp only [add_sub_cancel_left]
              exact le_max_right _ _
            before := by
              intro j hj t ht
              have htU : t ∈ Icc W.d U := ⟨ht.1, (ht.2.trans_le hLU).le⟩
              by_cases hji : j = i
              · subst hji
                rw [W.read_score t htU, ← W.read_lower]
                apply W.read_mono (hrange t htU) hbm
                rw [hheld t htU]
                by_contra hn
                have hq := (qualification_iff hν W.start_lower
                  (W.thresholds.trans_lt W.headroom)).mp (le_of_not_gt hn)
                linarith [ht.2]
              · exact W.rivals j hji hj t htU
            rivals := W.rivals }
        release := by
          intro z hz
          have hp := W.pause z hz
          constructor
          · linarith [W.release_nonneg]
          · rw [hU]; linarith [le_max_left W.rplus (passageTime ν W.target W.start W.bplus)] }
  actual_release_lower := fun z hz ↦ (W.pause z hz).1

/-- 02.16 (16.5): the entry's press premises on one run, which enters the test with empty
native records: a first-press fan window (`first`, slot 0: the held comparison of the light's
press route with its aversive read, strictly increasing in activity at the frozen aversion, e.g.
O=x−a_v v, with read(b∓)=bar∓error, rivals below, release zero inside its pause bounds), so the
first press lies in [L,U] with L=max(r−,t(b−)) and U=max(r+,t(b+)); the press read on the
reference at or above the bar plus the score error from the earliest first press plus one action
pause on through the horizon ("a persistent above-threshold press read"); every rival output's
reference score below the bar minus the error throughout; and count-boundary clearance displaced
by the first-hit window: m pauses fit after every possible first press (mθ+U<=H) and m+1 fit
after none ((m+1)θ+L>H). No count is a field. -/
structure PressPersistence (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) (m : ℕ) where
  first : FanTargetWindow C 0 i
  persist : ∀ t ∈ Icc (first.toLiveFanWindow.lower + C.data.pause false) (C.horizon : ℝ),
    C.data.reads.actionBar + C.error ≤ C.score i t
  rivals : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc 0 (C.horizon : ℝ),
    C.score j t < C.data.reads.actionBar - C.error
  clear_low : (m : ℝ) * C.data.pause false + first.toLiveFanWindow.upper ≤ C.horizon
  clear_high : (C.horizon : ℝ) < ((m : ℝ) + 1) * C.data.pause false + first.toLiveFanWindow.lower

/-- 02.16 (16.5): at a good realization, if slot k's release r lies in [0,H], the press read
qualifies at r with the score margin and every rival is below the bar minus the error at r,
the slot's native event is the press exactly at its release. -/
theorem live_release_step (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) {z : Ω} (hz : z ∈ C.good)
    (k : ℕ) (r : ℝ) (hr : (C.schedule z).release k = r) (hrH : r ≤ C.horizon) (hr0 : 0 ≤ r)
    (hqual : C.data.reads.actionBar + C.error ≤ C.score i r)
    (hout : C.data.reads.outputs i = true)
    (hriv : ∀ j, j ≠ i → C.data.reads.outputs j = true →
      C.score j r < C.data.reads.actionBar - C.error) :
    ((C.schedule z).search k).event = some (r, i) := by
  let s := (C.schedule z).search k
  have hrel : (C.schedule z).release k ≤ r := hr.le
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath r) i := by
    have hd := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
      z hz i r ⟨hr0, hrH⟩)).1
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
      ite_false, hout, ite_true]
    change 0 ≤ frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i r - _
    change _ + C.control.scoreError C.data.reads.output C.output_regular ≤
      frozenScoreReference C.reference C.data.reads.output i r at hqual
    linarith
  obtain ⟨t, j, he, htr⟩ := native_qualified_by s ⟨hrel, hrH⟩ i hq
  have hat := s.attained t j he
  have ht : t = r := le_antisymm htr (hr ▸ hat.1)
  subst ht
  have hout' : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simp [PhysicalNativeReads.guards, hf] at ha
    norm_num at ha
  have hj : j = i := by
    by_contra hn
    have hrv := hriv j hn hout'
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    have hqj : C.data.reads.actionBar ≤
        frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
      simpa [PhysicalNativeReads.guards, hout', frozenScoreActual] using ha
    have hdt := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
      z hz j t ⟨hr0, hrH⟩)).2
    change frozenScoreReference C.reference C.data.reads.output j t <
      _ - C.control.scoreError C.data.reads.output C.output_regular at hrv
    linarith
  rw [← hj]
  exact he

/-- 02.16 (16.5): on the corridor event a persistent press read with count-boundary clearance
produces exactly m+1 native presses in the horizon: the first in its window, each later one
at its release, the slot after the m-th released beyond the horizon. -/
theorem press_count (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) {m : ℕ}
    (P : PressPersistence C i m) : ∀ z ∈ C.good, C.count i z = m + 1 := by
  intro z hz
  set θ := C.data.pause false with hθ
  have hθp : 0 < θ := C.data.pause_pos false
  have hH := C.horizon.coe_nonneg
  have hpz : (C.data.toPhysicalNoiseData.globalData z).pause false = θ := rfl
  -- the first press
  set F := P.first.toLiveFanWindow with hF
  have hL0 : 0 ≤ F.lower := add_nonneg F.onset_nonneg (F.release_nonneg.trans (le_max_left _ _))
  have h0 := (live_02_19_finite C 0 i F).1 hz
  obtain ⟨t1, he1, ht1⟩ := (live_act_iff C 0 i F.lower F.upper z).mp h0
  -- every slot up to m
  have hslots : ∀ k : ℕ, k ≤ m → ((C.schedule z).search k).event = some (t1 + k * θ, i) := by
    intro k
    induction k with
    | zero => intro _; simpa using he1
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hrel := (C.schedule z).next_release k (t1 + k * θ) i hprev
      have hrel' : (C.schedule z).release (k + 1) = t1 + ((k + 1 : ℕ) : ℝ) * θ := by
        rw [hrel, hpz]; push_cast; ring
      have hkm : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
      have hrH : t1 + ((k + 1 : ℕ) : ℝ) * θ ≤ C.horizon := by
        have := P.clear_low
        nlinarith [ht1.2]
      have hr0 : 0 ≤ t1 + ((k + 1 : ℕ) : ℝ) * θ := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * θ := by positivity
        linarith [ht1.1, hL0]
      have hrθ : F.lower + θ ≤ t1 + ((k + 1 : ℕ) : ℝ) * θ := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        nlinarith [ht1.1]
      exact live_release_step C i hz (k + 1) _ hrel' hrH hr0
        (P.persist _ ⟨hrθ, hrH⟩) P.first.output
        (fun j hj hjo ↦ P.rivals j hj hjo _ ⟨hr0, hrH⟩)
  -- slot m+1 and after are empty
  have hlast : ((C.schedule z).search (m + 1)).event = none := by
    have hrel := (C.schedule z).next_release m (t1 + m * θ) i (hslots m le_rfl)
    cases he : ((C.schedule z).search (m + 1)).event with
    | none => rfl
    | some p =>
      have hat := ((C.schedule z).search (m + 1)).attained p.1 p.2 (by rw [he])
      rw [hrel, hpz] at hat
      have := P.clear_high
      nlinarith [ht1.1, hat.1, hat.2.1]
  have hafter : ∀ k, m + 1 ≤ k → ((C.schedule z).search k).event = none :=
    fun k hk ↦ native_terminal_after (C.schedule z) (m + 1) k hk hlast
  -- the count
  have hmH : m ≤ ⌊(C.horizon : ℝ) / θ⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ hθp]
    nlinarith [P.clear_low, ht1.1, ht1.2, hL0]
  unfold LiveData.count
  have hset : (Finset.range (1 + ⌊(C.horizon : ℝ) / θ⌋₊)).filter
      (fun k ↦ (C.record k z).2 = Sum.inl i) = Finset.range (m + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      by_contra hn
      have hn' : m + 1 ≤ k := by omega
      rw [live_record_eq, hafter k hn'] at hk
      simp [emptyActionSlot] at hk
    · intro hk
      refine ⟨by omega, ?_⟩
      rw [live_record_eq, hslots k (by omega)]
      rfl
  rw [hset, Finset.card_range]

/-- 02.17 (17.1): the second response's window stated by the entry's own premises: R1's
first-action fan window (`first`, slot 0); R2's onset s and its held comparison from s (constant
target, start at s, a read strictly increasing on [start, target] with read(b∓)=bar∓E); R2's
reference score below the bar minus the error from R1's earliest release on until its onset
(`before_onset`); and every other output, R1 included, below the bar minus the error from that
release through U2 (`rivals`: the Claim's task-completion feedback); U2 lies within the
horizon. No score window is a field. -/
structure SecondResponseWindow (C : LiveData Ω N n T Λ J 𝒩) (i j : Fin N) where
  first : FanTargetWindow C 0 i
  onset : ℝ
  target : ℝ
  start : ℝ
  bminus : ℝ
  bplus : ℝ
  read : ℝ → ℝ
  onset_nonneg : 0 ≤ onset
  start_lower : start < bminus
  thresholds : bminus ≤ bplus
  headroom : bplus < target
  output : C.data.reads.outputs j = true
  within : max (onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν target start bplus)
    (first.toLiveFanWindow.upper + C.data.pause false) ≤ C.horizon
  held_target : ∀ t ∈ Ioc onset (max (onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν
    target start bplus) (first.toLiveFanWindow.upper + C.data.pause false)),
      C.reference.target j t = target
  held_start : C.refAct j onset = start
  read_score : ∀ t ∈ Icc onset (max (onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν
    target start bplus) (first.toLiveFanWindow.upper + C.data.pause false)),
      C.score j t = read (C.refAct j t)
  read_mono : StrictMonoOn read (Icc start target)
  read_lower : read bminus = C.data.reads.actionBar - C.error
  read_upper : read bplus = C.data.reads.actionBar + C.error
  before_onset : ∀ t ∈ Icc (first.toLiveFanWindow.lower + C.data.pause false) onset,
    C.score j t < C.data.reads.actionBar - C.error
  rivals : ∀ k, k ≠ j → C.data.reads.outputs k = true →
    ∀ t ∈ Icc (first.toLiveFanWindow.lower + C.data.pause false)
      (max (onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν target start bplus)
        (first.toLiveFanWindow.upper + C.data.pause false)),
      C.score k t < C.data.reads.actionBar - C.error

/-- 02.17 (17.1): on the corridor event the second native action is R2 at a time in
[max(s+t2(b−), r1−+θ), max(s+t2(b+), r1++θ)]: its release is R1's own action plus the pause,
and its score window is derived from R2's held comparison and the rivals' bounds. -/
theorem SecondResponseWindow.on_good {C : LiveData Ω N n T Λ J 𝒩} {i j : Fin N}
    (W : SecondResponseWindow C i j) :
    C.good ⊆ C.act 1 j
      (max (W.onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν W.target W.start
        W.bminus) (W.first.toLiveFanWindow.lower + C.data.pause false))
      (max (W.onset + passageTime C.data.toPhysicalNoiseData.data.activity.ν W.target W.start
        W.bplus) (W.first.toLiveFanWindow.upper + C.data.pause false)) := by
  set ν := C.data.toPhysicalNoiseData.data.activity.ν with hνdef
  have hν : 0 < ν := C.data.toPhysicalNoiseData.data.activity.ν_pos
  set θ := C.data.pause false with hθ
  have hθp : 0 < θ := C.data.pause_pos false
  set F := W.first.toLiveFanWindow with hF
  set p2 := F.lower + θ with hp2
  set L2 := max (W.onset + passageTime ν W.target W.start W.bminus) p2 with hL2
  set U2 := max (W.onset + passageTime ν W.target W.start W.bplus) (F.upper + θ) with hU2
  have hFl : 0 ≤ F.lower := add_nonneg F.onset_nonneg (F.release_nonneg.trans (le_max_left _ _))
  have hFlu : F.lower ≤ F.upper := by
    simp only [LiveFanWindow.lower, LiveFanWindow.upper]
    have := max_le_max F.release_order (passageTime_need_mono F.rate_pos F.start_lower
      F.thresholds F.headroom)
    linarith
  have hzc : W.start ≤ W.target :=
    (W.start_lower.trans_le W.thresholds).le.trans W.headroom.le
  have hmono := passageTime_need_mono hν W.start_lower W.thresholds W.headroom
  have htm := passageTime_pos hν W.start_lower (W.thresholds.trans_lt W.headroom)
  have hheld (t : ℝ) (ht : t ∈ Icc W.onset U2) :
      C.refAct j t = referenceActivity ν W.target W.start (t - W.onset) := by
    have h := frozenReference_activity_held C.reference j W.onset_nonneg ht.1
      (ht.2.trans W.within) (fun s hs ↦ W.held_target s ⟨hs.1, hs.2.trans ht.2⟩)
    rw [← W.held_start]
    exact h
  have hrange (t : ℝ) (ht : t ∈ Icc W.onset U2) : C.refAct j t ∈ Icc W.start W.target := by
    rw [hheld t ht]
    exact referenceActivity_mem_Icc hν hzc (by linarith [ht.1])
  have hbm : W.bminus ∈ Icc W.start W.target :=
    ⟨W.start_lower.le, W.thresholds.trans W.headroom.le⟩
  have hbp : W.bplus ∈ Icc W.start W.target :=
    ⟨(W.start_lower.trans_le W.thresholds).le, W.headroom.le⟩
  have hLU : L2 ≤ U2 := max_le (by linarith [le_max_left (W.onset +
    passageTime ν W.target W.start W.bplus) (F.upper + θ)])
    (by linarith [le_max_right (W.onset + passageTime ν W.target W.start W.bplus) (F.upper + θ)])
  have hp2L : p2 ≤ L2 := le_max_right _ _
  have hp20 : 0 ≤ p2 := by linarith
  have hL20 : 0 ≤ L2 := hp20.trans hp2L
  let m : LiveWindowMargins C j L2 U2 :=
    { phase := p2
      phase_nonneg := hp20
      phase_lower := hp2L
      lower_nonneg := hL20
      ordered := hLU
      within := W.within
      output := W.output
      winner := by
        have hU2o : W.onset + passageTime ν W.target W.start W.bplus ≤ U2 := le_max_left _ _
        have hmem : U2 ∈ Icc W.onset U2 := ⟨by linarith, le_rfl⟩
        rw [W.read_score U2 hmem, ← W.read_upper]
        apply W.read_mono.monotoneOn hbp (hrange U2 hmem)
        rw [hheld U2 hmem]
        apply (qualification_iff hν (W.start_lower.trans_le W.thresholds) W.headroom).mpr
        linarith
      before := by
        intro k hk t ht
        have htU : t ≤ U2 := (ht.2.trans_le hLU).le
        by_cases hkj : k = j
        · subst hkj
          by_cases hto : t ≤ W.onset
          · exact W.before_onset t ⟨ht.1, hto⟩
          · have hto' : W.onset ≤ t := (lt_of_not_ge hto).le
            have hmem : t ∈ Icc W.onset U2 := ⟨hto', htU⟩
            rw [W.read_score t hmem, ← W.read_lower]
            apply W.read_mono (hrange t hmem) hbm
            rw [hheld t hmem]
            by_contra hn
            have hq := (qualification_iff hν W.start_lower
              (W.thresholds.trans_lt W.headroom)).mp (le_of_not_gt hn)
            have hlt : t < W.onset + passageTime ν W.target W.start W.bminus := by
              rcases lt_max_iff.mp ht.2 with h | h
              · exact h
              · exact absurd ht.1 (not_le.mpr h)
            linarith
        · exact W.rivals k hkj hk t ⟨ht.1, htU⟩
      rivals := fun k hk hko t ht ↦ W.rivals k hk hko t ht }
  have hrel : ∀ z ∈ C.good, m.phase ≤ (C.schedule z).release 1 ∧ (C.schedule z).release 1 ≤ U2 := by
    intro z hz
    have hf := (live_02_19_finite C 0 i F).1 hz
    obtain ⟨t1, he1, ht1⟩ := (live_act_iff C 0 i F.lower F.upper z).mp hf
    have hn := (C.schedule z).next_release 0 t1 i he1
    have hn' : (C.schedule z).release 1 = t1 + θ := hn
    rw [hn']
    constructor
    · change F.lower + θ ≤ t1 + θ
      linarith [ht1.1]
    · linarith [ht1.2, le_max_right (W.onset + passageTime ν W.target W.start W.bplus)
        (F.upper + θ)]
  exact live_window_on_good C 1 j m hrel

end
end MindFormal
