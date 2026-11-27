import MindFormal.Run.A773ChangeOfMeasure.ChangeOfMeasure
import MindFormal.Run.A699Shared.PhysicalScalarGlobal
import MindFormal.Tools.A773ChangeOfMeasure.PolarPair
import MindFormal.Tools.A699Shared.VectorBrownian
import MindFormal.Tools.A699Shared.ConstantRows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! No simultaneous first hits at constant invertible loading (10.10.5).

Two activity noise rows of an invertible loading are linearly independent;
their orthonormal split gives two independent standard Brownian sources
(`pairGround`). CC1.4's auxiliary activities are decaying reflected scalars
of their own rows (`aux_activity_eq`), so `polar_pair` shows that the
auxiliary run has no simultaneous first hit, and CC1.5's localized change of
measure carries this to the actual run (`no_simultaneous_hits`). -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology AccessibleOutcome A695LearningValue
  A617Settling DeterministicBrownianShift.Joint ItoFiltration A699Shared GroupsWorld
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq

section Rows
variable {J : Type*} [Fintype J]

/-- The source-space dot product. -/
def dot (a b : J → ℝ) : ℝ := ∑ j, a j * b j

def nrm (a : J → ℝ) : ℝ := Real.sqrt (dot a a)

theorem dot_comm (a b : J → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

theorem dot_self_nonneg (a : J → ℝ) : 0 ≤ dot a a :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem dot_self_pos {a : J → ℝ} (ha : a ≠ 0) : 0 < dot a a := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  exact lt_of_lt_of_le (mul_self_pos.mpr hj)
    (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (a k)) (Finset.mem_univ j))

theorem nrm_pos {a : J → ℝ} (ha : a ≠ 0) : 0 < nrm a := Real.sqrt_pos.mpr (dot_self_pos ha)

theorem dot_smul_left (c : ℝ) (a b : J → ℝ) : dot (c • a) b = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_smul_right (c : ℝ) (a b : J → ℝ) : dot a (c • b) = c * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_sub_right (a b c : J → ℝ) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The unit row in the direction of `a`. -/
def unitRow (a : J → ℝ) : J → ℝ := (nrm a)⁻¹ • a

theorem unitRow_dot {a : J → ℝ} (ha : a ≠ 0) : dot (unitRow a) (unitRow a) = 1 := by
  have hn := nrm_pos ha
  have hs : nrm a ^ 2 = dot a a := Real.sq_sqrt (dot_self_nonneg a)
  rw [unitRow, dot_smul_left, dot_smul_right, ← hs]
  field_simp

theorem eq_nrm_smul_unitRow {a : J → ℝ} (ha : a ≠ 0) : a = nrm a • unitRow a := by
  rw [unitRow, smul_smul, mul_inv_cancel₀ (nrm_pos ha).ne', one_smul]

/-- The part of `b` orthogonal to `a`. -/
def perpRow (a b : J → ℝ) : J → ℝ := b - (dot b a / dot a a) • a

theorem dot_perpRow {a : J → ℝ} (ha : a ≠ 0) (b : J → ℝ) : dot a (perpRow a b) = 0 := by
  rw [perpRow, dot_sub_right, dot_smul_right, dot_comm a b]
  field_simp [(dot_self_pos ha).ne']
  ring

end Rows

section Ground
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Two source combinations. -/
def pairSources (B : J → ℝ≥0 → Ω → ℝ) (u v : J → ℝ) : Bool → ℝ≥0 → Ω → ℝ :=
  fun k t ω ↦ ∑ j, (if k then u else v) j * B j t ω

/-- Two orthonormal constant combinations of the original sources are two
independent standard Brownian sources of the same filtration. -/
theorem pairGround (hB : BrownianFiltration μ ℱ B) (u v : J → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    BrownianFiltration μ ℱ (pairSources B u v) := by
  let r : Bool → J → ℝ := fun k ↦ if k then u else v
  have hr : ∀ k k', dot (r k) (r k') = if k = k' then 1 else 0 := by
    intro k k'
    cases k <;> cases k' <;> simp [r, hu, hv, huv, dot_comm v u]
  have hz : ∀ᵐ ω ∂μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  apply brownianFiltration_of_orthonormal_rows hB
  · intro k t
    exact (Finset.measurable_sum _ fun j _ ↦
      ((hB.adapted j t).measurable.const_mul _)).stronglyMeasurable
  · intro k
    filter_upwards [hB.sourceGood_ae] with ω hω
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hω j).1
  · intro T
    refine ⟨fun k ↦ constantOriginalRow T (r k), fun k k' ↦ ?_, fun k t ht ↦ ?_⟩
    · have hc : ∀ j, ∀ᵐ z ∂predMeasure ℱ μ T,
          (constRow (ℱ := ℱ) (μ := μ) T (r k j) z = r k j ∧
            constRow (ℱ := ℱ) (μ := μ) T (r k' j) z = r k' j) := fun j ↦
        (coeFn_constRow T (r k j)).and (coeFn_constRow T (r k' j))
      filter_upwards [ae_all_iff.mpr hc] with z hz'
      change ∑' j, constRow T (r k j) z * constRow T (r k' j) z = _
      rw [tsum_fintype]
      simp only [fun j ↦ (hz' j).1, fun j ↦ (hz' j).2]
      convert hr k k' using 1
      · rfl
      · congr
    · filter_upwards [constantOriginalRow_integral hB T (r k), hz] with ω hω h0
      rw [hω t, min_eq_left ht]
      simp only [h0, sub_zero]
      rfl

end Ground

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) (Noisy N n T)}

/-- The activity coordinate of a full state path. -/
def actPath {H : ℝ} (k : Fin N) (x : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ x t (.inr (.inl k)), (continuous_apply _).comp x.continuous⟩

/-- Simultaneous first hits of two activities at a level by `H`. -/
def simultaneousHits (H : ℝ≥0) (α : ℝ) (i ℓ : Fin N) :
    Set C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) :=
  {x | compactFirstHit H.coe_nonneg α (actPath i x) =
      compactFirstHit H.coe_nonneg α (actPath ℓ x) ∧
    compactFirstHit H.coe_nonneg α (actPath i x) ≤ H}

omit [Fintype T] [Fintype Λ] in
theorem measurable_actPath [Finite T] [Finite Λ] {H : ℝ} (k : Fin N) :
    Measurable (actPath (H := H) (n := n) (T := T) (Λ := Λ) k) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun a : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ a t (.inr (.inl k)))
  exact (measurable_pi_apply _).comp (ContinuousMap.measurable_eval t)

omit [Fintype T] [Fintype Λ] in
theorem measurableSet_simultaneousHits [Finite T] [Finite Λ] (H : ℝ≥0) (α : ℝ) (i ℓ : Fin N) :
    MeasurableSet (simultaneousHits (n := n) (T := T) (Λ := Λ) H α i ℓ) := by
  have h1 := (compactFirstHit_measurable H.coe_nonneg α).comp
    (measurable_actPath (H := (H : ℝ)) (n := n) (T := T) (Λ := Λ) i)
  have h2 := (compactFirstHit_measurable H.coe_nonneg α).comp
    (measurable_actPath (H := (H : ℝ)) (n := n) (T := T) (Λ := Λ) ℓ)
  exact (measurableSet_eq_fun h1 h2).inter (measurableSet_le h1 measurable_const)

/-- The activity row of the loading. -/
def actRow (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (k : Fin N) : Noisy N n T → ℝ :=
  fun j ↦ fullLoading (Λ := Λ) L (Pi.single j 1) (.inr (.inl k))

omit [Fintype Λ] in
theorem actRow_apply (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (k : Fin N)
    (z : Noisy N n T → ℝ) :
    dot (actRow (Λ := Λ) L k) z = fullLoading (Λ := Λ) L z (.inr (.inl k)) := by
  have hz : z = ∑ j, z j • (Pi.single j (1 : ℝ) : Noisy N n T → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext m
    by_cases h : m = j
    · subst h; simp
    · simp [h]
  conv_rhs => rw [hz]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot, actRow]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Fintype T] [Fintype Λ] in
theorem fullLoading_act (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (k : Fin N)
    (z : Noisy N n T → ℝ) :
    fullLoading (Λ := Λ) L z (.inr (.inl k)) = L z (.inr (.inl k)) := rfl

omit [Fintype Λ] in
/-- Two activity rows of an invertible loading are linearly independent. -/
theorem actRow_independent (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) {i ℓ : Fin N}
    (hiℓ : i ≠ ℓ) :
    actRow (Λ := Λ) L i ≠ 0 ∧ perpRow (actRow (Λ := Λ) L i) (actRow (Λ := Λ) L ℓ) ≠ 0 := by
  have hval (k : Fin N) (m : Fin N) :
      dot (actRow (Λ := Λ) L k) (L.symm (Pi.single (.inr (.inl m)) 1)) =
        if k = m then 1 else 0 := by
    rw [actRow_apply, fullLoading_act, ContinuousLinearEquiv.apply_symm_apply]
    by_cases h : k = m
    · subst h; simp
    · simp [h]
  have hi : actRow (Λ := Λ) L i ≠ 0 := by
    intro h0
    have := hval i i
    rw [h0] at this
    simp [dot] at this
  refine ⟨hi, fun h0 ↦ ?_⟩
  have hℓ := hval ℓ ℓ
  have hi' := hval i ℓ
  have hp : actRow (Λ := Λ) L ℓ = (dot (actRow (Λ := Λ) L ℓ) (actRow (Λ := Λ) L i) /
      dot (actRow (Λ := Λ) L i) (actRow (Λ := Λ) L i)) • actRow (Λ := Λ) L i :=
    sub_eq_zero.mp h0
  rw [hp, dot_smul_left, hi'] at hℓ
  simp [hiℓ] at hℓ

/-- The activity rate as a nonnegative real. -/
def rateNN (d : MindDriftData (Fin N) n T Λ) : ℝ≥0 := ⟨d.activity.ν, d.activity.ν_pos.le⟩

/-- The driver row of activity `k` of a global run on `[0,H]`. -/
def driverRow (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (k : Fin N) :
    C(HorizonTime (H : ℝ), ℝ) :=
  restrictScalar H (fun t ↦ G.driver t (.inr (.inl k)))
    ((continuous_apply _).comp G.driver.continuous)

/-- CC1.4's auxiliary activity is the decaying reflected scalar driven by its
own noise row, from its own start. -/
theorem aux_activity_eq (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩) (ω : Ω)
    (H : ℝ≥0) (k : Fin N) :
    actPath k (nativeCompactPath ((auxRun S).globalData ω) H) =
      decayScalar H (rateNN S.data) (mindActivity ((auxRun S).globalData ω).start.val k)
        (driverRow ((auxRun S).globalData ω) H k) := by
  set G := (auxRun S).globalData ω with hGdef
  have hH := H.coe_nonneg
  have hx := physical_global_scalar G k H
  have htarget : ∀ t : ℝ≥0, physicalGlobalTarget G k t = 0 := fun t ↦
    auxTarget_zero S.data _ _ _ k
  set x := restrictScalar H (fun t ↦ mindActivity (G.state t) k)
    (physicalGlobalActivity_continuous G k) with hxdef
  set y := decayScalar H (rateNN S.data) (mindActivity G.start.val k) (driverRow G H k) with hydef
  have hf : (fun t : ℝ ↦ G.data.activity.ν *
      (physicalGlobalTarget G k t.toNNReal - mindActivity (G.state t.toNNReal) k)) =
      (fun t ↦ (rateNN S.data : ℝ) * (0 - mindActivity (G.state t.toNNReal) k)) := by
    funext t
    rw [htarget]
    rfl
  have hx' : ScalarDynamics hH x (driverRow G H k)
      (fun t ↦ (rateNN S.data : ℝ) * (0 - mindActivity (G.state t.toNNReal) k)) := by
    rw [← hf]
    exact hx
  have hs0 : 0 ≤ mindActivity G.start.val k := G.start.property.1 k
  have hy : ScalarDynamics hH y (driverRow G H k)
      (fun s ↦ (rateNN S.data : ℝ) * (0 - y.IccExtend hH s)) :=
    movingScalar_dynamics hH (rateNN S.data) (fun _ ↦ 0) intervalIntegrable_const hs0
      (driverRow G H k)
  have hxa : actPath k (nativeCompactPath G H) = x := by
    ext t
    change (nativeCompactPath G H t) (.inr (.inl k)) =
      mindActivity (G.state ((t.val.toNNReal : ℝ≥0) : ℝ)) k
    rw [nativeCompactPath_eval]
    change _ = (G.path ((t.val.toNNReal : ℝ≥0) : ℝ).toNNReal).val (.inr (.inl k))
    rw [Real.toNNReal_coe,
      show (⟨(t : ℝ), t.property.1⟩ : ℝ≥0) = (t : ℝ).toNNReal from
        Subtype.ext (Real.coe_toNNReal _ t.property.1).symm]
  have hx0 : x (hpt H 0 bot_le) = mindActivity G.start.val k := by
    rw [← hxa]
    change (nativeCompactPath G H (hpt H 0 bot_le)) (.inr (.inl k)) = _
    rw [show nativeCompactPath G H (hpt H 0 bot_le) = G.start.val from
      (physical_coupled_solution (G.toFinite H)).1.1]
    rfl
  have hy0 : y (hpt H 0 bot_le) = mindActivity G.start.val k :=
    movingScalar_initial hH (rateNN S.data) (fun _ ↦ 0) intervalIntegrable_const hs0
      (driverRow G H k)
  rw [hxa]
  ext t
  have hν : (0 : ℝ) ≤ rateNN S.data := (rateNN S.data).coe_nonneg
  have hext : ∀ s : HorizonTime (H : ℝ), y.IccExtend hH (s : ℝ) = y s :=
    fun s ↦ Set.IccExtend_val hH y s
  apply le_antisymm
  · refine scalar_same_innovation_order hH x y _ _ _ hx' hy t (le_of_eq (hx0.trans hy0.symm)) ?_
    intro s _ hle
    change (rateNN S.data : ℝ) * (0 - x s) ≤ (rateNN S.data : ℝ) * (0 - y.IccExtend hH s)
    rw [hext]
    exact mul_le_mul_of_nonneg_left (by linarith [hle]) hν
  · refine scalar_same_innovation_order hH y x _ _ _ hy hx' t (le_of_eq (hy0.trans hx0.symm)) ?_
    intro s _ hle
    change (rateNN S.data : ℝ) * (0 - y.IccExtend hH s) ≤ (rateNN S.data : ℝ) * (0 - x s)
    rw [hext]
    exact mul_le_mul_of_nonneg_left (by linarith [hle]) hν

/-- 10.10.5 on the native run: at constant invertible loading, two distinct
initially subthreshold activities reach the awareness level for the first
time at the same time by `H` with probability zero. -/
theorem no_simultaneous_hits (S : PhysicalNoiseData Ω N n T Λ (Noisy N n T) 𝒩)
    [IsProbabilityMeasure S.μ]
    {B : Noisy N n T → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration S.μ S.filtration B)
    (L : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ)) (s₀ : PhysicalState N n T Λ)
    (hs₀ : ∀ ω, S.start ω = s₀)
    (u : ℝ≥0 → Fin N → ℝ) (hu : Measurable u) (hnn : ∀ t, 0 ≤ u t)
    (hv : ∀ᵐ ω ∂S.μ, ∀ (t : ℝ≥0) h, (S.globalData ω).read t h = u t)
    (hdriver : ∀ᵐ ω ∂S.μ, ∀ t, (S.globalData ω).driver t = fullLoading L (fun j ↦ B j t ω))
    (H U : ℝ≥0) (hU : ∀ t ≤ H, ‖u t‖ ≤ U)
    {i ℓ : Fin N} (hiℓ : i ≠ ℓ) {α : ℝ}
    (hi : mindActivity s₀.val i < α) (hℓ : mindActivity s₀.val ℓ < α) :
    S.μ {ω | nativeCompactPath (S.globalData ω) H ∈ simultaneousHits H α i ℓ} = 0 := by
  set D := simultaneousHits (n := n) (T := T) (Λ := Λ) H α i ℓ
  have hD := measurableSet_simultaneousHits (n := n) (T := T) (Λ := Λ) H α i ℓ
  -- the auxiliary run has no simultaneous first hit
  obtain ⟨hmi, hp⟩ := actRow_independent (Λ := Λ) L hiℓ
  set mi := actRow (Λ := Λ) L i
  set mℓ := actRow (Λ := Λ) L ℓ
  set p := perpRow mi mℓ
  set c := dot mℓ mi / dot mi mi
  set uu := unitRow mi
  set vv := unitRow p
  have huu : dot uu uu = 1 := unitRow_dot hmi
  have hvv : dot vv vv = 1 := unitRow_dot hp
  have huv : dot uu vv = 0 := by
    simp only [uu, vv, unitRow, dot_smul_left, dot_smul_right]
    rw [show dot mi p = 0 from dot_perpRow hmi mℓ]
    ring
  have hW := pairGround hB uu vv huu hvv huv
  have hmi' : mi = nrm mi • uu := eq_nrm_smul_unitRow hmi
  have hmℓ' : mℓ = (c * nrm mi) • uu + nrm p • vv := by
    rw [← eq_nrm_smul_unitRow hp, mul_smul, ← hmi']
    simp only [p, perpRow, c]
    abel
  have hcs : ∀ᵐ ω ∂S.μ, ∀ k t, continuousSource hW k t ω = pairSources B uu vv k t ω :=
    ae_all_iff.mpr fun k ↦ (hW.brownian k).mk_ae_forall_eq
  have hz : ∀ᵐ ω ∂S.μ, ∀ j, B j 0 ω = 0 :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero
  have hpair0 : ∀ ω, (∀ j, B j 0 ω = 0) → ∀ k, pairSources B uu vv k 0 ω = 0 := by
    intro ω h k
    simp [pairSources, h]
  have hrow : ∀ (m : Noisy N n T → ℝ) (ω : Ω) (t : ℝ≥0),
      dot m (fun j ↦ B j t ω) = ∑ j, m j * B j t ω := fun _ _ _ ↦ rfl
  have haux : S.μ {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D} = 0 := by
    have hpol := polar_pair hW (show (0 : ℝ≥0) < rateNN S.data from S.data.activity.ν_pos) H
        (G₁ := nrm mi) (nrm_pos hp) (c * nrm mi)
        (s₀.property.1 i) (s₀.property.1 ℓ) hi hℓ
    refine measure_mono_null_ae ?_ hpol
    filter_upwards [hdriver, hcs, hz] with ω hdr hc h0
    intro hω
    have hst : ((auxRun S).globalData ω).start = s₀ := hs₀ ω
    have hdrv : ∀ (k : Fin N) (m : Noisy N n T → ℝ), m = actRow (Λ := Λ) L k →
        ∀ t : ℝ≥0, ((auxRun S).globalData ω).driver t (.inr (.inl k)) =
          ∑ j, m j * B j t ω := by
      intro k m hm t
      rw [show ((auxRun S).globalData ω).driver t = (S.globalData ω).driver t from rfl, hdr,
        hm, ← actRow_apply]
      rfl
    have hloaded : ∀ (G : ℝ) (k : Bool) (t : HorizonTime (H : ℝ)),
        loadedCompactPath G H (sourcePaths hW H ω k) t =
          G * pairSources B uu vv k t.val.toNNReal ω := by
      intro G k t
      change G * (continuousSource hW k ⟨t, t.property.1⟩ ω - continuousSource hW k 0 ω) = _
      rw [hc, hc, hpair0 ω h0, sub_zero,
        show (⟨(t : ℝ), t.property.1⟩ : ℝ≥0) = (t : ℝ).toNNReal from
          Subtype.ext (Real.coe_toNNReal _ t.property.1).symm]
    have hrowi : driverRow ((auxRun S).globalData ω) H i =
        loadedCompactPath (nrm mi) H (sourcePaths hW H ω true) := by
      ext t
      rw [hloaded]
      change ((auxRun S).globalData ω).driver t.val.toNNReal (.inr (.inl i)) = _
      rw [hdrv i mi rfl]
      conv_lhs => rw [hmi']
      simp only [pairSources, Pi.smul_apply, smul_eq_mul, ite_true, Finset.mul_sum, mul_assoc]
    have hrowℓ : driverRow ((auxRun S).globalData ω) H ℓ =
        loadedCompactPath (c * nrm mi) H (sourcePaths hW H ω true) +
          loadedCompactPath (nrm p) H (sourcePaths hW H ω false) := by
      ext t
      rw [ContinuousMap.add_apply, hloaded, hloaded]
      change ((auxRun S).globalData ω).driver t.val.toNNReal (.inr (.inl ℓ)) = _
      rw [hdrv ℓ mℓ rfl]
      conv_lhs => rw [hmℓ']
      simp only [pairSources, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_true,
        Bool.false_eq_true, ite_false, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hi' := aux_activity_eq S ω H i
    have hℓ' := aux_activity_eq S ω H ℓ
    rw [hrowi, hst] at hi'
    rw [hrowℓ, hst] at hℓ'
    change compactFirstHit H.coe_nonneg α (actPath i _) = compactFirstHit H.coe_nonneg α
      (actPath ℓ _) ∧ compactFirstHit H.coe_nonneg α (actPath i _) ≤ H at hω
    rw [hi', hℓ'] at hω
    exact hω
  -- CC1.5 carries it to the actual run
  have hlim := cc15 S hB L s₀ hs₀ u hu hnn hv hdriver H U hU hD
  have hzero : ∀ R : ℕ, ∫⁻ ω in {ω | nativeCompactPath ((auxRun S).globalData ω) H ∈ D ∧
      ‖nativeCompactPath ((auxRun S).globalData ω) H‖ < (R : ℝ≥0)},
        ENNReal.ofReal (boundedLikelihood hB H (cutDrift S L U (R : ℝ≥0) hu H) ω) ∂S.μ = 0 :=
    fun R ↦ setLIntegral_measure_zero _ _ (measure_mono_null (fun ω hω ↦ hω.1) haux)
  exact (tendsto_nhds_unique tendsto_const_nhds (hlim.congr hzero)).symm

end
end MindFormal.A773ChangeOfMeasure
