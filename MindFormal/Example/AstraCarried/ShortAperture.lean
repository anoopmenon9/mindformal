import MindFormal.Example.AstraCarried.SeedReference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal
variable {N : ℕ}

def heldSurplus (W : RelationBank N) (U x : Fin N → ℝ) (i : Fin N) : ℝ :=
  let J := fun j ↦ max (U j + ∑ k, W (j,k) * x k) 0
  J i / pool (17 / 1000) J - 1 / 10

theorem heldTarget_surplus (W : RelationBank N) (U x : Fin N → ℝ) (i : Fin N) :
    heldTarget W U x i = max (heldSurplus W U x i) 0 := rfl

theorem heldSurplus_continuous (W : RelationBank N) (U : Fin N → ℝ) (i : Fin N) :
    Continuous (fun x ↦ heldSurplus W U x i) := by
  have hden (x : Fin N → ℝ) :
      pool (17 / 1000) (fun j ↦ max (U j + ∑ k, W (j,k) * x k) 0) ≠ 0 :=
    (pool_pos _ _ (by norm_num) (fun j ↦ le_max_right _ _)).ne'
  unfold heldSurplus
  apply Continuous.sub _ continuous_const
  apply Continuous.div _ _ hden
  · fun_prop
  · unfold pool
    fun_prop

/-- Strict source pool margins imply a common positive native aperture
while every feature moves. The interval is uniform over the carried
nonnegative traces; there is no held-feature hypothesis. -/
theorem short_target_aperture (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (accept reject : Finset (Fin N)) (req : ℝ)
    (hgood : ∀ i ∈ accept, req < heldTarget W U a i)
    (hbad : ∀ i ∈ reject, heldSurplus W U a i < 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i),
      let C := Calendar.constant U hU
      let z : PhysicalState N 1 Unit Unit := ⟨seedState W a r,seedState_physical W a r ha hr⟩
      ∀ t ∈ Icc 0 H,
        (∀ i ∈ accept, (req + heldTarget W U a i) / 2 < (C.reference P z).target i t) ∧
        (∀ i ∈ reject, (C.reference P z).target i t = 0) := by
  let C := Calendar.constant U hU
  let z0 : PhysicalState N 1 Unit Unit :=
    ⟨seedState W a 0,seedState_physical W a 0 ha (fun _ ↦ le_rfl)⟩
  let R := C.reference P z0
  let x := fun t ↦ mindActivity (R.state t)
  have hx : Continuous x := continuous_pi fun i ↦ (continuous_apply _).comp R.state.continuous
  have hx0 : x 0 = a := by dsimp only [x]; rw [physicalGlobal_state_zero]; rfl
  have hevG : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ accept,
      (req + heldTarget W U a i) / 2 < heldTarget W U (x t) i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ accept
    · have hstart : (req + heldTarget W U a i) / 2 < heldTarget W U (x 0) i := by
        rw [hx0]
        linarith [hgood i hi]
      have hh := ((heldTarget_continuous W U i).comp hx).continuousAt.eventually
        (eventually_gt_nhds hstart)
      filter_upwards [hh] with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ hi' ↦ False.elim (hi hi')
  have hevB : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ reject, heldSurplus W U (x t) i < 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ reject
    · have hstart : heldSurplus W U (x 0) i < 0 := by rw [hx0]; exact hbad i hi
      have hh := ((heldSurplus_continuous W U i).comp hx).continuousAt.eventually
        (eventually_lt_nhds hstart)
      filter_upwards [hh] with t ht _
      exact ht
    · exact Filter.Eventually.of_forall fun _ hi' ↦ False.elim (hi hi')
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hevG.and hevB)
  refine ⟨s/2,by linarith,?_⟩
  intro r hr C' z t ht
  have htball : t ∈ Metric.ball (0 : ℝ) s := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  have hb := hball htball
  have he (i : Fin N) : (C'.reference P z).target i t = heldTarget W U (x t) i := by
    rw [reference_target C' P z ht.1]
    change heldTarget W U (mindActivity ((C'.reference P z).state t)) i = _
    rw [reference_activity_trace_global P W U hU a ha r hr ht.1]
  constructor
  · intro i hi
    rw [he]
    exact hb.1 i hi
  · intro i hi
    rw [he,heldTarget_surplus,max_eq_right (hb.2 i hi).le]

end
end MindFormal.AstraCarried
