import MindFormal.Tools.A699Shared.ContinuingPassage
import MindFormal.Tools.ScalarExit.FiniteExit
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def unitIncrement (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  W ((n : ℝ≥0) + 1) ω - W n ω

theorem independent_unitIncrements {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) :
    iIndepFun (unitIncrement W) μ := by
  have hi := BrownianOccupation.independent_blocks hW (fun n ↦ (n : ℝ≥0))
    (fun n ↦ (n : ℝ≥0) + 1) (fun n ↦ le_self_add)
    (fun n m hnm ↦ by exact_mod_cast Nat.succ_le_of_lt hnm)
  exact hi.comp (fun n f ↦ f ⟨(n : ℝ≥0) + 1, le_self_add, le_rfl⟩)
    (fun n ↦ measurable_pi_apply _)

theorem unitIncrement_hasLaw {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ) (n : ℕ) :
    HasLaw (unitIncrement W n) (gaussianReal 0 1) μ := by
  have hl : HasLaw (W ((n : ℝ≥0) + 1) - W n) (gaussianReal 0 1) μ := by
    simpa [NNReal.coe_add, Real.nndist_eq] using hW.hasLaw_sub ((n : ℝ≥0) + 1) n
  exact hl.congr (.of_forall fun _ ↦ rfl)

/-- Exact joint price of failure of all original unit-interval forcing
trials. Independence is proved from the Brownian process law; the trials
do not assert independent native states or targets. -/
theorem unit_failure_mass {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (c : ℝ) (n : ℕ) :
    μ {ω | ∀ k ∈ Finset.range n, unitIncrement W k ω ≤ c} =
      ((gaussianReal 0 1) (Iic c)) ^ n := by
  have he : {ω | ∀ k ∈ Finset.range n, unitIncrement W k ω ≤ c} =
      ⋂ k ∈ Finset.range n, {ω | unitIncrement W k ω ≤ c} := by ext ω; simp
  rw [he, (independent_unitIncrements hW).meas_biInter
    (S := Finset.range n) (s := fun k ↦ {ω | unitIncrement W k ω ≤ c})
    (fun k _ ↦ ⟨Iic c, measurableSet_Iic, rfl⟩)]
  have hmass (k : ℕ) : μ {ω | unitIncrement W k ω ≤ c} = (gaussianReal 0 1) (Iic c) :=
    (unitIncrement_hasLaw hW k).measure_eq measurableSet_Iic
  simp only [hmass, Finset.prod_const, Finset.card_range]

/-- A one-sided Gaussian forcing trial always has a positive success
probability, at every finite threshold. -/
theorem unit_failure_lt_one (c : ℝ) : (gaussianReal 0 1) (Iic c) < 1 := by
  let : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have hp : 0 < (gaussianReal 0 1) (Ioi c) :=
    isOpen_Ioi.measure_pos _ nonempty_Ioi
  simpa only [compl_Ioi, tsub_zero] using
    prob_compl_lt_one_sub_of_lt_prob hp measurableSet_Ioi

/-- Takes actual reflected equations on every finite horizon, a
nonnegative full target, and a positive constant Brownian loading. The
closed first-hit time has a geometric integer-time survival bound. The
proof uses containment in failed independent forcing trials, so arbitrary
dependence of target and entering state is retained. -/
theorem scalar_wait_geometric {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (ν : ℝ≥0) {χ : ℝ} (hχ : 0 < χ)
    (α : ℝ) (x target : ℝ≥0 → Ω → ℝ) (hxc : ∀ ω, Continuous fun t ↦ x t ω)
    (hx : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
      ScalarDynamics H.coe_nonneg (restrictScalar H (fun t ↦ x t ω) (hxc ω))
        (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
        (fun t ↦ ν * (target t.toNNReal ω - x t.toNNReal ω)))
    (htarget : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ target t ω) (n : ℕ) :
    μ {ω | ((n : ℝ≥0) : WithTop ℝ≥0) < levelHit x α ω} ≤
      ((gaussianReal 0 1) (Iic (α * (1 + ν) / χ))) ^ n := by
  rw [← unit_failure_mass hW]
  apply measure_mono_ae
  filter_upwards [hx, htarget] with ω he hT
  intro hsurv k hk
  by_contra! hforce
  let H : ℝ≥0 := (k : ℝ≥0) + 1
  let a : HorizonTime (H : ℝ) := ⟨k, by positivity, by simp [H]⟩
  let b : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hxe : ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ x t ω) (hxc ω))
      (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
      (fun t ↦ ν * (target t.toNNReal ω -
        (restrictScalar H (fun u ↦ x u ω) (hxc ω)).IccExtend H.coe_nonneg t)) := by
    apply (he H).congr_forcing
    intro t ht
    dsimp only
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
    rfl
  have hi : α * (1 + ν * ((b : ℝ) - a)) <
      restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ) b -
        restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ) a := by
    have h := (div_lt_iff₀ hχ).mp hforce
    change α * (1 + ν * ((H : ℝ) - k)) <
      χ * W (H : ℝ).toNNReal ω - χ * W (k : ℝ).toNNReal ω
    simpa [H, unitIncrement, mul_sub, mul_comm] using h
  obtain ⟨t, _, hxt⟩ := upcross_between H.coe_nonneg ν α _ _
    (fun t ↦ target t.toNNReal ω) hxe a b (by
      change (k : ℝ) ≤ (H : ℝ)
      simp [H]) (fun t _ ↦ hT t.val.toNNReal) hi
  have ht : t.val.toNNReal ≤ (n : ℝ≥0) := by
    have hHn : H ≤ (n : ℝ≥0) := by
      dsimp [H]
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    exact (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hHn
  exact not_le_of_gt hsurv ((levelHit_le_iff (hxc ω) α n).mpr ⟨_, ht, hxt.le⟩)

end
end MindFormal.A699Shared
