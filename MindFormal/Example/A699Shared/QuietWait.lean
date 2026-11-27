import MindFormal.Example.A699Shared.QuietRaceLaw
import MindFormal.Tools.A699Shared.CompactGeometric
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried Filter
open scoped NNReal ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Geometric failure bound for the actual learning mind at plain zero.
The same bound works for every bounded physical calendar and every
activity. There is no stopped or frozen bank and no prescribed target. -/
theorem quiet_noarrival_geometric (C : Calendar N) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N 1))
    (hG : CompletedEquationGround G) (α : ℝ) (n : ℕ) (i : Fin N) :
    G.μ {ω | ∀ t : HorizonTime (n : ℝ), quietActivity C P he G hG n ω i t < α} ≤
      ((gaussianReal 0 1) (Iic (α * (1 + (P.ν : ℝ)) / e))) ^ n := by
  let concept := Function.Embedding.refl (Fin N)
  exact compact_wait_geometric (groundSubfamily G (activitySource concept)) i
    (quietRate P) he α n (fun ω ↦ quietActivity C P he G hG n ω i)
    (fun t ω ↦ quietNativeTarget C P he G hG n t.toNNReal ω i)
    ((quietActivity_dynamics C P he G hG n concept).mono fun ω hω ↦ hω i)
    (.of_forall fun ω t ↦ (quietNativeTarget_bounds C P he G hG n t.val.toNNReal ω i).1)

/-- A common finite deadline, as large as prescribed, makes the native
arrival probability at least one half for every physical view. Its
existence follows from the geometric forcing trials while both writers
continue, so it applies to the long untrained CC5 comparison. -/
theorem quiet_arrival_deadline (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (α : ℝ) (K : ℝ≥0) :
    ∃ n : ℕ, K ≤ (n : ℝ≥0) ∧ ∀ (C : Calendar N) (i : Fin N),
      1/2 ≤ G.μ.real (arrival (C.experiment (by omega) P e he G hG n) 0 n α i) := by
  let := G.probability
  let p := (gaussianReal 0 1) (Iic (α * (1 + (P.ν : ℝ)) / e))
  have hp : p < 1 := unit_failure_lt_one _
  have ht := (tendsto_order.mp (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)).2
    (1/2) (by norm_num : (0 : ℝ≥0∞) < 1/2)
  obtain ⟨n,hn,hK⟩ := (ht.and (eventually_ge_atTop ⌈K⌉₊)).exists
  refine ⟨n,(Nat.le_ceil K).trans (by exact_mod_cast hK),?_⟩
  intro C i
  let A := arrival (C.experiment (by omega) P e he G hG n) 0 n α i
  have hA : MeasurableSet A := arrival_measurable _ _ _ _ _
  have hb : G.μ Aᶜ ≤ p^n := by
    convert quiet_noarrival_geometric C P he G hG α n i using 1
    congr 1
    ext ω
    simp only [A,arrival,quietActivity,pathCoordinate,mem_compl_iff,mem_ofPred_eq,
      not_exists,not_le,ContinuousMap.coe_mk,mindActivity,stateWindow]
  have hr : G.μ.real Aᶜ ≤ 1/2 := by
    have hh := ENNReal.toReal_mono (by norm_num : (1/2 : ℝ≥0∞) ≠ ∞) (hb.trans hn.le)
    simpa only [Measure.real,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hh
  rw [probReal_compl_eq_one_sub hA] at hr
  linarith

end
end MindFormal.A699Shared
