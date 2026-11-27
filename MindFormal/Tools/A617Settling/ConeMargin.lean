import MindFormal.Tools.A617Settling.BrownianCones
set_option linter.style.header false

/-! Uniform square-root margins in the Brownian cone, also after a
finite stopping time. A locally bounded drift is smaller than this
margin near zero. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

def marginCone {J : Type*} (x v w : J) : Set (J → ℝ) :=
  {z | (1 / 10 : ℝ) * (|z v| + |z w|) + 1 < z x}

theorem measurableSet_marginCone {J : Type*} (x v w : J) :
    MeasurableSet (marginCone x v w) :=
  measurableSet_lt ((measurable_const.mul
    ((measurable_pi_apply v).abs.add (measurable_pi_apply w).abs)).add_const 1)
    (measurable_pi_apply x)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem marginCone_mass (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w) :
    0 < μ {ω | (fun j ↦ B j 1 ω) ∈ marginCone x v w} := by
  let y : J → ℝ≥0 → ℝ := fun j t ↦ if j = x then 4 * (t : ℝ) else 0
  have hy j : Continuous (y j) := by
    dsimp [y]
    split_ifs <;> fun_prop
  have hy0 j : y j 0 = 0 := by simp [y]
  have hp := BrownianTube.joint_brownian_translatedTube hB.brownian hB.joint_independent
    y hy hy0 1 (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num)
  apply hp.trans_le (measure_mono ?_)
  intro ω hω
  have hx := hω x 1 le_rfl
  have hv := hω v 1 le_rfl
  have hw := hω w 1 le_rfl
  simp only [y, ite_eq_left rfl, NNReal.coe_one, mul_one,
    ite_eq_right hxv.symm, ite_eq_right hxw.symm, sub_zero] at hx hv hw
  change (1 / 10 : ℝ) * (|B v 1 ω| + |B w 1 ω|) + 1 < B x 1 ω
  have hx' := (abs_lt.mp hx).1
  linarith

def marginRecurrence (r : ℕ → ℝ≥0) (x v w : J) : Set (J → ℝ≥0 → ℝ) :=
  tailEvent (fun n b j ↦ (Real.sqrt (r n))⁻¹ * b j (r n)) (marginCone x v w)

omit [Finite J] in
theorem measurableSet_marginRecurrence (r : ℕ → ℝ≥0) (x v w : J) :
    MeasurableSet (marginRecurrence r x v w) := by
  apply measurableSet_tailEvent _ _ 0 (fun n _ ↦ ?_) (measurableSet_marginCone x v w)
  exact Measurable.of_eval fun j ↦ measurable_const.mul
    ((measurable_pi_apply _).comp (measurable_pi_apply j))

theorem source_margin_recurrence (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hanti : Antitone r)
    (hpos : ∀ n, r n ≠ 0) :
    ∀ᵐ ω ∂μ, (fun j t ↦ B j t ω) ∈ marginRecurrence r x v w := by
  have hrec := source_transformed_near_zero_recurrence hB r hr hanti
    (fun n z j ↦ (Real.sqrt (r n))⁻¹ * z j)
    (fun _ ↦ Measurable.of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j))
    _ (measurableSet_marginCone x v w)
    (μ {ω | (fun j ↦ B j 1 ω) ∈ marginCone x v w})
    (marginCone_mass hB x v w hxv hxw)
    (fun n ↦ ((scaled_endpoint_law hB (hpos n)).measure_mem_eq
      (measurableSet_marginCone x v w)).ge)
  simpa only [marginRecurrence, tailEvent, mem_iInter, mem_iUnion, mem_preimage] using hrec

theorem stopping_margin_recurrence (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hanti : Antitone r)
    (hpos : ∀ n, r n ≠ 0) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, BrownianFiltration.futureAt B τ ω ∈ marginRecurrence r x v w := by
  have hid : IdentDistrib (BrownianFiltration.futureAt B τ)
      (fun ω j t ↦ B j t ω) μ μ :=
    ⟨hB.aemeasurable_futureAt hτ,
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ hB.measurable j t).aemeasurable,
      hB.map_futureAt_eq_paths hτ⟩
  exact hid.symm.ae_mem_snd (measurableSet_marginRecurrence r x v w)
    (source_margin_recurrence hB x v w hxv hxw r hr hanti hpos)

end
end MindFormal.A617Settling
