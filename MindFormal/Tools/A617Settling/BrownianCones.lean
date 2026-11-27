import MindFormal.Tools.A617Settling.GermRecurrence
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! A Brownian activity increment can dominate both value increments
arbitrarily close to zero. The cone works for every entering value,
because the native bounded value reads are Lipschitz. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

def positiveCone {J : Type*} (x v w : J) : Set (J → ℝ) :=
  {z | (1 / 10 : ℝ) * (|z v| + |z w|) < z x}

theorem measurableSet_positiveCone {J : Type*} (x v w : J) :
    MeasurableSet (positiveCone x v w) := by
  exact measurableSet_lt (measurable_const.mul
    ((measurable_pi_apply v).abs.add (measurable_pi_apply w).abs))
    (measurable_pi_apply x)

theorem positiveCone_mul {J : Type*} (x v w : J) (z : J → ℝ)
    {a : ℝ} (ha : 0 < a) :
    (fun j ↦ a * z j) ∈ positiveCone x v w ↔ z ∈ positiveCone x v w := by
  change (1 / 10 : ℝ) * (|a * z v| + |a * z w|) < a * z x ↔ _
  rw [abs_mul, abs_mul, abs_of_pos ha]
  rw [show (1 / 10 : ℝ) * (a * |z v| + a * |z w|) =
    a * ((1 / 10 : ℝ) * (|z v| + |z w|)) by ring]
  exact mul_lt_mul_iff_right₀ ha

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem scaled_endpoint_law (hB : BrownianFiltration μ ℱ B)
    {c : ℝ≥0} (hc : c ≠ 0) :
    IdentDistrib (fun ω j ↦ (Real.sqrt c)⁻¹ * B j c ω)
      (fun ω j ↦ B j 1 ω) μ μ := by
  let := Fintype.ofFinite J
  have hs j : HasLaw (fun ω ↦ (Real.sqrt c)⁻¹ * B j c ω)
      (gaussianReal 0 1) μ := by
    simpa using ((hB.brownian j).smul hc).hasLaw_eval 1
  have hi := hB.joint_independent.comp
    (fun _ (z : ℝ≥0 → ℝ) ↦ (Real.sqrt c)⁻¹ * z c) (fun _ ↦ by fun_prop)
  have hj := hB.joint_independent.comp
    (fun _ (z : ℝ≥0 → ℝ) ↦ z 1) (fun _ ↦ measurable_pi_apply _)
  refine ⟨(Measurable.of_eval fun j ↦ measurable_const.mul (hB.measurable j c)).aemeasurable,
    (Measurable.of_eval fun j ↦ hB.measurable j 1).aemeasurable, ?_⟩
  have h1 := hi.map_fun_eq_pi_map (fun j ↦
    (measurable_const.mul (hB.measurable j c)).aemeasurable)
  have h2 := hj.map_fun_eq_pi_map (fun j ↦ (hB.measurable j 1).aemeasurable)
  simp only [Pi.mul_apply] at h1 h2
  rw [h1, h2]
  congr 1
  funext j
  exact (hs j).map_eq.trans ((hB.brownian j).hasLaw_eval 1).map_eq.symm

omit [IsProbabilityMeasure μ] in
theorem positiveCone_mass (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w) :
    0 < μ {ω | (fun j ↦ B j 1 ω) ∈ positiveCone x v w} := by
  let y : J → ℝ≥0 → ℝ := fun j t ↦ if j = x then 2 * (t : ℝ) else 0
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
  change (1 / 10 : ℝ) * (|B v 1 ω| + |B w 1 ω|) < B x 1 ω
  have hx' := (abs_lt.mp hx).1
  linarith

omit [IsProbabilityMeasure μ] in
theorem positiveCone_mass_eq (hB : BrownianFiltration μ ℱ B)
    (x v w : J) {c : ℝ≥0} (hc : c ≠ 0) :
    μ {ω | (fun j ↦ B j c ω) ∈ positiveCone x v w} =
      μ {ω | (fun j ↦ B j 1 ω) ∈ positiveCone x v w} := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.mpr hc
  have ha : 0 < (Real.sqrt c)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hc')
  have he := (scaled_endpoint_law hB hc).map_eq
  have hm := measurableSet_positiveCone x v w
  have hs : Measurable (fun ω j ↦ (Real.sqrt c)⁻¹ * B j c ω) :=
    Measurable.of_eval fun j ↦ measurable_const.mul (hB.measurable j c)
  have ht : Measurable (fun ω j ↦ B j 1 ω) := Measurable.of_eval fun j ↦ hB.measurable j 1
  have he' := congrArg (fun ν : Measure (J → ℝ) ↦ ν (positiveCone x v w)) he
  rw [Measure.map_apply hs hm, Measure.map_apply ht hm] at he'
  have hevent : {ω | (fun j ↦ (Real.sqrt c)⁻¹ * B j c ω) ∈ positiveCone x v w} =
      {ω | (fun j ↦ B j c ω) ∈ positiveCone x v w} :=
    Set.ext fun ω ↦ positiveCone_mul x v w (fun j ↦ B j c ω) ha
  change μ {ω | (fun j ↦ (Real.sqrt c)⁻¹ * B j c ω) ∈ positiveCone x v w} = _ at he'
  rwa [hevent] at he'

theorem source_cone_recurrence (hB : BrownianFiltration μ ℱ B)
    (x v w : J) (hxv : x ≠ v) (hxw : x ≠ w)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hanti : Antitone r)
    (hpos : ∀ n, r n ≠ 0) :
    ∀ᵐ ω ∂μ, ω ∈ tailEvent (fun n ω j ↦ B j (r n) ω) (positiveCone x v w) := by
  apply source_near_zero_recurrence hB r hr hanti _ (measurableSet_positiveCone x v w)
    (μ {ω | (fun j ↦ B j 1 ω) ∈ positiveCone x v w})
    (positiveCone_mass hB x v w hxv hxw)
  intro n
  exact (positiveCone_mass_eq hB x v w (hpos n)).ge

end
end MindFormal.A617Settling
