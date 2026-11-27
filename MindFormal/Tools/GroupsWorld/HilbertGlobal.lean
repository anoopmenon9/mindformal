import MindFormal.Tools.GroupsWorld.HilbertPicardBounds
import MindFormal.Tools.ReflectedGlobal
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Factorial Picard estimates and strong reflected existence on every
finite horizon, with countably many original Brownian sources. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Nat
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace HSLipschitzCoeff
variable (c : HSLipschitzCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
  (reflect : PathReflection I) {T : ℝ≥0} {x₀ : Ω → I → ℝ}

def rate (c : HSLipschitzCoeff ℱ I J) (reflect : PathReflection I) (T : ℝ≥0) : ℝ≥0 :=
  2 * reflect.lip ^ 2 * c.L ^ 2 * (T + 4)

omit [Countable J] in
theorem coe_rate : ((c.rate reflect T : ℝ≥0) : ℝ≥0∞)
    = 2 * (reflect.lip : ℝ≥0∞) ^ 2 * (c.L : ℝ≥0∞) ^ 2 * (T + 4) := by
  simp [rate]

theorem cut_picard_sub_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    (∫⁻ z in cutSet t, ‖c.picard hB reflect hnull hx₀ hx₀2 X z
        - c.picard hB reflect hnull hx₀ hx₀2 Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      ≤ (c.rate reflect T : ℝ≥0∞) * ∫⁻ u in Set.Ioc 0 (min t T),
        ∫⁻ z in cutSet u, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T) ∂timeMeasure := by
  have hX := c.stronglyMeasurable_solPath hB reflect hnull hx₀ X
  have hY := c.stronglyMeasurable_solPath hB reflect hnull hx₀ Y
  have hg : Measurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦
      ‖c.solPath hB reflect x₀ X z.1 z.2 - c.solPath hB reflect x₀ Y z.1 z.2‖ₑ ^ 2 := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hX.sub hY).measurable.enorm.pow_const 2
  have he : (∫⁻ z in cutSet t, ‖c.picard hB reflect hnull hx₀ hx₀2 X z
        - c.picard hB reflect hnull hx₀ hx₀2 Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      = ∫⁻ z in cutSet t, ‖c.solPath hB reflect x₀ X z.1 z.2
          - c.solPath hB reflect x₀ Y z.1 z.2‖ₑ ^ 2 ∂(predMeasure ℱ μ T) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (c.coeFn_picard hB reflect hnull hx₀ hx₀2 X),
      ae_restrict_of_ae (c.coeFn_picard hB reflect hnull hx₀ hx₀2 Y)] with z h1 h2
    rw [h1, h2]
  rw [he, lintegral_cutSet' hg, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun u ↦ by
    simpa only [coe_rate] using c.lintegral_solPath_sub_sq hB reflect x₀ X Y u

theorem cut_picard_iterate_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (n : ℕ) (t : ℝ≥0) :
    (∫⁻ z in cutSet t, ‖(c.picard hB reflect hnull hx₀ hx₀2)^[n] X z
        - (c.picard hB reflect hnull hx₀ hx₀2)^[n] Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
      ≤ (∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
        * (((c.rate reflect T * min t T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) := by
  set Φ := c.picard hB reflect hnull hx₀ hx₀2
  refine iterate_bound (F := fun n t ↦ ∫⁻ z in cutSet t, ‖Φ^[n] X z - Φ^[n] Y z‖ₑ ^ 2
    ∂(predMeasure ℱ μ T)) (fun t ↦ ?_) (fun n t ↦ ?_) n t
  · simp only [Function.iterate_zero, id_eq]
    rw [← setLIntegral_cutSet_min]
    exact lintegral_mono_set (cutSet_mono (min_le_right t T))
  · simp only [Function.iterate_succ_apply']
    exact c.cut_picard_sub_le hB reflect hnull hx₀ hx₀2 _ _ t

theorem picard_iterate_contractingWith
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {n : ℕ}
    (hn : (c.rate reflect T * T) ^ n / n ! < 1) :
    ContractingWith (NNReal.sqrt ((c.rate reflect T * T) ^ n / n !))
      (c.picard (T := T) hB reflect hnull hx₀ hx₀2)^[n] := by
  refine ⟨by rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.mpr hn,
    fun X Y ↦ LipschitzCoeff.le_of_sq_le_sq ?_⟩
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, edist_sq_eq_cut, edist_sq_eq_cut, mul_comm]
  have h := c.cut_picard_iterate_le hB reflect hnull hx₀ hx₀2 X Y n T
  rwa [min_self] at h

def IsSolution (reflect : PathReflection I) (x₀ : Ω → I → ℝ)
    (Z : ℝ≥0 → Ω → I → ℝ) : Prop :=
  (∀ ω, Continuous fun t ↦ Z t ω) ∧ StronglyAdapted ℱ Z ∧
    ∃ hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T),
      ∀ᵐ ω ∂μ, ∀ t, Z t ω = c.solPath hB reflect x₀ (hZ.toLp _) t ω

theorem picard_class_of_isSolution
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {Z : ℝ≥0 → Ω → I → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ Z t ω) (ha : StronglyAdapted ℱ Z)
    (hZ : MemLp (fun z : ℝ≥0 × Ω ↦ Z z.1 z.2) 2 (predMeasure ℱ μ T))
    (heq : ∀ᵐ ω ∂μ, ∀ t, Z t ω = c.solPath hB reflect x₀ (hZ.toLp _) t ω) :
    c.picard hB reflect hnull hx₀ hx₀2 (hZ.toLp _) = hZ.toLp _ := by
  have hZp : StronglyMeasurable[ℱ.predictable] fun z : ℝ≥0 × Ω ↦ Z z.1 z.2 :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous ha
      fun ω _ ↦ (hc ω).continuousWithinAt
  apply Lp.ext
  filter_upwards [c.coeFn_picard hB reflect hnull hx₀ hx₀2 (hZ.toLp _), hZ.coeFn_toLp,
    ae_predMeasure_of_ae (T := T)
      (c.stronglyMeasurable_solPath hB reflect hnull hx₀ (hZ.toLp _)) hZp
        (by filter_upwards [heq] with ω hω u using (hω u).symm)] with z h1 h2 h3
  rw [h1, h2, h3]

theorem exists_unique_solution
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ Z : ℝ≥0 → Ω → I → ℝ, c.IsSolution (T := T) hB reflect x₀ Z ∧
      ∀ Z', c.IsSolution (T := T) hB reflect x₀ Z' →
        ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z t ω := by
  obtain ⟨n, hn⟩ := exists_pow_div_factorial_lt_one (c.rate reflect T * T)
  set Φ := c.picard (T := T) hB reflect hnull hx₀ hx₀2
  have hΦ := c.picard_iterate_contractingWith hB reflect hnull hx₀ hx₀2 hn
  set X := ContractingWith.fixedPoint Φ^[n] hΦ
  have hX : Φ X = X := hΦ.isFixedPt_fixedPoint_iterate
  have hZ := c.memLp_solPath hB reflect hnull hx₀ hx₀2 X
  have hcl : hZ.toLp _ = X := hX
  refine ⟨c.solPath hB reflect x₀ X, ⟨c.continuous_solPath hB reflect x₀ X,
    c.stronglyAdapted_solPath hB reflect hnull hx₀ X, hZ, ?_⟩, ?_⟩
  · exact .of_forall fun ω t ↦ by rw [hcl]
  · rintro Z' ⟨hc', ha', hZ', heq'⟩
    have hfix := c.picard_class_of_isSolution hB reflect hnull hx₀ hx₀2 hc' ha' hZ' heq'
    have hY : hZ'.toLp _ = X := hΦ.fixedPoint_unique (Function.IsFixedPt.iterate hfix n)
    filter_upwards [heq'] with ω hω t
    rw [hω t, hY]

end HSLipschitzCoeff
end
end MindFormal.GroupsWorld
