import MindFormal.Tools.ReflectedSDE
set_option linter.style.header false

/-!
The reflected equation of `ReflectedSDE` on any horizon. The Picard map's time-resolved estimate
`d_{t}(ΦX, ΦY) ≤ rate ∫_{(0,t]} d_u(X, Y) du` for the cut squared distances iterates to
`d_T(ΦⁿX, ΦⁿY) ≤ (rate T)ⁿ / n! d_T(X, Y)`, so some iterate of the map is a contraction on any
horizon `T`, and the map has a unique fixed point there: the solution exists and is unique on any
horizon without gluing steps. The same iteration is the Grönwall argument.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc measurableEmbedding_nnrealCoe)

/-- `∫_{(0,m]} uⁿ du = m^{n+1} / (n+1)`. -/
theorem lintegral_Ioc_pow (m : ℝ≥0) (n : ℕ) :
    ∫⁻ u in Set.Ioc 0 m, (u : ℝ≥0∞) ^ n ∂timeMeasure
      = ((m ^ (n + 1) / (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hG : ∀ u : ℝ≥0, (Set.Ioc 0 m).indicator (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) ^ n) u
      = (Set.Ioc 0 (m : ℝ)).indicator (fun y ↦ ENNReal.ofReal y ^ n) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc 0 m
    · have hu' : (u : ℝ) ∈ Set.Ioc 0 (m : ℝ) := ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu', ENNReal.ofReal_coe_nnreal]
    · have hu' : (u : ℝ) ∉ Set.Ioc 0 (m : ℝ) :=
        fun h ↦ hu ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  rw [← lintegral_indicator measurableSet_Ioc]
  simp_rw [hG]
  rw [timeMeasure, ← measurableEmbedding_nnrealCoe.lintegral_map,
    measurableEmbedding_nnrealCoe.map_comap, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Set.Ioc 0 (m : ℝ) ∩ Set.range ((↑) : ℝ≥0 → ℝ) = Set.Ioc 0 (m : ℝ) := by
    rw [Set.inter_eq_left]
    intro y hy
    exact ⟨⟨y, hy.1.le⟩, rfl⟩
  have hint : MeasureTheory.IntegrableOn (fun y : ℝ ↦ y ^ n) (Set.Ioc 0 (m : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (NNReal.coe_nonneg m)).mp
      ((continuous_pow n).intervalIntegrable 0 m)
  rw [hsub, setLIntegral_congr_fun measurableSet_Ioc
      (fun y hy ↦ (ENNReal.ofReal_pow hy.1.le n).symm),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ pow_nonneg hy.1.le n),
    ← intervalIntegral.integral_of_le (NNReal.coe_nonneg m), integral_pow]
  rw [show ((m : ℝ) ^ (n + 1) - 0 ^ (n + 1)) / (n + 1) = ((m ^ (n + 1) / (n + 1) : ℝ≥0) : ℝ) by
    push_cast; simp, ENNReal.ofReal_coe_nnreal]

/-- **Iterated integral bounds**, the Grönwall iteration: if `F 0 ≤ A` and
`F (n+1) t ≤ C ∫_{(0, t ∧ T]} F n`, then `F n t ≤ A (C (t ∧ T))ⁿ / n!`. -/
theorem iterate_bound {F : ℕ → ℝ≥0 → ℝ≥0∞} {A : ℝ≥0∞} {C T : ℝ≥0} (h0 : ∀ t, F 0 t ≤ A)
    (hs : ∀ n t, F (n + 1) t ≤ C * ∫⁻ u in Set.Ioc 0 (min t T), F n u ∂timeMeasure) :
    ∀ n t, F n t ≤ A * (((C * min t T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) := by
  intro n
  induction n with
  | zero => intro t; simpa using h0 t
  | succ n ih =>
    intro t
    refine (hs n t).trans ?_
    have hpt : ∀ u ∈ Set.Ioc 0 (min t T),
        F n u ≤ A * ((C ^ n / n ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ n := by
      intro u hu
      have h := ih u
      rw [min_eq_left (hu.2.trans (min_le_right t T))] at h
      refine h.trans (le_of_eq ?_)
      rw [mul_assoc, ← ENNReal.coe_pow, ← ENNReal.coe_mul]
      congr 2
      rw [mul_pow, div_mul_eq_mul_div]
    calc (C : ℝ≥0∞) * ∫⁻ u in Set.Ioc 0 (min t T), F n u ∂timeMeasure
        ≤ C * ∫⁻ u in Set.Ioc 0 (min t T),
            A * ((C ^ n / n ! : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) ^ n ∂timeMeasure := by
          exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hpt) _
      _ = A * ((C * (C ^ n / n !) * ((min t T) ^ (n + 1) / (n + 1)) : ℝ≥0) : ℝ≥0∞) := by
          rw [lintegral_const_mul _ (measurable_coe_nnreal_ennreal.pow_const n), lintegral_Ioc_pow]
          push_cast
          ring
      _ = A * (((C * min t T) ^ (n + 1) / (n + 1) ! : ℝ≥0) : ℝ≥0∞) := by
          congr 2
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ C]
          field_simp
          push_cast
          ring

/-- For any constant, some `xⁿ / n!` is below `1`. -/
theorem exists_pow_div_factorial_lt_one (x : ℝ≥0) : ∃ n, x ^ n / n ! < 1 := by
  obtain ⟨n, hn⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop (x : ℝ)).eventually_lt_const
    one_pos).exists
  refine ⟨n, ?_⟩
  rw [← NNReal.coe_lt_coe]
  push_cast
  exact hn

namespace ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

namespace LipschitzCoeff

variable [Fintype I] [Fintype J] (c : LipschitzCoeff ℱ I J) {T : ℝ≥0}
  [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (reflect : PathReflection I)
  {x₀ : Ω → I → ℝ}

include hB in
/-- **The iterates of the Picard map**: the cut squared distance at `t` of the `n`-th images of two
states is at most `(rate (t ∧ T))ⁿ / n!` times the states' squared distance. -/
theorem cut_picard_iterate_le (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    (X Y : Lp (I → ℝ) 2 (predMeasure ℱ μ T)) (n : ℕ) (t : ℝ≥0) :
    ∫⁻ z in cutSet t, ‖(c.picard hB reflect hnull hx₀ hx₀2)^[n] X z
        - (c.picard hB reflect hnull hx₀ hx₀2)^[n] Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T)
      ≤ (∫⁻ z in cutSet T, ‖X z - Y z‖ₑ ^ 2 ∂(predMeasure ℱ μ T))
        * (((c.rate reflect T * min t T) ^ n / n ! : ℝ≥0) : ℝ≥0∞) := by
  set Φ := c.picard hB reflect hnull hx₀ hx₀2
  refine iterate_bound (F := fun n t ↦ ∫⁻ z in cutSet t, ‖Φ^[n] X z - Φ^[n] Y z‖ₑ ^ 2
    ∂(predMeasure ℱ μ T)) (fun t ↦ ?_) (fun n t ↦ ?_) n t
  · simp only [Function.iterate_zero, id_eq]
    rw [← setLIntegral_cutSet_min]
    exact lintegral_mono_set (cutSet_mono (min_le_right t T))
  · simp only [Function.iterate_succ_apply']
    rw [coe_rate]
    exact c.cut_picard_sub_le hB reflect hnull hx₀ hx₀2 _ _ t

include hB in
/-- **Some iterate of the Picard map is a contraction, on any horizon.** -/
theorem picard_iterate_contractingWith (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) {n : ℕ}
    (hn : (c.rate reflect T * T) ^ n / n ! < 1) :
    ContractingWith (NNReal.sqrt ((c.rate reflect T * T) ^ n / n !))
      (c.picard (T := T) hB reflect hnull hx₀ hx₀2)^[n] := by
  refine ⟨by rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.mpr hn,
    fun X Y ↦ le_of_sq_le_sq ?_⟩
  rw [mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt, edist_sq_eq_cut, edist_sq_eq_cut, mul_comm]
  have h := c.cut_picard_iterate_le hB reflect hnull hx₀ hx₀2 X Y n T
  rwa [min_self] at h

include hB in
/-- **The reflected equation on any horizon.** With every null set known at time `0` and a start
known at time `0` and in `L²`, the reflected equation with Lipschitz coefficients has a solution `Z`
on `[0,T]`, equal on every path and at every time to the reflection of its free path; and every
solution is almost surely equal to `Z` at all times. -/
theorem exists_unique_solution (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ) :
    ∃ Z : ℝ≥0 → Ω → I → ℝ, c.IsSolution (μ := μ) (T := T) B reflect x₀ Z ∧
      ∀ Z', c.IsSolution (μ := μ) (T := T) B reflect x₀ Z' → ∀ᵐ ω ∂μ, ∀ t, Z' t ω = Z t ω := by
  obtain ⟨n, hn⟩ := exists_pow_div_factorial_lt_one (c.rate reflect T * T)
  set Φ := c.picard (T := T) hB reflect hnull hx₀ hx₀2
  have hΦ := c.picard_iterate_contractingWith hB reflect hnull hx₀ hx₀2 hn
  set X := ContractingWith.fixedPoint Φ^[n] hΦ
  have hX : Φ X = X := hΦ.isFixedPt_fixedPoint_iterate
  have hZ := c.memLp_solPath hB reflect hnull hx₀ hx₀2 X
  have hcl : hZ.toLp _ = X := hX
  refine ⟨c.solPath B reflect x₀ X, ⟨c.continuous_solPath reflect x₀ X,
    c.stronglyAdapted_solPath hB reflect hnull hx₀ X, hZ, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun ω t ↦ by rw [hcl]
  · rintro Z' ⟨hc', ha', hZ', heq'⟩
    have hfix := c.picard_class_of_isSolution hB reflect hnull hx₀ hx₀2 hc' ha' hZ' heq'
    have hY : hZ'.toLp _ = X := hΦ.fixedPoint_unique (Function.IsFixedPt.iterate hfix n)
    filter_upwards [heq'] with ω hω t
    rw [hω t, hY]

end LipschitzCoeff

end ItoFiltration
end
end MindFormal
