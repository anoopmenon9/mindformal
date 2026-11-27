import MindFormal.Tools.GroupsWorld.FiniteStateBrackets
import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
set_option linter.style.header false

/-! Constant original loadings, finite variation, and an interval obstruction.
The quadratic variation is derived from independent Brownian sources. -/
namespace MindFormal.ReflectedLikelihoodPath
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology BigOperators
open BrownianFiltration
attribute [local instance] Classical.propDecidable

theorem bv_sum {D K : Type*} [LinearOrder D] (s : Finset K)
    (f : K → D → ℝ) (S : Set D) (hf : ∀ k ∈ s, BoundedVariationOn (f k) S) :
    BoundedVariationOn (fun t ↦ ∑ k ∈ s, f k t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GroupsWorld.boundedVariationOn_const_real (D := D) 0 S
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact GroupsWorld.boundedVariationOn_add_real
      (hf k (Finset.mem_insert_self k s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

theorem bv_translate {f : ℝ≥0 → ℝ} {u T : ℝ≥0}
    (hf : BoundedVariationOn f (Icc 0 (u + T))) :
    BoundedVariationOn (fun t ↦ f (u + t)) (Icc 0 T) := by
  exact ne_top_of_le_ne_top hf (eVariationOn.comp_le_of_monotoneOn f
    (fun t : ℝ≥0 ↦ u + t) (fun _ _ _ _ h ↦ add_le_add le_rfl h)
    (fun t ht ↦ ⟨bot_le, add_le_add le_rfl ht.2⟩))

theorem independent_combined_norm {K J : Type*} [Fintype K] [Fintype J]
    (source : K → J) (hinj : Function.Injective source) (σ : K → ℝ) :
    loadNormSq (fun j ↦ ∑ k, if j = source k then σ k else 0) = ∑ k, σ k ^ 2 := by
  classical
  have hprod (k l : K) :
      (∑ j, (if j = source k then σ k else 0) *
        (if j = source l then σ l else 0)) = if k = l then σ k ^ 2 else 0 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : k = l
    · subst l
      simp [pow_two]
    · have hs : source k ≠ source l := fun hkl ↦ h (hinj hkl)
      simp [h, hs]
  simp only [loadNormSq, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, ∑ l, ∑ j, (if j = source k then σ k else 0) *
        (if j = source l then σ l else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      simpa only [mul_comm] using Finset.sum_comm (s := (Finset.univ : Finset J))
        (t := (Finset.univ : Finset K))
        (f := fun j l ↦ (if j = source k then σ k else 0) *
          (if j = source l then σ l else 0))
    _ = _ := by simp_rw [hprod]; simp [pow_two]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem loaded_shift_qv (hB : BrownianFiltration μ ℱ B) (a : J → ℝ)
    (ha : 0 < loadNormSq a) (u T : ℝ≥0) :
    TendstoInMeasure μ (quadraticSum
      (fun t ω ↦ loadedSum a B (u + t) ω - loadedSum a B u ω) T)
      atTop (fun _ ↦ loadNormSq a * T) := by
  let c := (Real.sqrt (loadNormSq a))⁻¹
  let M := fun t ω ↦ loadedSum a B (u + t) ω - loadedSum a B u ω
  let X := fun t ω ↦ c * M t ω
  have hX : IsBrownianReal X μ := by
    convert (loaded_isBrownianReal hB.brownian hB.joint_independent a ha).shift u using 1
    funext t ω
    dsimp [X, M, c]
    ring
  have hm : ∀ t, Measurable (X t) := fun t ↦
    ((hB.measurable_loadedSum a (u + t)).sub (hB.measurable_loadedSum a u)).const_mul c
  have hq := MathFin.QuadraticVariationL2.tendstoInMeasure_qv
    hX.toIsPreBrownianReal hm T
  have hz : TendstoInMeasure μ (fun _ : ℕ ↦ fun _ : Ω ↦ (0 : ℝ)) atTop
      (fun _ ↦ 0) := tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ tendsto_const_nhds)
  have hl := tendstoInMeasure_real_comp₂
    (fun n ↦ (measurable_quadraticSum hm T n).aemeasurable)
    (fun _ ↦ aemeasurable_const) hq hz
    (H := fun z ↦ loadNormSq a * z.1) (by fun_prop)
  have hc : loadNormSq a * c ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt ha.le, mul_inv_cancel₀ ha.ne']
  have he (n : ℕ) (ω : Ω) :
      loadNormSq a * quadraticSum X T n ω = quadraticSum M T n ω := by
    simp only [quadraticSum, X, ← mul_sub, mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, hc, one_mul]
  simpa only [he] using hl

/-- Finite variation is proved separately from native equations; it is not
the desired quadratic variation supplied as a premise. -/
theorem shifted_variation (hB : BrownianFiltration μ ℱ B) (a : J → ℝ)
    (ha : 0 < loadNormSq a) (X : ℝ≥0 → Ω → ℝ) (u T : ℝ≥0)
    (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ ω ∂μ, ContinuousOn
      (fun t ↦ X t ω - loadedSum a B t ω) (Icc 0 (u + T)))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn
      (fun t ↦ X t ω - loadedSum a B t ω) (Icc 0 (u + T))) :
    TendstoInMeasure μ (quadraticSum (fun t ω ↦ X (u + t) ω) T)
      atTop (fun _ ↦ loadNormSq a * T) := by
  let M := fun t ω ↦ loadedSum a B (u + t) ω - loadedSum a B u ω
  let D := fun t ω ↦ X (u + t) ω - M t ω
  have hd (t : ℝ≥0) (ω : Ω) : D t ω =
      (X (u + t) ω - loadedSum a B (u + t) ω) + loadedSum a B u ω := by
    dsimp [D, M]
    ring
  have hDc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ D t ω) (Icc 0 T) := by
    filter_upwards [hc] with ω hω
    simp_rw [hd]
    exact (hω.comp (by fun_prop)
      (fun t ht ↦ ⟨bot_le, add_le_add le_rfl ht.2⟩)).add continuousOn_const
  have hDv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ D t ω) (Icc 0 T) := by
    filter_upwards [hv] with ω hω
    simp_rw [hd]
    have hb := bv_translate (u := u) (T := T) hω
    have hk := GroupsWorld.boundedVariationOn_const_real (D := ℝ≥0)
      (loadedSum a B u ω) (Icc 0 T)
    exact GroupsWorld.boundedVariationOn_add_real hb hk
  have hMm : ∀ t, Measurable (M t) := fun t ↦
    (hB.measurable_loadedSum a (u + t)).sub (hB.measurable_loadedSum a u)
  have h := tendstoInMeasure_qv_add_bv M D T hMm
    (fun t ↦ (hm (u + t)).sub (hMm t)) hDc hDv (loaded_shift_qv hB a ha u T)
  convert h using 1
  congr 1
  funext t ω
  dsimp [D]
  ring

omit [IsProbabilityMeasure μ] in
/-- A positive interval bracket excludes every constant path on one common
probability-one set. No measurability assumption on that path event is needed. -/
theorem not_constant_of_positive_qv (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {q : ℝ}
    (hq : 0 < q) (h : TendstoInMeasure μ (quadraticSum X T) atTop (fun _ ↦ q)) :
    ∀ᵐ ω ∂μ, ∀ χ : ℝ, ¬ ∀ t ∈ Icc 0 T, X t ω = χ := by
  obtain ⟨ns, _, hs⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hs] with ω hω χ hconst
  have hz (n : ℕ) : quadraticSum X T (ns n) ω = 0 := by
    unfold quadraticSum
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k < ns n := Finset.mem_range.mp hk
    rw [hconst _ ⟨bot_le, MathFin.ItoIntegralBrownian.unifPart_le_T
      (by omega : k + 1 ≤ ns n)⟩,
      hconst _ ⟨bot_le, MathFin.ItoIntegralBrownian.unifPart_le_T
        (by omega : k ≤ ns n)⟩]
    simp
  simp only [hz] at hω
  exact hq.ne' (tendsto_nhds_unique tendsto_const_nhds hω).symm

end
end MindFormal.ReflectedLikelihoodPath
