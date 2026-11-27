import MindTag
import MindFormal.Run.A641Awareness.ReflectionAllowance
import MindFormal.Chapters.Ch17.A640Standards.Budget

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- AS1's constant-loading expected-total allowance on the complete native
history. It derives endpoint integrability and preserves the physical floor,
the full target budget, correlated original rows, and all moving writers.
No independence between the actual target and its innovation is assumed. -/
@[clause "23.6" 53]
theorem result_23_6_53_L645
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (H : ℝ≥0)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (matrix : Fin (N a) → J → ℝ) (hmatrix : ∀ i,0<loadNormSq (matrix i))
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=matrix i j)
    (initial : ∀ i,Integrable (fun ω ↦ mindActivity (E.observed.path a 0 ω) i) μ) :
    Integrable (fun ω ↦ ∑ i,mindActivity (E.observed.path a H ω) i) μ ∧
    (∫ ω,∑ i,mindActivity (E.observed.path a H ω) i ∂μ)≤
      Real.exp (-(E.observed.member a).activity.ν*H)*
        (∫ ω,∑ i,mindActivity (E.observed.path a 0 ω) i ∂μ)+
      (1-(E.observed.member a).activity.g)*
        (1-Real.exp (-(E.observed.member a).activity.ν*H))+
      ∑ i,Real.sqrt (loadNormSq (matrix i))*
        Real.sqrt ((1-Real.exp (-2*(E.observed.member a).activity.ν*H))/
          (Real.pi*(E.observed.member a).activity.ν)) := by
  let ν := (E.observed.member a).activity.ν
  let g := (E.observed.member a).activity.g
  let rate : ℝ≥0 := ⟨ν,(E.observed.member a).activity.ν_pos.le⟩
  let Q (i : Fin (N a)) := ConstantOU.allowance hB (matrix i) (hmatrix i) rate H
  have hν : 0<ν := (E.observed.member a).activity.ν_pos
  have hQ (i) := ConstantOU.mean hB (matrix i) (hmatrix i) rate hν H
  have hQi : Integrable (fun ω ↦ ∑ i,Q i ω) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ (hQ i).1)
  have h0i : Integrable (fun ω ↦ ∑ i,mindActivity (E.observed.path a 0 ω) i) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ initial i)
  have hbound : ∀ᵐ ω ∂μ,
      (∑ i,mindActivity (E.observed.path a H ω) i)≤
      Real.exp (-ν*H)*(∑ i,mindActivity (E.observed.path a 0 ω) i)+
        (1-g)*(1-Real.exp (-ν*H))+(∑ i,Q i ω) := by
    filter_upwards [native_reflection_bound E a H floor uncapped matrix hmatrix hloading]
      with ω hω
    let T (i : Fin (N a)) : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
    have hTi (i) : IntervalIntegrable (T i) volume 0 H := (hω i).1
    have hsum : (∑ i,expConv ν (mindActivity (E.observed.path a 0 ω) i) (T i) H)=
        expConv ν (∑ i,mindActivity (E.observed.path a 0 ω) i) (fun s ↦ ∑ i,T i s) H := by
      simp_rw [expConv_eq]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        ← intervalIntegral.integral_finsetSum (fun i _ ↦
          (hTi i).continuousOn_mul (by fun_prop))]
      simp_rw [Finset.mul_sum]
    have htotal : IntervalIntegrable (fun s ↦ ∑ i,T i s) volume 0 H := by
      simpa only [Finset.sum_apply,Finset.sum_fn] using
        IntervalIntegrable.sum Finset.univ (fun i _ ↦ hTi i)
    have hmono := expConv_mono hν H.coe_nonneg
      (le_refl (∑ i,mindActivity (E.observed.path a 0 ω) i)) htotal
      (intervalIntegrable_const (c:=1-g)) (fun s _ ↦
        A640Standards.ReadObject.total_target_sum
          (support E.observed a s.toNNReal ω) (E.observed.member a).activity.σ_pos
          (E.observed.member a).activity.g_pos.le (E.observed.member a).activity.g_lt_one.le
          (fun _ ↦ (E.observed.member a).drift.transform.nonneg _))
    have hconst : expConv ν (∑ i,mindActivity (E.observed.path a 0 ω) i) (fun _ ↦ 1-g) H=
        Real.exp (-ν*H)*(∑ i,mindActivity (E.observed.path a 0 ω) i)+
          (1-g)*(1-Real.exp (-ν*H)) := by
      rw [expConv_eq,intervalIntegral.integral_mul_const,← mul_assoc,
        expKernel_integral hν]
      ring
    rw [hconst] at hmono
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ (hω i).2)
    rw [Finset.sum_add_distrib,hsum] at hs
    exact hs.trans (add_le_add hmono (le_refl _))
  have hupperi := ((h0i.const_mul (Real.exp (-ν*H))).add
    (integrable_const ((1-g)*(1-Real.exp (-ν*H))))).add hQi
  have hx0 : ∀ᵐ ω ∂μ,0≤∑ i,mindActivity (E.observed.path a H ω) i := by
    filter_upwards [E.observed.physical] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ (hω a H).1 i
  have hxm : Measurable (fun ω ↦ ∑ i,mindActivity (E.observed.path a H ω) i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((activity_adapted E.observed a i H).mono (ℱ.le H)).measurable
  have hxi : Integrable (fun ω ↦ ∑ i,mindActivity (E.observed.path a H ω) i) μ :=
    hupperi.mono' hxm.aestronglyMeasurable (by
      filter_upwards [hx0,hbound] with ω hx hb
      simpa only [Real.norm_eq_abs,abs_of_nonneg hx,Pi.add_apply] using hb)
  refine ⟨hxi,?_⟩
  have hm := integral_mono_ae hxi hupperi hbound
  simp only [Pi.add_apply] at hm
  have hspl := integral_add ((h0i.const_mul (Real.exp (-ν*H))).add
    (integrable_const ((1-g)*(1-Real.exp (-ν*H))))) hQi
  have hspl₀ := integral_add (h0i.const_mul (Real.exp (-ν*H)))
    (integrable_const ((1-g)*(1-Real.exp (-ν*H))))
  simp only [Pi.add_apply] at hspl hspl₀
  rw [hspl,hspl₀,integral_const_mul,
    integral_const,probReal_univ,one_smul,
    integral_finsetSum Finset.univ (fun i _ ↦ (hQ i).1)] at hm
  have hmean (i) : (∫ ω,Q i ω ∂μ)=Real.sqrt (loadNormSq (matrix i))*
      Real.sqrt ((1-Real.exp (-2*ν*H))/(Real.pi*ν)) :=
    (hQ i).2.trans (ConstantOU.reflection_mean_formula hν H.coe_nonneg _)
  have heq : (∑ i,∫ ω,ConstantOU.allowance hB (matrix i) (hmatrix i) rate H ω ∂μ)=
      ∑ i,Real.sqrt (loadNormSq (matrix i))*
        Real.sqrt ((1-Real.exp (-2*ν*H))/(Real.pi*ν)) :=
    Finset.sum_congr rfl (fun i _ ↦ hmean i)
  rw [heq] at hm
  exact hm

end
end MindFormal.A641Awareness

