import MindFormal.Run.A641Awareness.ReflectionAllowance
import MindFormal.Tools.A641Awareness.Tightness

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
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- Uniform tightness of the actual integer-time activities. The complete
target and physical floor are retained. The entering state is finite and
measurable; no extra entering first or second moment is assumed. -/
theorem native_total_tight (a : A)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (matrix : Fin (N a) → J → ℝ) (hmatrix : ∀ i,0 < loadNormSq (matrix i))
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=matrix i j) :
    ∀ ε : ℝ,0 < ε → ∃ R : ℝ,0 ≤ R ∧ ∀ k : ℕ,
      μ.real {ω | R < ∑ i,mindActivity (E.observed.path a k ω) i} ≤ ε := by
  let ν := (E.observed.member a).activity.ν
  let K := 1-(E.observed.member a).activity.g
  let rate : ℝ≥0 := ⟨ν,(E.observed.member a).activity.ν_pos.le⟩
  let Q (k : ℕ) (ω : Ω) := ∑ i,ConstantOU.allowance hB (matrix i) (hmatrix i) rate k ω
  let C : ℝ := ∑ i,Real.sqrt (loadNormSq (matrix i))*Real.sqrt (1/(Real.pi*ν))
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  have hK : 0 ≤ K := sub_nonneg.mpr (E.observed.member a).activity.g_lt_one.le
  have hQi (k : ℕ) : Integrable (Q k) μ :=
    integrable_finsetSum Finset.univ (fun i _ ↦ (ConstantOU.mean hB (matrix i)
      (hmatrix i) rate hν k).1)
  have hQ0 (k : ℕ) : 0 ≤ᵐ[μ] Q k := Filter.Eventually.of_forall fun ω ↦
    Finset.sum_nonneg fun i _ ↦ ConstantOU.nonnegative hB (matrix i) (hmatrix i) rate k ω
  have hQmean (k : ℕ) : (∫ ω,Q k ω ∂μ) ≤ C := by
    rw [show (∫ ω,Q k ω ∂μ)=∑ i,∫ ω,ConstantOU.allowance hB (matrix i) (hmatrix i) rate k ω ∂μ
      from integral_finsetSum Finset.univ (fun i _ ↦
        (ConstantOU.mean hB (matrix i) (hmatrix i) rate hν k).1)]
    apply Finset.sum_le_sum
    intro i _
    rw [(ConstantOU.mean hB (matrix i) (hmatrix i) rate hν k).2]
    change ReflectedOU.chi ν (Real.sqrt (loadNormSq (matrix i))) (k:ℝ)*
      Real.sqrt (2/Real.pi) ≤ _
    rw [ConstantOU.reflection_mean_formula hν (Nat.cast_nonneg k)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ Real.pi*ν)
    linarith [Real.exp_pos (-2*ν*k)]
  have hbound (k : ℕ) : ∀ᵐ ω ∂μ,
      (∑ i,mindActivity (E.observed.path a k ω) i) ≤
        (∑ i,mindActivity (E.observed.path a 0 ω) i)+(N a:ℝ)*K+Q k ω := by
    filter_upwards [native_reflection_bound E a k floor uncapped matrix hmatrix hloading,
      E.observed.physical] with ω hb hp
    have hi (i : Fin (N a)) : mindActivity (E.observed.path a k ω) i ≤
        mindActivity (E.observed.path a 0 ω) i+K+
          ConstantOU.allowance hB (matrix i) (hmatrix i) rate k ω := by
      let T : ℝ → ℝ := fun s ↦ target E.observed a s.toNNReal ω i
      have hm := expConv_mono hν (by positivity : (0:ℝ) ≤ k)
        (le_refl (mindActivity (E.observed.path a 0 ω) i)) (hb i).1
        (intervalIntegrable_const (c:=K)) (fun s _ ↦
          (assembledTarget_bounds (E.observed.member a).drift
            (E.observed.input s.toNNReal ω a) (E.observed.rawMode s.toNNReal ω a)
            (E.observed.path a s.toNNReal ω) i).2.le)
      have he : expConv ν (mindActivity (E.observed.path a 0 ω) i) (fun _ ↦ K) k=
          Real.exp (-ν*k)*mindActivity (E.observed.path a 0 ω) i+
            K*(1-Real.exp (-ν*k)) := by
        rw [expConv_eq,intervalIntegral.integral_mul_const,← mul_assoc,expKernel_integral hν]
        ring
      rw [he] at hm
      have h01 : Real.exp (-ν*k) ≤ 1 := Real.exp_le_one_iff.mpr
        (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
      have hx0 := (hp a 0).1 i
      have hex := Real.exp_pos (-ν*k)
      have hc : expConv ν (mindActivity (E.observed.path a 0 ω) i) T k ≤
          mindActivity (E.observed.path a 0 ω) i+K := by
        nlinarith [mul_nonneg hK hex.le,mul_nonneg hx0 (sub_nonneg.mpr h01)]
      have hbi := (hb i).2
      change mindActivity (E.observed.path a k ω) i ≤
        expConv ν (mindActivity (E.observed.path a 0 ω) i) T (k:ℝ)+
          ConstantOU.allowance hB (matrix i) (hmatrix i) rate k ω at hbi
      linarith
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hi i)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Q] using hs
  apply uniform_tight_of_allowance
    (fun k ω ↦ ∑ i,mindActivity (E.observed.path a k ω) i) Q
    (fun ω ↦ ∑ i,mindActivity (E.observed.path a 0 ω) i)
    (Finset.measurable_sum Finset.univ fun i _ ↦
      ((activity_adapted E.observed a i 0).mono (ℱ.le 0)).measurable)
    ((N a:ℝ)*K) C (Finset.sum_nonneg fun _ _ ↦ by positivity) hQi hQ0 hQmean hbound

end
end MindFormal.A641Awareness
