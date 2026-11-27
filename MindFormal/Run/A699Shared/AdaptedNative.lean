import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Tools.A699Shared.ContinuousVersion
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Glue the original stopped stochastic integrals on a measurable first
covering window. Coverage is supplied by the complete native equations.
The resulting continuous random path is the actual innovation, including
arbitrary adapted loading; no Brownian marginal law is assumed. -/
theorem exists_nativeDriver (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    ∃ w : Ω → C(HorizonTime (H : ℝ), ℝ), Measurable w ∧
      ∀ᵐ ω ∂μ, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
        ∀ t, w ω t = innovation E k a c ω t := by
  classical
  have hv (k : ℕ) : ∃ w : Ω → C(HorizonTime (H : ℝ), ℝ), Measurable w ∧
      ∀ᵐ ω ∂μ, ∀ t, w ω t = innovation E k a c ω t := by
    apply continuous_path_version (fun (t : HorizonTime (H : ℝ)) ω ↦ innovation E k a c ω t)
    · intro t
      exact ((rowCont_adapted hB k ((E.equations.window k).rows a c)
        t.val.toNNReal).mono (ℱ.le t.val.toNNReal)).measurable
    · filter_upwards [innovation_continuous E] with ω hω
      exact (hω k a c).comp continuous_subtype_val
  choose w hm he using hv
  let p (ω : Ω) (k : ℕ) := H ≤ (E.equations.window k).time ω ∨
    ¬ ∃ n : ℕ, H ≤ (E.equations.window n).time ω
  have hp (ω) : ∃ k, p ω k := by
    by_cases h : ∃ k, H ≤ (E.equations.window k).time ω
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩
  have ht (k : ℕ) : MeasurableSet {ω | H ≤ (E.equations.window k).time ω} := by
    have hmτ : Measurable (E.equations.window k).time := by
      simpa only [WithTop.untopD_coe] using
        (E.equations.window k).stopping.measurable'.untopD 0
    exact measurableSet_le measurable_const hmτ
  have hpm (k : ℕ) : MeasurableSet {ω | p ω k} := by
    convert (ht k).union (MeasurableSet.iUnion ht).compl using 1
    ext ω
    simp only [p, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ω ↦ w (Nat.find (hp ω)) ω, Measurable.find hm hpm hp, ?_⟩
  filter_upwards [ae_all_iff.mpr he, E.equations.coverage] with ω hw hcov
  refine ⟨Nat.find (hp ω), ?_, hw _⟩
  exact (Nat.find_spec (hp ω)).resolve_right (not_not.mpr (hcov H))

/-- Measurable compact-horizon realization of the original native row.
All full-state dependence stays in the supplied experiment. -/
def nativeDriver (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    Ω → C(HorizonTime (H : ℝ), ℝ) := (exists_nativeDriver E a c H).choose

theorem nativeDriver_measurable (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    Measurable (nativeDriver E a c H) := (exists_nativeDriver E a c H).choose_spec.1

theorem nativeDriver_original (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, H ≤ (E.equations.window k).time ω ∧
      ∀ t, nativeDriver E a c H ω t = innovation E k a c ω t :=
  (exists_nativeDriver E a c H).choose_spec.2

/-- The primitive reflected scalar equation driven by that exact original
adapted innovation. Consumers may compare deterministic targets without
assuming a Gaussian law, constant loading, or bounded physical state. -/
theorem native_adapted_activity_dynamics (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (nativeActivityPath E a i H ω)
      (nativeDriver E a (.inr (.inl i)) H ω)
      (fun s ↦ (E.observed.member a).activity.ν *
        (target E.observed a s.toNNReal ω i -
          (nativeActivityPath E a i H ω).IccExtend H.coe_nonneg s)) := by
  filter_upwards [nativeDriver_original E a (.inr (.inl i)) H,
    native_scalar_dynamics E] with ω ⟨k, hk, hw⟩ hd
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have heq : w = nativeDriver E a (.inr (.inl i)) H ω := by
    ext t
    exact (he t).trans (hw t).symm
  rwa [heq] at hx

end
end MindFormal.A699Shared
