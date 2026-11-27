import MindFormal.Run.A641Awareness.Activity
import MindFormal.Run.A641Awareness.ConstantInnovation
import MindFormal.Tools.A641Awareness.ReflectionAllowance
import MindFormal.Tools.A641Awareness.ConstantOU

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped BigOperators NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem activity_constant_innovation (a : A) (H : ℝ≥0) (i : Fin (N a))
    (matrix : Fin (N a) → J → ℝ)
    (hloading : ∀ t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=matrix i j) :
    ∀ᵐ ω ∂μ,∀ t≤H,CompleteProjection.coordinateInnovation E a (.inr (.inl i)) t ω=
      ∑ j,matrix i j*(B j t ω-B j 0 ω) := by
  classical
  have hh := windows_constant
    (CompleteProjection.window E a (coordinateWeight (.inr (.inl i))) H)
    (CompleteProjection.window_covers E a (coordinateWeight (.inr (.inl i))) H)
    (matrix i) (by intro z j;rw [coordinate_loading];exact hloading z.1 z.2 j)
  simpa only [coordinate_innovation] using hh

/-- A deterministic allowance comparison for every activity in the actual
complete continuation, driven by its original correlated constant matrix.
Each zero-start OU has its computed first moment; no innovation independence
from the target, gain, focus, or received stream is used. -/
theorem native_reflection_bound (a : A) (H : ℝ≥0)
    (floor : ∀ i,(E.normal.range a).lower (.inr (.inl i))=some 0)
    (uncapped : ∀ i,(E.normal.range a).upper (.inr (.inl i))=none)
    (matrix : Fin (N a) → J → ℝ) (hmatrix : ∀ i,0<loadNormSq (matrix i))
    (hloading : ∀ i t ω j,(E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
        (.inr (.inl i)) j=matrix i j) :
    ∀ᵐ ω ∂μ,∀ i,
      IntervalIntegrable (fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i) volume 0 H ∧
      mindActivity (E.observed.path a H ω) i≤
        expConv (E.observed.member a).activity.ν
          (mindActivity (E.observed.path a 0 ω) i)
          (fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i) H+
        ConstantOU.allowance hB (matrix i) (hmatrix i)
          ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩ H ω := by
  have hn := ae_all_iff.mpr fun i ↦ native_activity E a H i (floor i) (uncapped i)
  have hc := ae_all_iff.mpr fun i ↦ activity_constant_innovation E a H i matrix (hloading i)
  have hb := ae_all_iff.mpr fun i ↦ ConstantOU.driver_original hB (matrix i) (hmatrix i) H
  filter_upwards [hn,hc,hb] with ω hn hc hb i
  obtain ⟨x,w,f,hx,hw,hf,hd,_⟩ := hn i
  let T : ℝ → ℝ := fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i
  have he (s : HorizonTime H) : f s=(E.observed.member a).activity.ν*(T s-x s) := by
    have hs : (s:ℝ).toNNReal=(⟨s,s.property.1⟩:ℝ≥0) := by
      ext;exact Real.coe_toNNReal _ s.property.1
    simpa only [T,hs] using hf s
  have hT := scalar_target_integrable H.coe_nonneg x w T f hd
    (E.observed.member a).activity.ν_pos.ne' he
  have hT0 (s : ℝ) (_hs : s∈Icc (0:ℝ) H) : 0≤T s := le_max_right _ _
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν,(E.observed.member a).activity.ν_pos.le⟩
  have hν : 0<ν := (E.observed.member a).activity.ν_pos
  have hh := scalar_reflection_allowance H.coe_nonneg ν hν x w T f hd he hT hT0
    ⟨H,H.coe_nonneg,le_rfl⟩
  have hw' : w=ReflectedOU.loadedPath (Real.sqrt (loadNormSq (matrix i)))
      (ConstantOU.continuous_version hB (matrix i) (hmatrix i)) H ω := by
    ext s
    exact (hw s).trans ((hc i ⟨s,s.property.1⟩ s.property.2).trans (hb i s).symm)
  rw [hw',hx,hx] at hh
  exact ⟨hT,hh⟩

end
end MindFormal.A641Awareness

