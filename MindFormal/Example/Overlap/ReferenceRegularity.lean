import MindFormal.Example.Overlap.HeldReference
import MindFormal.Tools.ReflectedLinear.Deterministic
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The constructed constant-input comparison is an ordinary differentiable
activity ODE. The physical floor does not add a spurious positive regulator. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open Filter
open scoped Topology

/-- This is the constructed comparison, not a prepared actual mind. -/
def constantReference (B : Bank) (u : Fin 18 → ℝ) : ActivityReference B (fun _ ↦ u) :=
  heldReference B (fun _ ↦ u) measurable_const

theorem reference_initial (B : Bank) (u : ℝ → Fin 18 → ℝ) (R : ActivityReference B u) :
    R.path ⟨0,by norm_num [H],by norm_num [H]⟩ = 0 := by
  have hH : 0 ≤ H := by norm_num [H]
  let f := fun s ↦ heldTarget B (u s) (R.path.IccExtend hH s)-R.path.IccExtend hH s
  rw [← R.equation]
  change reflectedForcing hH (fun _ ↦ true) f R.integrable 0 0 ⟨0,le_rfl,hH⟩ = 0
  unfold reflectedForcing
  rw [productReflection_initial hH (fun _ ↦ true) _ (by
    intro i _
    change 0 ≤ (0+(∫ s in (0 : ℝ)..(0 : ℝ), f s)+0) i
    simp)]
  change 0+(∫ s in (0 : ℝ)..(0 : ℝ), f s)+0 = 0
  simp

theorem reference_scalar_dynamics (B : Bank) (u : ℝ → Fin 18 → ℝ)
    (R : ActivityReference B u) (i : Fin 18) :
    ScalarDynamics (by norm_num [H]) (pathCoordinate R.path i) 0
      (fun s ↦ heldTarget B (u s) (R.path.IccExtend (by norm_num [H]) s) i-
        (pathCoordinate R.path i).IccExtend (by norm_num [H]) s) := by
  have hH : 0 ≤ H := by norm_num [H]
  let f := fun s ↦ heldTarget B (u s) (R.path.IccExtend hH s)-R.path.IccExtend hH s
  have hf : IntervalIntegrable f volume 0 H := R.integrable
  let F := pathCoordinate (forcingInput hH f hf 0 0) i
  let proj : (Fin 18 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hfi : IntervalIntegrable (fun s ↦ f s i) volume 0 H :=
    ⟨proj.integrable_comp hf.1,proj.integrable_comp hf.2⟩
  apply scalarDynamics_of_reflection hH (pathCoordinate R.path i) 0 F (fun s ↦ f s i) hfi le_rfl
  · intro t
    have hft := hf.mono_set (show uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H by
      rw [uIcc_of_le t.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
    have he := proj.intervalIntegral_comp_comm hft
    change (∫ s in (0 : ℝ)..(t : ℝ), f s i) = (∫ s in (0 : ℝ)..(t : ℝ), f s) i at he
    change 0+(∫ s in (0 : ℝ)..(t : ℝ), f s) i+0 = 0+_+(0-0)
    simpa only [zero_add,add_zero,sub_self] using he.symm
  · ext t
    have he := congrArg (fun p : C(HorizonTime H, Fin 18 → ℝ) ↦ p t i) R.equation
    change (floorReflection F) t = R.path t i at he
    exact he

theorem constant_reference_response (B : Bank) (u : Fin 18 → ℝ) (i : Fin 18) :
    ∀ t : HorizonTime H,
      (constantReference B u).path t i = ReflectedLinear.response
        (fun s ↦ heldTarget B u ((constantReference B u).path.IccExtend (by norm_num [H]) s) i) 0 t := by
  let R := constantReference B u
  let q := fun s ↦ heldTarget B u (R.path.IccExtend (by norm_num [H]) s) i
  have hq : Continuous q :=
    (continuous_apply i).comp ((held_target_continuous B).comp
      (continuous_const.prodMk (R.path.IccExtend (by norm_num [H])).continuous))
  have hq0 (s : ℝ) (_hs : s ∈ Icc 0 H) : 0 ≤ q s := le_max_right _ _
  have hh := ReflectedLinear.deterministic_identity (by norm_num [H]) hq hq0
    (pathCoordinate R.path i) (reference_scalar_dynamics B (fun _ ↦ u) R i)
  intro t
  have he := hh t
  have hz : (pathCoordinate R.path i) ⟨0,by norm_num [H],by norm_num [H]⟩ = 0 :=
    congrArg (fun z : Fin 18 → ℝ ↦ z i) (reference_initial B (fun _ ↦ u) R)
  rw [hz] at he
  exact he

theorem constant_reference_derivative (B : Bank) (u : Fin 18 → ℝ) (i : Fin 18)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    HasDerivWithinAt (fun s ↦ (constantReference B u).path.IccExtend (by norm_num [H]) s i)
      (heldTarget B u ((constantReference B u).path.IccExtend (by norm_num [H]) t) i-
        (constantReference B u).path.IccExtend (by norm_num [H]) t i) (Ici t) t := by
  have hH : 0 ≤ H := by norm_num [H]
  let R := constantReference B u
  let q := fun s ↦ heldTarget B u (R.path.IccExtend hH s) i
  have hq : Continuous q :=
    (continuous_apply i).comp ((held_target_continuous B).comp
      (continuous_const.prodMk (R.path.IccExtend hH).continuous))
  have he (s : ℝ) (hs : s ∈ Icc 0 H) :
      R.path.IccExtend hH s i = ReflectedLinear.response q 0 s := by
    let τ : HorizonTime H := ⟨s,hs⟩
    rw [show R.path.IccExtend hH s = R.path τ from Set.IccExtend_val hH R.path τ]
    exact constant_reference_response B u i τ
  have hd := (ReflectedLinear.response_derivative hq 0 t).hasDerivWithinAt (s := Ici t)
  have hd' : HasDerivWithinAt (fun s ↦ R.path.IccExtend hH s i)
      (q t-ReflectedLinear.response q 0 t) (Ici t) t := by
    refine hd.congr_of_eventuallyEq ?_ (he t ⟨ht.1,ht.2.le⟩)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds ht.2)] with s hst hsH
    exact he s ⟨ht.1.trans hst,hsH.le⟩
  rw [← he t ⟨ht.1,ht.2.le⟩] at hd'
  exact hd'

end
end MindFormal.OverlapSource
