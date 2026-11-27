import MindFormal.Example.Coholding.Primitives
import MindFormal.Tools.A595Carried.CarriedRows
import MindFormal.Tools.A595Carried.CarriedTrace

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample
open scoped NNReal BigOperators

structure ControlledBank {N : ℕ} (P : Parameters) (H : ℝ≥0)
    (S : PhysicalState N 1 Unit Unit) (x u : ℝ → Fin N → ℝ) where
  state : ℝ → State N
  continuous : Continuous state
  initial : state 0=S.val
  physical : ∀ t ∈ Icc (0 : ℝ) H,PhysicalMindState (state t)
  activity : ∀ t i,mindActivity (state t) i=x t i
  trace : ∀ t i,mindTrace (state t) i ()=
    expConv (P.rate : ℝ) (mindTrace S.val i ()) (fun s ↦ x s i) t
  value : ∀ t i b a,mindValue (state t) i b a=0
  relation : ∀ t : HorizonTime H,∀ i j,mindRelation (state t) i j=mindRelation S.val i j+
    ∫ s in (0 : ℝ)..(t : ℝ),
      rowField (P.m : ℝ) (9/10) (x s) (fun k ↦ mindTrace (state s) k ())
        (u s) i (mindRelation (state s) i) j
  ac : ∀ c,AbsolutelyContinuousOnInterval (fun t ↦ state t c) 0 (H : ℝ)

/-- The complete controlled preparation is integrated from its own entering
state. Only activities are prescribed. D4 and all full II rows are solved;
zero III is verified in the subsequent native adapter at zero deliveries. -/
theorem controlled_bank {N : ℕ} (P : Parameters) (H : ℝ≥0)
    (S : PhysicalState N 1 Unit Unit) (x u : ℝ → Fin N → ℝ)
    (hx : Continuous x) (hu : Continuous u)
    (hac : ∀ i,AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 (H : ℝ))
    (hx₀ : ∀ i,x 0 i=mindActivity S.val i)
    (hxbox : ∀ t ∈ Icc (0 : ℝ) H,∀ i,0 ≤ x t i ∧ x t i ≤ 1)
    (hv₀ : ∀ i b a,mindValue S.val i b a=0) :
    Nonempty (ControlledBank P H S x u) := by
  let r := fun t i ↦ expConv (P.rate : ℝ) (mindTrace S.val i ()) (fun s ↦ x s i) t
  have hr : Continuous r := continuous_pi fun i ↦
    filtered_continuous ((continuous_apply i).comp hx) _ _
  obtain ⟨W,hW,hacW,_⟩ := carried_rows H.coe_nonneg (P.m : ℝ) (9/10) x r u hx hr hu
    (mindRelation S.val)
  let R : ℝ → State N := fun t c ↦ match c with
    | .inl (i,j) => (W i).IccExtend H.coe_nonneg t j
    | .inr (.inl i) => x t i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => r t i
  have hR : Continuous R := by
    apply continuous_pi
    intro c
    rcases c with ⟨i,j⟩ | (i | (iba | ⟨i,l⟩))
    · exact (continuous_apply j).comp ((W i).IccExtend H.coe_nonneg).continuous
    · exact (continuous_apply i).comp hx
    · exact continuous_const
    · exact (continuous_apply i).comp hr
  have hi : R 0=S.val := by
    funext c
    rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
    · have hh := congrFun (hW i ⟨0,le_rfl,H.coe_nonneg⟩) j
      exact (congrFun (Set.IccExtend_val H.coe_nonneg (W i) ⟨0,le_rfl,H.coe_nonneg⟩) j).trans
        (by simpa only [intervalIntegral.integral_same,add_zero,mindRelation] using hh)
    · exact hx₀ i
    · exact (hv₀ i b a).symm
    · cases l
      exact expConv_zero _ _ _
  refine ⟨⟨R,hR,hi,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ _ _ ↦ rfl,?_,?_⟩⟩
  · intro t ht
    refine ⟨fun i ↦ (hxbox t ht i).1,fun i l ↦ ?_⟩
    change 0 ≤ r t i
    exact (expConv_bounds (by exact_mod_cast P.rate_pos) ht.1 (S.property.2 i ())
      (((continuous_apply i).comp hx).intervalIntegrable 0 t)
      (fun s hs ↦ (hxbox s ⟨hs.1,hs.2.trans ht.2⟩ i).1)
      (fun s hs ↦ (hxbox s ⟨hs.1,hs.2.trans ht.2⟩ i).2)).1
  · intro t i j
    have hh := congrFun (hW i t) j
    have hg : Continuous (fun s ↦ rowField (P.m : ℝ) (9/10) (x s) (r s) (u s) i
        ((W i).IccExtend H.coe_nonneg s)) := by
      unfold rowField
      fun_prop
    have hc := (ContinuousLinearMap.proj j : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm (μ := volume)
      (hg.intervalIntegrable 0 t)
    change (∫ s in (0 : ℝ)..(t : ℝ),
      rowField (P.m : ℝ) (9/10) (x s) (r s) (u s) i ((W i).IccExtend H.coe_nonneg s) j)=
      (∫ s in (0 : ℝ)..(t : ℝ),
        rowField (P.m : ℝ) (9/10) (x s) (r s) (u s) i ((W i).IccExtend H.coe_nonneg s)) j at hc
    simp only [Pi.add_apply] at hh
    rw [← hc] at hh
    change (W i).IccExtend H.coe_nonneg t j=mindRelation S.val i j+
      ∫ s in (0 : ℝ)..(t : ℝ),
        rowField (P.m : ℝ) (9/10) (x s) (r s) (u s) i ((W i).IccExtend H.coe_nonneg s) j
    rw [show (W i).IccExtend H.coe_nonneg t=W i t from Set.IccExtend_val H.coe_nonneg (W i) t]
    exact hh
  · intro c
    rcases c with ⟨i,j⟩ | (i | (iba | ⟨i,l⟩))
    · exact hacW i j
    · exact hac i
    · exact ac_const_of 0
    · exact (expConv_integral H.coe_nonneg
        (((continuous_apply i).comp hx).intervalIntegrable 0 (H : ℝ))).1

end
end MindFormal.A595Carried.CT1
