import MindFormal.Run.A617Settling.UniformPhysicalBounds
import MindFormal.Equations.BoxCoefficients
import MindFormal.Tools.A617Settling.ReflectedStability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Stability of existing physical responses in the integrated input and
pulse discrepancy. The native switch times may differ. Every original
writer and the zero-floor reflection remain in the equation. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem physical_fixed_stability {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    {H U R : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (u q u₀ q₀ : ℝ → C → ℝ) (s z : MindState C n T Λ)
    (w v x y : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q s w x)
    (hy : PhysicalFixedSolution hH d u₀ q₀ z v y)
    (hu : ∀ t : HorizonTime H, ‖u t‖ ≤ U)
    (hu₀ : ∀ t : HorizonTime H, ‖u₀ t‖ ≤ U)
    (hun : ∀ t : HorizonTime H, 0 ≤ u t)
    (hu₀n : ∀ t : HorizonTime H, 0 ≤ u₀ t)
    (hq : ∀ (t : HorizonTime H) i, q t i ∈ ({0,1} : Set ℝ))
    (hq₀ : ∀ (t : HorizonTime H) i, q₀ t i ∈ ({0,1} : Set ℝ))
    (hr : ∀ t : HorizonTime H, ‖x t‖ ≤ R)
    (hr₀ : ∀ t : HorizonTime H, ‖y t‖ ≤ R)
    (hi : IntervalIntegrable (fun t ↦ ‖u t-u₀ t‖+‖q t-q₀ t‖) volume 0 H) :
    ∀ t : HorizonTime H, ‖x t-y t‖ ≤
      2*(‖s-z‖+‖w-v‖+fullBoxLipschitz d hd U R *
        ∫ r in (0 : ℝ)..H, (‖u r-u₀ r‖+‖q r-q₀ r‖)) *
          Real.exp (2 * fullBoxLipschitz d hd U R * H) := by
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (u₀ t) (q₀ t) (y.IccExtend hH t)
  let B := fun t ↦ ‖u t-u₀ t‖+‖q t-q₀ t‖
  let E := fun t ↦ ‖x.IccExtend hH t-y.IccExtend hH t‖
  let K : ℝ := fullBoxLipschitz d hd U R
  have hK : 0 ≤ K := (fullBoxLipschitz d hd U R).coe_nonneg
  have hf : IntervalIntegrable f volume 0 H := hx.2.2.choose
  have hg : IntervalIntegrable g volume 0 H := hy.2.2.choose
  have hEc : Continuous E :=
    ((x.IccExtend hH).continuous.sub (y.IccExtend hH).continuous).norm
  have hBn t : 0 ≤ B t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD : 0 ≤ K * ∫ r in (0 : ℝ)..H, B r :=
    mul_nonneg hK (intervalIntegral.integral_nonneg hH (fun t _ ↦ hBn t))
  apply reflectedForcing_stability hH mindFloor f g hf hg s z w v x y
    hx.2.2.choose_spec hy.2.2.choose_spec hK hD
  intro t
  have hsub : Set.uIcc (0 : ℝ) (t : ℝ) ⊆ Set.uIcc 0 H := by
    rw [uIcc_of_le t.property.1,uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hft := hf.mono_set hsub
  have hgt := hg.mono_set hsub
  have hBt := hi.mono_set hsub
  have hEt : IntervalIntegrable E volume 0 (t : ℝ) := hEc.intervalIntegrable _ _
  have hp (r : ℝ) (hr' : r ∈ Icc (0 : ℝ) (t : ℝ)) :
      ‖f r-g r‖ ≤ K*(B r+E r) := by
    let a : HorizonTime H := ⟨r,hr'.1,hr'.2.trans t.property.2⟩
    have hqn (q' : C → ℝ) (hb : ∀ i, q' i ∈ ({0,1} : Set ℝ)) : ‖q'‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      rcases hb i with hi | hi
      · rw [hi]; norm_num
      · simp only [mem_singleton_iff] at hi
        rw [hi]; norm_num
    have he := physicalDrift_box_difference d hd hU hR
      (u a) (q a) (u₀ a) (q₀ a) (x a) (y a)
      (hu a) (hqn _ (hq a)) (hr a) (hu₀ a) (hqn _ (hq₀ a)) (hr₀ a)
      (hun a) (hu₀n a) (hq a) (hq₀ a) (hx.2.1 a).2 (hy.2.1 a).2
    dsimp only [f,g,E,B,K]
    change ‖assembledDrift d (u r) (q r) (Set.IccExtend hH x r)-
      assembledDrift d (u₀ r) (q₀ r) (Set.IccExtend hH y r)‖ ≤
        fullBoxLipschitz d hd U R * (‖u r-u₀ r‖+‖q r-q₀ r‖+
          ‖Set.IccExtend hH x r-Set.IccExtend hH y r‖)
    rw [Set.IccExtend_val hH x a,Set.IccExtend_val hH y a]
    exact he
  have hIB : (∫ r in (0 : ℝ)..(t : ℝ), B r) ≤ ∫ r in (0 : ℝ)..H, B r := by
    apply intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      ?_ hi
    exact Filter.Eventually.of_forall (fun r ↦ hBn r)
  calc
    _ = ‖∫ r in (0 : ℝ)..(t : ℝ), (f r-g r)‖ := by
      rw [intervalIntegral.integral_sub hft hgt]
    _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), ‖f r-g r‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ r in (0 : ℝ)..(t : ℝ), K*(B r+E r) :=
      intervalIntegral.integral_mono_on t.property.1 (hft.sub hgt).norm
        ((hBt.add hEt).const_mul K) hp
    _ = K*(∫ r in (0 : ℝ)..(t : ℝ), B r)+
        K*∫ r in (0 : ℝ)..(t : ℝ), E r := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hBt hEt,mul_add]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hIB hK) le_rfl

end
end MindFormal.A617Settling
