import MindFormal.Run.PhysicalShift
import MindFormal.Run.LearningCorridor

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The input value at the single starting instant does not change the
integrated physical equation. Useful for adjoining a pulse to a blank read. -/
theorem fixed_solution_congr_Ioc {H : ℝ} {hH : 0 ≤ H}
    {d : MindDriftData (Fin N) n T Λ} {u q u' q' : ℝ → Fin N → ℝ}
    {a : MindState (Fin N) n T Λ}
    {w x : C(HorizonTime H, MindState (Fin N) n T Λ)}
    (hx : PhysicalFixedSolution hH d u q a w x)
    (hu : EqOn u u' (Ioc 0 H)) (hq : EqOn q q' (Ioc 0 H)) :
    PhysicalFixedSolution hH d u' q' a w x := by
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)
  have he : EqOn f g (Ioc 0 H) := fun t ht ↦ by
    dsimp [f, g]
    rw [hu ht, hq ht]
  obtain ⟨hi, heq⟩ := hx.2.2
  have hj : IntervalIntegrable g volume 0 H := hi.congr (by
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact he ht)
  have hfg : reflectedForcing hH mindFloor f hi a w =
      reflectedForcing hH mindFloor g hj a w := by
    apply congrArg (productReflection mindFloor)
    apply ContinuousMap.ext
    intro t
    change a + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t =
      a + (∫ s in (0 : ℝ)..(t : ℝ), g s) + w t
    congr 2
    apply intervalIntegral.integral_congr_Ioo_of_le t.2.1
    intro s hs
    exact he ⟨hs.1, hs.2.le.trans t.2.2⟩
  exact ⟨hx.1, hx.2.1, hj, hfg.symm.trans heq⟩

/-- Input identification on the tested interval preserves the full
physical equation. This changes no clock, driver, state or floor term. -/
theorem fixed_solution_congr_on {H : ℝ} {hH : 0 ≤ H}
    {d : MindDriftData (Fin N) n T Λ} {u q u' q' : ℝ → Fin N → ℝ}
    {a : MindState (Fin N) n T Λ}
    {w x : C(HorizonTime H, MindState (Fin N) n T Λ)}
    (hx : PhysicalFixedSolution hH d u q a w x)
    (hu : EqOn u u' (Icc 0 H)) (hq : EqOn q q' (Icc 0 H)) :
    PhysicalFixedSolution hH d u' q' a w x := by
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)
  have he : EqOn f g (Icc 0 H) := fun t ht ↦ by
    dsimp [f, g]
    rw [hu ht, hq ht]
  obtain ⟨hi, heq⟩ := hx.2.2
  have hj : IntervalIntegrable g volume 0 H := hi.congr (by
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact he ⟨ht.1.le, ht.2⟩)
  exact ⟨hx.1, hx.2.1, hj,
    (reflectedForcing_congr_on hH mindFloor f g hi hj a w he).symm.trans heq⟩

/-- Full physical continuation comparison. Both paths solve their stated
equations with the original activity floor. A comparison that freezes learning
must pay its complete drift discrepancy through `defect`; all actual writers,
trace coordinates, carried state and original driver increments remain.
`PhysicalFixedSolution.shift` supplies the actual continuation equation. -/
theorem continuation_corridor {H : ℝ} (hH : 0 ≤ H)
    (d d₀ : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (a b : MindState (Fin N) n T Λ)
    (w x y : C(HorizonTime H, MindState (Fin N) n T Λ))
    (hx : PhysicalFixedSolution hH d u q a w x)
    (hy : PhysicalFixedSolution hH d₀ u q b 0 y)
    (K : ℝ≥0) {B R dstart dnoise Δ : ℝ} (hR : 0 ≤ R)
    (hds : 0 ≤ dstart) (hdn : 0 ≤ dnoise) (hΔ : 0 ≤ Δ)
    (hlip : ∀ t : HorizonTime H, LipschitzOnWith K
      (assembledDrift d (u t) (q t))
      {s | ‖s‖ ≤ B + R ∧ ∀ i, 0 ≤ mindTrace s i})
    (hyB : ∀ t, ‖y t‖ ≤ B)
    (hstart : ‖a - b‖ ≤ dstart) (hnoise : ∀ t, ‖w t‖ ≤ dnoise)
    (defect : ℝ → ℝ) (hdi : IntervalIntegrable defect volume 0 H)
    (hdefect : ∀ t : HorizonTime H,
      ‖assembledDrift d (u t) (q t) (y t) -
        assembledDrift d₀ (u t) (q t) (y t)‖ ≤ defect t)
    (hbill : ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ), defect s) ≤ Δ)
    (hclose : 2 * (dstart + dnoise + Δ) *
      Real.exp (2 * (K : ℝ) * H) < R) :
    ∀ t, ‖x t - y t‖ ≤ 2 * (dstart + dnoise + Δ) *
      Real.exp (2 * (K : ℝ) * H) ∧
      ‖x t - y t‖ < R := by
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  let f := fun s ↦ assembledDrift d (u s) (q s) (x.IccExtend hH s)
  let g := fun s ↦ assembledDrift d₀ (u s) (q s) (y.IccExtend hH s)
  obtain ⟨hxi, hxeq⟩ := hx.2.2
  obtain ⟨hyi, hyeq⟩ := hy.2.2
  have hlocal (t : HorizonTime H) (hxy : ‖x t - y t‖ ≤ R) :
      ‖f t - g t‖ ≤ K * ‖x t - y t‖ + defect t := by
    have hxb : ‖x t‖ ≤ B + R := by
      have hh := norm_le_norm_sub_add (x t) (y t)
      linarith [hyB t]
    have hyb : ‖y t‖ ≤ B + R := (hyB t).trans (le_add_of_nonneg_right hR)
    have h := (hlip t).dist_le_mul (x t) ⟨hxb, (hx.2.1 t).2⟩
      (y t) ⟨hyb, (hy.2.1 t).2⟩
    simp only [dist_eq_norm] at h
    dsimp only [f, g]
    rw [show x.IccExtend hH t = x t from Set.IccExtend_val hH x t,
      show y.IccExtend hH t = y t from Set.IccExtend_val hH y t]
    have htri := dist_triangle (assembledDrift d (u t) (q t) (x t))
      (assembledDrift d (u t) (q t) (y t))
      (assembledDrift d₀ (u t) (q t) (y t))
    simp only [dist_eq_norm] at htri
    exact htri.trans (add_le_add h (hdefect t))
  have hzero : ‖x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩‖ < R := by
    rw [hx.1, hy.1]
    have he : 1 ≤ Real.exp (2 * K * H) := Real.one_le_exp (by positivity)
    have hp := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (dstart + dnoise + Δ))
    exact hstart.trans_lt (by
      change 2 * (dstart + dnoise + Δ) * Real.exp (2 * K * H) < R at hclose
      nlinarith)
  exact reflectedForcing_corridor_closed hH mindFloor f g hxi hyi a b w 0 x y
    hxeq hyeq hds hdn hK hΔ hstart
    (by intro _ _ t _; simpa using hnoise t) defect hdi hbill hlocal hzero hclose

end
end MindFormal.AstraCarried
