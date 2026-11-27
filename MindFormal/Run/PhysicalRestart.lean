import MindFormal.Run.PhysicalNonexplosion
import MindFormal.Tools.IntegralRestart
set_option linter.style.header false

/-!
02.12: restriction and restart of actual physical fixed-history solutions.
Both II writers, all pool/residual terms and D4 are retained through the
assembled drift. All drivers here are continuous additive paths; stochastic
applications have constant amplitudes and the ordinary activity floor.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: extending a restricted continuous path outside its smaller
interval agrees with the old extension at every time within that prefix.
Only nonnegative horizons and the specified prefix endpoint are required. -/
theorem prefixPath_extend {H : ℝ} {E : Type*} [TopologicalSpace E]
    (hH : 0 ≤ H) (a : HorizonTime H) (x : C(HorizonTime H, E))
    (s : ℝ) (hs : s ∈ Icc 0 (a : ℝ)) :
    (prefixPath a x).IccExtend a.property.1 s = x.IccExtend hH s := by
  rw [show (prefixPath a x).IccExtend a.property.1 s = prefixPath a x ⟨s, hs⟩ from
    Set.IccExtend_val a.property.1 (prefixPath a x) ⟨s, hs⟩]
  rw [show x.IccExtend hH s = x ⟨s, hs.1, hs.2.trans a.property.2⟩ from
    Set.IccExtend_val hH x ⟨s, hs.1, hs.2.trans a.property.2⟩]
  rfl

/-- 02.12: every original physical fixed-history solution restricts to a
physical solution on each closed prefix, with the restricted same driver and
the same primitive data/input/mode/start. Finite coordinates and H>=0 suffice;
the solution's own forcing integrability is transported, not assumed anew. -/
theorem physicalSolution_prefix {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) (a : HorizonTime H) :
    PhysicalFixedSolution a.property.1 d u q start (prefixPath a w) (prefixPath a x) := by
  obtain ⟨hx0, hphys, hi, he⟩ := hx
  refine ⟨hx0, fun t ↦ hphys (prefixTime a t), ?_⟩
  let f := fun s ↦ assembledDrift d (u s) (q s) (x.IccExtend hH s)
  let g := fun s ↦ assembledDrift d (u s) (q s)
    ((prefixPath a x).IccExtend a.property.1 s)
  have hfg : EqOn f g (Icc 0 (a : ℝ)) := by
    intro s hs
    exact congrArg (assembledDrift d (u s) (q s)) (prefixPath_extend hH a x s hs).symm
  have hif := forcing_prefix_integrable hH a f hi
  have hig : IntervalIntegrable g volume 0 (a : ℝ) := hif.congr (by
    intro s hs
    rw [uIoc_of_le a.property.1] at hs
    exact hfg ⟨hs.1.le, hs.2⟩)
  refine ⟨hig, ?_⟩
  have hrestrict := reflectedForcing_prefix hH a mindFloor f hi start w
  rw [he] at hrestrict
  exact (reflectedForcing_congr_on a.property.1 mindFloor f g hif hig start
    (prefixPath a w) hfg).symm.trans hrestrict

/-- 02.12: fixed-history physical solutions on different horizons agree
under restriction. For finite coordinates, H>=0, nonnegative input bound U,
a in [0,H], physical primitive regularity,
nonnegative rates, measurable input bounded and nonnegative on [0,a],
measurable mode binary on [0,a],
physical start and continuous zero-start/zero-trace driver, any solution y on
the shorter horizon is exactly the restriction of any solution x on the larger
one. Horizon compatibility is concluded, not assumed; native coupling is separate. -/
theorem physicalSolution_horizon_compatible {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hrate : ∀ l, 0 ≤ d.rate l) {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (a : HorizonTime H) (u q : ℝ → C → ℝ) (hu : Measurable u) (hq : Measurable q)
    (hub : ∀ t ∈ Icc 0 (a : ℝ), ‖u t‖ ≤ U)
    (hun : ∀ t ∈ Icc 0 (a : ℝ), 0 ≤ u t)
    (hqb : ∀ t ∈ Icc 0 (a : ℝ), ∀ i, q t i ∈ ({0, 1} : Set ℝ))
    (start : MindState C n T Λ) (hs : PhysicalMindState start)
    (w x : C(HorizonTime H, MindState C n T Λ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0) (hwt : ∀ t i l, mindTrace (w t) i l = 0)
    (hx : PhysicalFixedSolution hH d u q start w x)
    (y : C(HorizonTime (a : ℝ), MindState C n T Λ))
    (hy : PhysicalFixedSolution a.property.1 d u q start (prefixPath a w) y) :
    y = prefixPath a x := by
  obtain ⟨z, _, hz⟩ := physicalDrift_nonexplosion d hd hrate a.property.1 hU
    u q hu hq hub hun hqb start hs (prefixPath a w) hw
    (fun t i l ↦ hwt (prefixTime a t) i l)
  exact (hz y hy).trans (hz _ (physicalSolution_prefix hH d u q start w x hx a)).symm

end
end MindFormal
