import MindFormal.Equations.PhysicalCoefficientRegularity
import MindFormal.Run.TraceSolution
set_option linter.style.header false

/-!
02.12: physical-domain, constant-amplitude fixed-history no explosion.
The real-coordinate primitive extensions are constructed and verified, then
removed along the solution using activity and D4 invariance. No regularity
at negative physical arguments or nonbinary modes is assumed.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.12, constant-amplitude forcing agreement. For finite coordinates,
H>=0, two interval-integrable vector forcings agreeing on [0,H], any floor
mask/start and continuous driver, their reflected integrated paths agree.
Values outside the horizon need not agree or satisfy any growth condition. -/
theorem reflectedForcing_congr_on {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) (he : EqOn f g (Icc 0 H)) :
    reflectedForcing hH reflect f hf start w = reflectedForcing hH reflect g hg start w := by
  apply congrArg (productReflection reflect)
  apply ContinuousMap.ext
  intro t
  change start + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t =
    start + (∫ s in (0 : ℝ)..(t : ℝ), g s) + w t
  have hint : (∫ s in (0 : ℝ)..(t : ℝ), f s) = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact he ⟨hs.1,hs.2.trans t.property.2⟩
  rw [hint]

/-- 02.12: a physical fixed-history solution of the original I--III/D4
coefficient equation. Integrability is included as an output certificate,
not an extra assumption on the primitive function outside its physical domain. -/
def PhysicalFixedSolution {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ)) : Prop :=
  x ⟨0, le_rfl, hH⟩ = start ∧ (∀ t, PhysicalMindState (x t)) ∧
    ∃ hi : IntervalIntegrable
      (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) volume 0 H,
      reflectedForcing hH mindFloor _ hi start w = x

/-- 02.12, constant-amplitude physical no explosion and uniqueness. For
finite indices, PhysicalCoefficientRegularity on the paper's actual primitive
domains, nonnegative trace rates, H>=0, nonnegative bounded measurable input,
binary measurable attention, a physical start and continuous zero-start
additive driver with zero trace loading, the original complete I--III/D4
ordinary-floor equation has a unique continuous physical solution on all
[0,H]. Extended primitives, local regularity, staged bounds, cutoff removal
and trace invariance are proved upstream and used here. No solution, bound,
extension existence, outside-domain regularity or global assembled growth is
assumed. Native records, world/history gluing and B3 remain separate. -/
theorem physicalDrift_nonexplosion {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hrate : ∀ l, 0 ≤ d.rate l) {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (u q : ℝ → C → ℝ) (hu : Measurable u) (hq : Measurable q)
    (hub : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ U) (hun : ∀ t ∈ Icc 0 H, 0 ≤ u t)
    (hqb : ∀ t ∈ Icc 0 H, ∀ i, q t i ∈ ({0,1} : Set ℝ))
    (start : MindState C n T Λ) (hs : PhysicalMindState start)
    (w : C(HorizonTime H, MindState C n T Λ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0) (hwt : ∀ t i l, mindTrace (w t) i l = 0) :
    ∃! x : C(HorizonTime H, MindState C n T Λ), PhysicalFixedSolution hH d u q start w x := by
  have hd' := extendMindData_regular d hd
  have hqnorm : ∀ t ∈ Icc 0 H, ‖q t‖ ≤ 1 := by
    intro t ht
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have h := hqb t ht i
    rcases h with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]; norm_num
  let b := fun t s ↦ assembledDrift (extendMindData d) (u t) (q t) s
  let hb := assembledDrift_localDriftOn (extendMindData d) hd' hU u q hu hq hub hqnorm
  let hi := localDrift_integrable hH hb
  obtain ⟨x,hx,huniq⟩ := assembledDrift_nonexplosion (extendMindData d) hd'
    hH hU u q hu hq hub hqnorm start w
  have hs' : ∀ j, mindFloor j = true → 0 ≤ start j := by
    intro j hj
    rcases j with ij | (i | (iba | il))
    · simp [mindFloor] at hj
    · exact hs.1 i
    · simp [mindFloor] at hj
    · simp [mindFloor] at hj
  have hinit := timeReflectedODE_initial_nonnegative hH mindFloor b hi start w x hw hs' hx
  have htrace := assembledSolution_trace_properties (extendMindData d) hH u q start w x
    (hi x) hx hwt hrate hs.2
  have hphys : ∀ t, PhysicalMindState (x t) := fun t ↦
    ⟨fun i ↦ hinit.2 t (.inr (.inl i)) rfl,fun i l ↦ (htrace t i l).1⟩
  have hagree (y : C(HorizonTime H, MindState C n T Λ))
      (hyp : ∀ t, PhysicalMindState (y t)) :
      EqOn (fun t ↦ b t (y.IccExtend hH t))
        (fun t ↦ assembledDrift d (u t) (q t) (y.IccExtend hH t)) (Icc 0 H) := by
    intro t ht
    change assembledDrift (extendMindData d) (u t) (q t) (y.IccExtend hH t) =
      assembledDrift d (u t) (q t) (y.IccExtend hH t)
    rw [show y.IccExtend hH t = y ⟨t,ht⟩ from Set.IccExtend_val hH y ⟨t,ht⟩]
    exact extendMindData_drift_eq d (u t) (q t) (y ⟨t,ht⟩)
      (hun t ht) (hqb t ht) (hyp ⟨t,ht⟩).2
  have hix : IntervalIntegrable
      (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)) volume 0 H := by
    apply (hi x).congr
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact hagree x hphys ⟨ht.1.le,ht.2⟩
  have hfx : reflectedForcing hH mindFloor _ hix start w = x :=
    (reflectedForcing_congr_on hH mindFloor _ _ (hi x) hix start w (hagree x hphys)).symm.trans hx
  refine ⟨x,⟨hinit.1,hphys,hix,hfx⟩,?_⟩
  intro y hy
  obtain ⟨_,hyp,hiy,hfy⟩ := hy
  apply huniq y
  exact (reflectedForcing_congr_on hH mindFloor _ _ (hi y) hiy start w (hagree y hyp)).trans hfy

end
end MindFormal
