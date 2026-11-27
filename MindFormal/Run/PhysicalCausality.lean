import MindFormal.Run.PhysicalRestart
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- 02.12: for H>=0, equality of arbitrary vector functions on [0,H)
implies equality almost everywhere on the integration interval (0,H]. The
endpoint is volume-null; this elementary fact supports constant-amplitude
coupling and imposes no conclusion about state-dependent stochastic integrals. -/
theorem forcing_before_ae {E : Type*} {H : ℝ} (hH : 0 ≤ H) (f g : ℝ → E)
    (he : EqOn f g (Ico 0 H)) : f =ᵐ[volume.restrict (uIoc 0 H)] g := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [volume.ae_ne H] with t ht hmem
  rw [uIoc_of_le hH] at hmem
  exact he ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩

/-- 02.12: in finite real coordinates, H>=0, two interval-integrable
forcings agreeing on [0,H) give identical reflected paths for the same
arbitrary floor mask/start and continuous additive driver. Equality at the
terminal time is unnecessary because these are ordinary time integrals. -/
theorem reflectedForcing_congr_before {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) (he : EqOn f g (Ico 0 H)) :
    reflectedForcing hH reflect f hf start w = reflectedForcing hH reflect g hg start w := by
  apply congrArg (productReflection reflect)
  apply ContinuousMap.ext
  intro t
  change start + (∫ s in (0 : ℝ)..(t : ℝ), f s) + w t =
    start + (∫ s in (0 : ℝ)..(t : ℝ), g s) + w t
  have hi := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) t.property.1
    (fun s hs ↦ he ⟨hs.1.le, hs.2.trans_le t.property.2⟩)
  rw [hi]

/-- 02.12: changing prescribed input and mode only at or after the terminal
time preserves a physical fixed-history solution on H>=0. Finite coordinates,
the same primitive data/start and continuous additive driver suffice; the new
forcing's integrability is derived from the old solution. This uses ordinary
drift integrals and is the constant-amplitude strict-past causal step. -/
theorem physicalSolution_data_before_transfer {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u q u' q' : ℝ → C → ℝ)
    (hu : EqOn u u' (Ico 0 H)) (hq : EqOn q q' (Ico 0 H))
    (start : MindState C n T Λ) (w x : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hH d u' q' start w x := by
  obtain ⟨hx0, hphys, hi, hfix⟩ := hx
  have hf : EqOn (fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t))
      (fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)) (Ico 0 H) := by
    intro t ht
    dsimp only
    rw [hu ht, hq ht]
  have hi' := hi.congr_ae (forcing_before_ae hH _ _ hf)
  refine ⟨hx0, hphys, hi', ?_⟩
  exact (reflectedForcing_congr_before hH mindFloor _ _ hi hi' start w hf).symm.trans hfix

/-- 02.12: physical solutions driven by histories agreeing strictly before
a agree through a. Assumptions are finite coordinates, physical primitive
regularity, nonnegative trace rates, H,U>=0, a in [0,H], measurable bounded
nonnegative input and measurable binary mode for the second equation on [0,a],
physical start, zero-start continuous additive driver with zero trace loading,
and the two actual solution identities. Input/mode equality is required only
on [0,a); no equality of paths, records or future inputs is assumed. -/
theorem physicalSolution_prefix_causal {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (hrate : ∀ l, 0 ≤ d.rate l) {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (a : HorizonTime H) (u q u' q' : ℝ → C → ℝ)
    (hu' : Measurable u') (hq' : Measurable q')
    (hub : ∀ t ∈ Icc 0 (a : ℝ), ‖u' t‖ ≤ U)
    (hun : ∀ t ∈ Icc 0 (a : ℝ), 0 ≤ u' t)
    (hqb : ∀ t ∈ Icc 0 (a : ℝ), ∀ i, q' t i ∈ ({0, 1} : Set ℝ))
    (hue : EqOn u u' (Ico 0 (a : ℝ))) (hqe : EqOn q q' (Ico 0 (a : ℝ)))
    (start : MindState C n T Λ) (hs : PhysicalMindState start)
    (w x y : C(HorizonTime H, MindState C n T Λ))
    (hw : w ⟨0, le_rfl, hH⟩ = 0) (hwt : ∀ t i l, mindTrace (w t) i l = 0)
    (hx : PhysicalFixedSolution hH d u q start w x)
    (hy : PhysicalFixedSolution hH d u' q' start w y) : prefixPath a x = prefixPath a y := by
  have hxp := physicalSolution_prefix hH d u q start w x hx a
  have hx' := physicalSolution_data_before_transfer a.property.1 d u q u' q' hue hqe
    start (prefixPath a w) (prefixPath a x) hxp
  exact physicalSolution_horizon_compatible d hd hrate hH hU a u' q' hu' hq' hub hun hqb
    start hs w y hw hwt hy (prefixPath a x) hx'

end
end MindFormal
