import MindFormal.Run.A881AcquiredRoutes.FormationBank
import MindFormal.Run.AccessibleOutcome.Price
import MindFormal.Tools.DeterministicBrownianShift.AnisotropicTube
import MindFormal.Tools.DeterministicBrownianShift.PastTube
set_option linter.style.header false

/-! The paid formation event is an event of the original admitted joint
Brownian ground. Unequal source radii b/s retain every positive activity,
relation and value innovation. Normal-reflection closure identifies the
actual coupled path and derives both quiet records, rather than assuming
the desired native formation event. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ≥0} {N n : ℕ} {T Λ : Type*}
  [Fintype T] [Fintype Λ]

def seedPrice (H b : ℝ) (s : Noisy N n T → ℝ) (E : ℝ) : ℝ :=
  (∏ j, BrownianAbsorption.lowerFactor (Real.pi ^ 2 * s j ^ 2 * H / (8 * b ^ 2))) ^ 2 *
    Real.exp (-E)

def formationError (C : ConstantSetting H Ω N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (clearance b : ℝ) : ℝ :=
  2 * b * Real.exp
    (2 * (fullBoxLipschitz C.deterministic.data C.deterministic.regular
      C.inputBound (‖y‖ + clearance) : ℝ) * H)

def seedEvent (C : ConstantSetting H Ω N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (error : ℝ) : Set Ω :=
  {ω | ((C.actual ω).toFinite H).coupledHistory = emptyClocks N ∧
    (∀ t, ‖(((C.actual ω).toFinite H).coupledPath t).val - y t‖ ≤ error) ∧
    ∀ t i, historyPulse (C.mind.pause true)
      (((C.actual ω).toFinite H).coupledHistory true).val t i = 0}

omit [Fintype T] [Fintype Λ] in
theorem diagonal_control (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j)
    (R g : ℝ → MindState (Fin N) n T Λ) (t : ℝ) (j : Noisy N n T) :
    controlDerivative S R g t j =
      (deriv (fun u => R u (noisyIndex j)) t - g t (noisyIndex j)) / s j := by
  have hh := congrFun (S.apply_symm_apply
    (noisyProjection (Λ := Λ) (fun c => deriv (fun u => R u c) t - g t c))) j
  rw [hS] at hh
  apply (eq_div_iff (hs j).ne').mpr
  simpa only [controlDerivative, noisyProjection, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply, mul_comm] using hh

theorem diagonal_loading_bound
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, S v j = s j * v j) {b : ℝ} (hb : 0 ≤ b)
    (v : Noisy N n T → ℝ) (hv : ∀ j, |v j| ≤ b / s j) :
    ‖(fullLoading (Λ := Λ) S) v‖ ≤ b := by
  apply (inclusion_norm_le _).trans
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro j
  change ‖S v j‖ ≤ b
  rw [Real.norm_eq_abs, hS, abs_mul, abs_of_pos (hs j)]
  exact (mul_le_mul_of_nonneg_left (hv j) (hs j).le).trans_eq
    (mul_div_cancel₀ b (hs j).ne')

/-- Exact original-source formation price for a full reference. The next
module constructs absolute continuity, finite energy, the centered W/v
controls and D4 for the native zero-bank ramp; none is an actual path
closeness or a desired native event hypothesis here. -/
theorem native_seed_past_event (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H)
    (R : ℝ → MindState (Fin N) n T Λ)
    (hac : ∀ c, AbsolutelyContinuousOnInterval (fun t => R t c) 0 (H : ℝ))
    (hy : ∀ t : HorizonTime H, PhysicalMindState (R t)) (h₀ : R 0 = C.start.val)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, C.loading v j = s j * v j)
    (he : ∀ j, MemLp (fun t => controlDerivative C.loading R
      (quietForcing C.deterministic (proposedPath R hac)) t j) 2
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (htrace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun u => R u (.inr (.inr (.inr (i, l))))) t =
        quietForcing C.deterministic (proposedPath R hac) t (.inr (.inr (.inr (i, l)))))
    {b clearance : ℝ} (hb : 0 < b) (hc : 0 < clearance)
    (hclose : formationError C (proposedPath R hac) clearance b < clearance)
    (hraces : ∀ c t (z : PhysicalState N n T Λ),
      ‖z.val - proposedPath R hac t‖ < clearance →
        ∀ i, C.deterministic.guard c z i < 0) :
    0 < seedPrice (H : ℝ) b s
      (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j,
        controlDerivative C.loading R (quietForcing C.deterministic (proposedPath R hac))
          t j ^ 2) ∧
      ∃ A : Set Ω, MeasurableSet[C.ground.filtration H] A ∧
      seedPrice (H : ℝ) b s
        (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j,
          controlDerivative C.loading R (quietForcing C.deterministic (proposedPath R hac))
            t j ^ 2) ≤
        C.ground.μ.real A ∧
      A ≤ᵐ[C.ground.μ] seedEvent C (proposedPath R hac)
          (formationError C (proposedPath R hac) clearance b) := by
  let := C.ground.probability
  let y := proposedPath R hac
  let f := controlLp C.loading R (quietForcing C.deterministic y) he
  let tube : Set Ω := {ω | ∀ j, ∀ t ≤ H,
    |C.ground.brownian j t ω - DeterministicBrownianShift.Joint.primitive H f j t| < b / s j}
  let center : Noisy N n T → ℝ → ℝ := fun j t =>
    s j * DeterministicBrownianShift.Joint.primitive H f j t.toNNReal
  let A := DeterministicBrownianShift.Joint.pastShiftedGrid
    C.ground.brownian H s center b
  have hA := DeterministicBrownianShift.Joint.pastShiftedGrid_measurable
    (groundFiltration C.ground) H s center b
  have hsub : tube ⊆ A := by
    intro ω hω j q hq0 hqH
    have hq := (hω j (Real.toNNReal (q : ℝ))
      ((Real.toNNReal_le_iff_le_coe).mpr hqH)).le
    change |s j * C.ground.brownian j (Real.toNNReal (q : ℝ)) ω -
      s j * DeterministicBrownianShift.Joint.primitive H f j
        (Real.toNNReal (q : ℝ))| ≤ b
    rw [← mul_sub, abs_mul, abs_of_pos (hs j)]
    exact (mul_le_mul_of_nonneg_left hq (hs j).le).trans_eq
      (mul_div_cancel₀ b (hs j).ne')
  have hprice := DeterministicBrownianShift.Joint.translated_anisotropic_lower_bound
    (groundFiltration C.ground) hH f (fun j => b / s j) (fun j => div_pos hb (hs j))
  have hell (j) : BrownianAbsorption.ell (H : ℝ) (b / s j) =
      Real.pi ^ 2 * s j ^ 2 * H / (8 * b ^ 2) := by
    unfold BrownianAbsorption.ell
    field_simp
  rw [control_energy_eq] at hprice
  simp only [hell] at hprice
  refine ⟨hprice.1, A, hA, hprice.2.trans (measureReal_mono hsub), ?_⟩
  have hcenter : ∀ j, Continuous (center j) := by
    intro j
    exact ((DeterministicBrownianShift.Joint.continuous_primitive H f j).comp
      (by fun_prop)).const_mul (s j)
  have hall := DeterministicBrownianShift.Joint.pastShiftedGrid_allTime_ae
    (groundFiltration C.ground) H s center hcenter b
  filter_upwards [C.ae_fields, hall] with ω hω htube hgrid
  have htube := htube hgrid
  let D := (C.actual ω).toFinite H
  have hinput : ∀ t ∈ Icc 0 (H : ℝ), D.world.input (emptyHistory (Fin N)) t =
      C.deterministic.world.input (emptyHistory (Fin N)) t := by
    intro t ht
    rw [hω.2 t ht]
    change C.input t = C.input (max t 0)
    rw [max_eq_left ht.1]
  have href := referenceInnovation_congr D C.deterministic y hy rfl rfl hinput
  have hdriver (t : HorizonTime H) : ‖D.driver t - referenceInnovation D y hy t‖ ≤ b := by
    rw [href, ← control_reference C.deterministic R hac hy h₀ C.loading he htrace t]
    change ‖(C.actual ω).driver ⟨t, t.property.1⟩ - fullLoading C.loading
      (fun j => DeterministicBrownianShift.Joint.primitive H f j ⟨t, t.property.1⟩)‖ ≤ b
    rw [hω.1 ⟨t, t.property.1⟩, ← map_sub]
    apply diagonal_loading_bound C.loading s hs hS hb.le
    intro j
    have hh := htube j ⟨t, t.property.1⟩ (by exact_mod_cast t.property.2)
    change |s j * C.ground.brownian j ⟨t, t.property.1⟩ ω -
      s j * DeterministicBrownianShift.Joint.primitive H f j
        (Real.toNNReal (t : ℝ))| ≤ b at hh
    rw [show Real.toNNReal (t : ℝ) = ⟨(t : ℝ), t.property.1⟩ from
      Subtype.ext (Real.coe_toNNReal _ t.property.1),
      ← mul_sub, abs_mul, abs_of_pos (hs j)] at hh
    apply (le_div_iff₀ (hs j)).mpr
    simpa only [Pi.sub_apply, mul_comm] using hh
  have herr := native_formation_corridor D y hy h₀ C.bound_nonneg (norm_nonneg y)
    hc hb.le (by intro t ht; rw [hω.2 t ht]; exact C.bounded_input t ht)
    (fun t => ContinuousMap.norm_coe_le_norm y t) hdriver hclose hraces
  exact herr

theorem native_seed_price (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H)
    (R : ℝ → MindState (Fin N) n T Λ)
    (hac : ∀ c, AbsolutelyContinuousOnInterval (fun t => R t c) 0 (H : ℝ))
    (hy : ∀ t : HorizonTime H, PhysicalMindState (R t)) (h₀ : R 0 = C.start.val)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hS : ∀ v j, C.loading v j = s j * v j)
    (he : ∀ j, MemLp (fun t => controlDerivative C.loading R
      (quietForcing C.deterministic (proposedPath R hac)) t j) 2
        (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (htrace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun u => R u (.inr (.inr (.inr (i, l))))) t =
        quietForcing C.deterministic (proposedPath R hac) t (.inr (.inr (.inr (i, l)))))
    {b clearance : ℝ} (hb : 0 < b) (hc : 0 < clearance)
    (hclose : formationError C (proposedPath R hac) clearance b < clearance)
    (hraces : ∀ c t (z : PhysicalState N n T Λ),
      ‖z.val - proposedPath R hac t‖ < clearance →
        ∀ i, C.deterministic.guard c z i < 0) :
    0 < seedPrice (H : ℝ) b s
      (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j,
        controlDerivative C.loading R (quietForcing C.deterministic (proposedPath R hac))
          t j ^ 2) ∧
      seedPrice (H : ℝ) b s
        (∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j,
          controlDerivative C.loading R (quietForcing C.deterministic (proposedPath R hac))
            t j ^ 2) ≤
        C.ground.μ.real (seedEvent C (proposedPath R hac)
          (formationError C (proposedPath R hac) clearance b)) := by
  obtain ⟨hp, A, _hA, hprice, hsub⟩ := native_seed_past_event C hH R hac hy h₀
    s hs hS he htrace hb hc hclose hraces
  let := C.ground.probability
  exact ⟨hp, hprice.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))⟩

end
end MindFormal.A881AcquiredRoutes
