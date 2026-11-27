import MindFormal.Run.AccessibleOutcome.Coordinates
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace
open DeterministicBrownianShift.Joint

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP17: absolute continuity of every scalar state coordinate
constructs the proposed continuous full-state path on the compact horizon. -/
def proposedPath (R : ℝ → MindState (Fin N) n T Λ)
    (hac : ∀ c, AbsolutelyContinuousOnInterval (fun s ↦ R s c) 0 (H : ℝ)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ R t, continuous_pi fun c ↦ (hac c).continuousOn.comp_continuous
    continuous_subtype_val (fun t ↦ by
      rw [uIcc_of_le H.coe_nonneg]
      exact t.property)⟩

/-- 02.20 RP17: the source's explicit finite-energy hold realizes the
inverse-loading derivative in the completed time-L² spaces. -/
def controlLp (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R g : ℝ → MindState (Fin N) n T Λ)
    (he : ∀ j, MemLp (fun t ↦ controlDerivative S R g t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : Noisy N n T) : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
  (he j).toLp (fun t ↦ controlDerivative S R g t j)

omit [Fintype Λ] in
/-- 02.20 RP17: the likelihood energy is exactly the integral of the
squared inverse-loading residual, over every noisy I--III coordinate. -/
theorem control_energy_eq (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R g : ℝ → MindState (Fin N) n T Λ)
    (he : ∀ j, MemLp (fun t ↦ controlDerivative S R g t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :
    (energy H (controlLp S R g he) : ℝ) =
      ∫ t in Ioc (0 : ℝ) (H : ℝ), ∑ j, (controlDerivative S R g t j) ^ 2 := by
  rw [energy_coe]
  calc
    _ = ∑ j, ∫ t in Ioc (0 : ℝ) (H : ℝ), (controlDerivative S R g t j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(he j).coeFn_toLp] with t ht
      simp only [controlLp, ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := (integral_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq (he j).aestronglyMeasurable).mp (he j)).symm

omit [Fintype T] [Fintype Λ] in
/-- 02.20 RP17: the inverse-loading control recovers the entire proposed
derivative minus full drift almost everywhere. The only zero residuals are
the source's deterministic D4 equations; all noisy coordinates use the actual
invertible loading and their L² representative identifications. -/
theorem loading_control_ae [Finite T] [Finite Λ]
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R g : ℝ → MindState (Fin N) n T Λ)
    (he : ∀ j, MemLp (fun t ↦ controlDerivative S R g t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (htrace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun s ↦ R s (.inr (.inr (.inr (i, l))))) t = g t (.inr (.inr (.inr (i, l))))) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      fullLoading (Λ := Λ) S (fun j ↦ controlLp S R g he j t) =
        fun c ↦ deriv (fun s ↦ R s c) t - g t c := by
  have hv : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      ∀ j, controlLp S R g he j t = controlDerivative S R g t j :=
    ae_all_iff.mpr fun j ↦ (he j).coeFn_toLp
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      ∀ i l, deriv (fun s ↦ R s (.inr (.inr (.inr (i, l))))) t =
        g t (.inr (.inr (.inr (i, l)))) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (htrace i)
  filter_upwards [hv, ht] with t hv ht
  rw [funext hv]
  funext c
  rcases c with ij | (i | (iba | il))
  · exact loading_controlDerivative S R g t (.inl ij)
  · exact loading_controlDerivative S R g t (.inr (.inl i))
  · exact loading_controlDerivative S R g t (.inr (.inr iba))
  · change 0 = deriv (fun s ↦ R s (.inr (.inr (.inr il)))) t -
      g t (.inr (.inr (.inr il)))
    rw [ht il.1 il.2, sub_self]

/-- 02.20 RP17: the constructed Brownian primitive, after loading, is
exactly the full innovation demanded by an absolutely continuous proposed
state. This proves the reference identity from the fundamental theorem and
D4, rather than assuming a controlled solution equation. -/
theorem loaded_primitive (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (R g : ℝ → MindState (Fin N) n T Λ)
    (hac : ∀ c, AbsolutelyContinuousOnInterval (fun s ↦ R s c) 0 (H : ℝ))
    (hg : IntervalIntegrable g volume 0 (H : ℝ))
    (he : ∀ j, MemLp (fun t ↦ controlDerivative S R g t j) 2
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (htrace : ∀ i l, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) (H : ℝ)),
      deriv (fun s ↦ R s (.inr (.inr (.inr (i, l))))) t = g t (.inr (.inr (.inr (i, l)))))
    (t : ℝ≥0) (ht : t ≤ H) :
    fullLoading (Λ := Λ) S (fun j ↦ primitive H (controlLp S R g he) j t) =
      R t - R 0 - ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  let f := controlLp S R g he
  let v : ℝ → Noisy N n T → ℝ := fun s j ↦ f j s
  have hv : IntegrableOn v (Ioc (0 : ℝ) (H : ℝ)) volume :=
    integrable_pi_iff.mpr fun j ↦ (Lp.memLp (f j)).integrable (by norm_num)
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ioc 0 (H : ℝ) :=
    Ioc_subset_Ioc le_rfl (by exact_mod_cast ht)
  have hvt := hv.mono_set hsub
  have hprim : (∫ s in Ioc (0 : ℝ) (t : ℝ), v s) =
      fun j ↦ primitive H f j t := by
    funext j
    have hp := (ContinuousLinearMap.proj j : (Noisy N n T → ℝ) →L[ℝ] ℝ).integral_comp_comm hvt
    simpa only [ContinuousLinearMap.proj_apply, v, primitive, min_eq_left ht] using hp.symm
  have hga : IntegrableOn g (Ioc (0 : ℝ) (H : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mp hg
  have hgt := hga.mono_set hsub
  have hload := (ae_restrict_iff' measurableSet_Ioc).mp (loading_control_ae S R g he htrace)
  have hloadt : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (t : ℝ)),
      fullLoading (Λ := Λ) S (v s) = fun c ↦ deriv (fun u ↦ R u c) s - g s c :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (hload.mono fun s hs hst ↦ hs (hsub hst))
  have hinterval : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast ht)
  rw [← hprim]
  funext c
  let p : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
  have hi := (p.comp (fullLoading (Λ := Λ) S)).integral_comp_comm hvt
  change (∫ s in Ioc (0 : ℝ) (t : ℝ), fullLoading (Λ := Λ) S (v s) c) =
    fullLoading (Λ := Λ) S (∫ s in Ioc (0 : ℝ) (t : ℝ), v s) c at hi
  rw [← hi]
  have hd := ((hac c).mono hinterval).intervalIntegrable_deriv
  have hdc : IntegrableOn (deriv (fun s ↦ R s c)) (Ioc (0 : ℝ) (t : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp hd
  calc
    _ = ∫ s in Ioc (0 : ℝ) (t : ℝ), deriv (fun u ↦ R u c) s - g s c := by
      apply integral_congr_ae
      exact hloadt.mono fun s hs ↦ congrFun hs c
    _ = (∫ s in Ioc (0 : ℝ) (t : ℝ), deriv (fun u ↦ R u c) s) -
        ∫ s in Ioc (0 : ℝ) (t : ℝ), g s c :=
      integral_sub hdc (integrable_pi_iff.mp hgt c)
    _ = (R t - R 0 - ∫ s in (0 : ℝ)..(t : ℝ), g s) c := by
      rw [← intervalIntegral.integral_of_le t.coe_nonneg,
        ((hac c).mono hinterval).integral_deriv_eq_sub,
        ← intervalIntegral.integral_of_le t.coe_nonneg]
      have hp := p.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr hgt)
      change (∫ s in (0 : ℝ)..(t : ℝ), g s c) =
        (∫ s in (0 : ℝ)..(t : ℝ), g s) c at hp
      simp only [Pi.sub_apply]
      rw [hp]

end
end MindFormal.AccessibleOutcome
