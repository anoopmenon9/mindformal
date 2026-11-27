import MindFormal.Chapters.Ch08.EndogenousDecay

set_option linter.style.header false
set_option linter.style.whitespace false

/-! H7a's retained perpendicular component. The complete writer, not
a prescribed bank path, supplies the transient integral. The eventual
calibration of the parallel component and the full native transfer are
separate obligations. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual complete residual in the identity response case. -/
def endogenousResidual (tau : ℝ) (v C D : ℝ → E) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  K t+inner ℝ (D t) (v t)-inner ℝ (C t) (v t)/tau

/-- Orthogonal reads annihilate the limiting stable writer, leaving
exactly the presence-error transient in H7a. No independence or
factorization of any writer term occurs here. -/
theorem endogenous_perpendicular_defect (eta tau Kinf : ℝ)
    (v C D : ℝ → E) (F h : E) (K : ℝ → ℝ) (hh : inner ℝ h F=0) (t : ℝ) :
    inner ℝ h (endogenousWriterDefect eta tau Kinf v C D F K t) =
      eta*inner ℝ h (C t-F)*endogenousResidual tau v C D K t := by
  simp only [endogenousWriterDefect,inner_sub_right,inner_smul_right,hh,
    mul_zero,sub_zero,endogenousResidual]
  ring

/-- The scalar perpendicular coordinate is absolutely continuous on
every finite source interval, including intervals containing switches. -/
theorem endogenous_perpendicular_ac {H : ℝ} (h : E) (v : ℝ → E)
    (hv : AbsolutelyContinuousOnInterval v 0 H) :
    AbsolutelyContinuousOnInterval (fun t ↦ inner ℝ h (v t)) 0 H :=
  (innerSL ℝ h).lipschitzWith.comp_absolutelyContinuousOnInterval hv

/-- The source ODE itself identifies the derivative of every
perpendicular read; it is not supplied as a separate response equation. -/
theorem endogenous_perpendicular_derivative {eta tau : ℝ}
    (v C D : ℝ → E) (F h : E) (K : ℝ → ℝ) (hh : inner ℝ h F=0)
    (veq : ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt v
      ((eta*endogenousResidual tau v C D K t) • C t) t) :
    ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt (fun t ↦ inner ℝ h (v t))
      (eta*inner ℝ h (C t-F)*endogenousResidual tau v C D K t) t := by
  filter_upwards [veq] with t ht ht0
  have hd := (innerSL ℝ h).hasFDerivAt.comp_hasDerivAt t (ht ht0)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    inner_smul_right,inner_sub_right,hh,sub_zero,mul_comm,mul_left_comm,mul_assoc] using hd

/-- Finite-time exact retained-coordinate identity, with an arbitrary
entering bank. Endpoints are included despite the a.e. ODE convention. -/
theorem endogenous_perpendicular_identity {eta tau H : ℝ} (hH : 0 ≤ H)
    (v C D : ℝ → E) (F h : E) (K : ℝ → ℝ) (hh : inner ℝ h F=0)
    (hv : AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt v
      ((eta*endogenousResidual tau v C D K t) • C t) t) :
    inner ℝ h (v H) = inner ℝ h (v 0)+
      ∫ s in (0:ℝ)..H,eta*inner ℝ h (C s-F)*endogenousResidual tau v C D K s := by
  have hac := endogenous_perpendicular_ac h v hv
  have hd := endogenous_perpendicular_derivative v C D F h K hh veq
  have he : (∫ s in (0:ℝ)..H,deriv (fun t ↦ inner ℝ h (v t)) s) =
      ∫ s in (0:ℝ)..H,eta*inner ℝ h (C s-F)*endogenousResidual tau v C D K s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with s hs hst
    rw [uIoc_of_le hH] at hst
    exact (hs hst.1).deriv
  rw [hac.integral_deriv_eq_sub] at he
  linarith

/-- The transient is integrable as a continuous linear read of the
already derived full defect. This lemma is used only after uniform
boundedness of the bank, through endogenous_actual_defect_integrable. -/
theorem endogenous_perpendicular_integrable {eta tau Kinf : ℝ}
    (v C D : ℝ → E) (F h : E) (K : ℝ → ℝ) (hh : inner ℝ h F=0)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    IntegrableOn
      (fun s ↦ eta*inner ℝ h (C s-F)*endogenousResidual tau v C D K s) (Ici 0) := by
  have hm := (innerSL ℝ h).integrable_comp hi
  exact hm.congr (Eventually.of_forall fun s ↦
    endogenous_perpendicular_defect eta tau Kinf v C D F h K hh s)

/-- Exact limiting perpendicular read. This is a reference limit,
without any infinite-time concentration assertion for a noisy run. -/
theorem endogenous_perpendicular_limit {eta tau Kinf : ℝ}
    (v C D : ℝ → E) (F h : E) (K : ℝ → ℝ) (hh : inner ℝ h F=0)
    (hv : ∀ H : ℝ,0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt v
      ((eta*endogenousResidual tau v C D K t) • C t) t)
    (hi : IntegrableOn (endogenousWriterDefect eta tau Kinf v C D F K) (Ici 0)) :
    Tendsto (fun t ↦ inner ℝ h (v t)) atTop
      (𝓝 (inner ℝ h (v 0)+∫ s in Ioi (0:ℝ),
        eta*inner ℝ h (C s-F)*endogenousResidual tau v C D K s)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi 0
    ((endogenous_perpendicular_integrable v C D F h K hh hi).mono_set Ioi_subset_Ici_self)
    tendsto_id
  apply (ht.const_add (inner ℝ h (v 0))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht0
  exact (endogenous_perpendicular_identity ht0 v C D F h K hh (hv t ht0) veq).symm

/-- Source-level assembly of the perpendicular limit: the only error
integrability premises are the three source errors. In particular the
defect multiplied by the unknown bank is a conclusion of the proof. -/
theorem endogenous_perpendicular_from_source [FiniteDimensional ℝ E]
    {eta tau Kinf : ℝ} (he : 0 ≤ eta) (ht : 0 < tau)
    (v C D : ℝ → E) (F h : E) (hF : F ≠ 0) (K : ℝ → ℝ)
    (hh : inner ℝ h F=0) (hvc : Continuous v) (hC : Continuous C)
    (hD : Continuous D) (hK : Measurable K) (hlim : Tendsto C atTop (𝓝 F))
    (hCF : IntegrableOn (fun t ↦ ‖C t-F‖) (Ici 0))
    (hDi : IntegrableOn (fun t ↦ ‖D t‖) (Ici 0))
    (hKi : IntegrableOn (fun t ↦ |K t-Kinf|) (Ici 0))
    (hv : ∀ H : ℝ,0 ≤ H → AbsolutelyContinuousOnInterval v 0 H)
    (veq : ∀ᵐ t,t ∈ Ioi (0:ℝ) → HasDerivAt v
      ((eta*endogenousResidual tau v C D K t) • C t) t) :
    Tendsto (fun t ↦ inner ℝ h (v t)) atTop
      (𝓝 (inner ℝ h (v 0)+∫ s in Ioi (0:ℝ),
        eta*inner ℝ h (C s-F)*endogenousResidual tau v C D K s)) := by
  obtain ⟨hd,hf⟩ := endogenous_defects_integrable he ht C D F K hC hD hK hlim hCF hDi hKi
  obtain ⟨B,_,hb⟩ := endogenous_bank_uniform he ht v C D F hF K hv veq hd hf
  have hi := endogenous_actual_defect_integrable he ht v C D F K hvc hC hD hK hd hf hb
  exact endogenous_perpendicular_limit v C D F h K hh hv veq hi

end
end MindFormal
