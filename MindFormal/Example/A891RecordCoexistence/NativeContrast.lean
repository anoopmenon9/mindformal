import MindFormal.Example.A891RecordCoexistence.Primitives
import MindFormal.Example.PageReductions.ScalarContrast
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory PageReductions
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev delivery := CompanionNativeSupport.SingularBoundary.delivery

def contrast (z : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  mindValue z 0 0 () - mindValue z 0 1 ()

/-- D4 alone keeps the original trace above the cubic plateau through one;
the reflected activity is allowed to move throughout. -/
theorem trace_plateau (R : PhysicalGlobalData 1 2 Unit Unit)
    (hd : R.data = canonicalPresenceData mind.drift) (hs : R.state 0 = start.val)
    {t : ℝ} (ht : t ∈ Icc 0 1) : 1 < mindTrace (R.state t) 0 () := by
  have he := A617Judgment.native_trace_convolution R 0 () ht.1
  rw [hd,hs] at he
  change mindTrace (R.state t) 0 () =
    Real.exp (-1*t)*(3+1*∫ s in (0 : ℝ)..t,
      Real.exp (1*s)*mindActivity (R.state s) 0) at he
  have hi : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (1*s)*mindActivity (R.state s) 0 := by
    apply intervalIntegral.integral_nonneg ht.1
    intro s _
    exact mul_nonneg (Real.exp_pos _).le ((R.realPath s).property.1 0)
  simp only [one_mul] at hi
  have hx : Real.exp t < 3 :=
    (Real.exp_le_exp.mpr ht.2).trans_lt Real.exp_one_lt_three
  have hinv : Real.exp (-t)*Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hlow : 1 < Real.exp (-t)*3 := by
    rw [← hinv]
    exact mul_lt_mul_of_pos_left hx (Real.exp_pos _)
  rw [he]
  simp only [neg_mul,one_mul]
  nlinarith [Real.exp_pos (-t)]

/-- Full canonical presence and its D4 derivative, rather than a held
replacement coefficient. -/
theorem presence_plateau (R : PhysicalGlobalData 1 2 Unit Unit)
    (hd : R.data = canonicalPresenceData mind.drift) (hs : R.state 0 = start.val)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    R.data.presence (mindTrace (R.state t) 0) = 1 ∧
      assembledPresenceRate R.data (R.state t) 0 = 0 := by
  have hr := (trace_plateau R hd hs ht).le
  constructor
  · rw [hd]
    exact SmoothPresence.scalar_saturated hr
  · rw [hd]
    change (∑ l : Unit, canonicalPresenceGradient SmoothPresence.presence
      (mindTrace (R.state t) 0) l * 1 *
        (mindActivity (R.state t) 0-mindTrace (R.state t) 0 l)) = 0
    simp only [Fintype.sum_unique,canonicalPresenceGradient]
    have hphys : 0 ≤ mindTrace (R.state t) 0 := (R.realPath t).property.2 0
    rw [SmoothPresence.presence_fderiv (mindTrace (R.state t) 0) hphys]
    have hz : SmoothPresence.slope (mindTrace (R.state t) 0 ()) = 0 := by
      simp only [SmoothPresence.slope,SmoothPresence.clip,
        min_eq_right (hr.trans (le_max_left _ _)),sub_self,mul_zero]
    rw [hz]
    simp

/-- Subtraction of complete III on the plateau gives u-w. It retains the
actual focus pulse, activity, signed link and original value coordinates. -/
theorem drift_contrast (u q : Fin 1 → ℝ) (z : MindState (Fin 1) 2 Unit Unit)
    (hc : SmoothPresence.presence (mindTrace z 0) = 1)
    (hd : assembledPresenceRate (canonicalPresenceData mind.drift) z 0 = 0) :
    contrast (assembledDrift (canonicalPresenceData mind.drift) u q z) =
      u 0 - contrast z := by
  change _ * 1 * (_ + ∑ j : Fin 1, (_ - _ / 1)*mindValue z j 0 ()) -
    _ * 1 * (_ + ∑ j : Fin 1, (_ - _ / 1)*mindValue z j 1 ()) = _
  simp only [Fin.sum_univ_one,div_one,mul_one]
  change SmoothPresence.presence (mindTrace z 0) *
    (delivery u 0 + (assembledPresenceRate (canonicalPresenceData mind.drift) z 0-
      SmoothPresence.presence (mindTrace z 0))*mindValue z 0 0 ()) -
    SmoothPresence.presence (mindTrace z 0) *
    (delivery u 1 + (assembledPresenceRate (canonicalPresenceData mind.drift) z 0-
      SmoothPresence.presence (mindTrace z 0))*mindValue z 0 1 ()) = _
  rw [hc,hd]
  norm_num [CompanionNativeSupport.SingularBoundary.delivery,contrast]
  ring

/-- The exact contrast is derived from the native equations and equal
original innovation rows, with constant nonnegative input. -/
theorem path_contrast (R : PhysicalGlobalData 1 2 Unit Unit)
    (hd : R.data = canonicalPresenceData mind.drift) (hs : R.state 0 = start.val)
    (m : ℝ) (hu : ∀ t ∈ Icc (0 : ℝ) 1, R.input t 0 = m)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1,
      R.driver t.toNNReal (.inr (.inr (.inl (0, 0, ())))) =
        R.driver t.toNNReal (.inr (.inr (.inl (0, 1, ())))))
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    contrast (R.state t) = m*(1-Real.exp (-t)) := by
  let w := fun s ↦ contrast (R.state s)-m
  have hw : Continuous w := by unfold w contrast mindValue; fun_prop
  have hw0 : w 0 = -m := by rw [show w 0 = contrast (R.state 0)-m from rfl,hs];
                                          simp [contrast,start,mindValue]
  have he : ∀ s ∈ Icc 0 t,w s = w 0 + ∫ u in (0 : ℝ)..s,(-1:ℝ)*w u := by
    intro s hs'
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1,hs'.2.trans ht.2⟩
    have h0 := physicalGlobal_coordinate_equation R s hs'.1 (.inr (.inr (.inl (0,0,()))))
    have h1 := physicalGlobal_coordinate_equation R s hs'.1 (.inr (.inr (.inl (0,1,()))))
    have hi := intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0,0,())))) le_rfl hs'.1)
      (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0,1,())))) le_rfl hs'.1)
    have heq : (∫ u in (0 : ℝ)..s,(-1:ℝ)*w u) =
        ∫ u in (0 : ℝ)..s,
          assembledDrift R.data (R.input u) (R.pulse u) (R.state u)
            (.inr (.inr (.inl (0,0,())))) -
          assembledDrift R.data (R.input u) (R.pulse u) (R.state u)
            (.inr (.inr (.inl (0,1,())))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hs'.1
      intro u hu'
      have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu'.1.le,hu'.2.le.trans hs1.2⟩
      have hp := presence_plateau R hd hs hu1
      have hc : SmoothPresence.presence (mindTrace (R.state u) 0) = 1 := by
        have hh := hp.1
        rw [hd] at hh
        exact hh
      have hrate : assembledPresenceRate (canonicalPresenceData mind.drift) (R.state u) 0 = 0 := by
        have hh := hp.2
        rw [hd] at hh
        exact hh
      change (-1:ℝ)*w u = contrast (assembledDrift R.data _ _ _)
      rw [hd,drift_contrast _ _ _ hc hrate,hu u hu1]
      dsimp [w]
      ring
    rw [heq,hi]
    rw [hn s hs1] at h0
    dsimp only [w,contrast,mindValue]
    simp only [add_zero] at h0 h1
    linarith
  have hv := contrast_integral_solution ht.1 hw continuous_const he
  rw [hw0] at hv
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_neg,mul_one] at hv
  dsimp [w] at hv
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equal actual value innovations on the complete original Brownian run. -/
theorem shared_value_driver (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) : ∀ᵐ ω ∂G.μ,∀ t ≤ (1:ℝ≥0),
    ((experiment G hG m hm).supportHistory ω).driver t (.inr (.inr (.inl (0,0,())))) =
      ((experiment G hG m hm).supportHistory ω).driver t (.inr (.inr (.inl (0,1,())))) := by
  let E := experiment G hG m hm
  filter_upwards [E.ownPath_constant constantNoise,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hg t ht
  rw [E.own_driver_eq hg,E.own_driver_eq hg,he t ht,he t ht]
  rfl

/-- Releasing gain leaves this exact III contrast valid. The full native
experiment has its deterministic contrast, although activity, relation and
each value component remain noisy. -/
theorem native_contrast (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (m : ℝ) (hm : 0 ≤ m) : ∀ᵐ ω ∂G.μ,∀ t ∈ Icc (0:ℝ) 1,
    contrast (((experiment G hG m hm).supportHistory ω).state t) =
      m*(1-Real.exp (-t)) := by
  filter_upwards [shared_value_driver G hG m hm,
    physicalBrownian_good_ae (experiment G hG m hm).own.data.toPhysicalNoiseData]
    with ω hn hg t ht
  let R := (experiment G hG m hm).supportHistory ω
  apply path_contrast R rfl ?_ m ?_ ?_ ht
  · rw [physicalGlobal_state_zero]
    rfl
  · intro u hu
    simp only [PhysicalGlobalData.input]
    simp only [R,PhysicalNoiseData.globalData,hg,ite_true]
    rfl
  · intro u hu
    exact hn u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)

end
end MindFormal.A891RecordCoexistence.Native
