import MindFormal.Chapters.Ch04.ExposureClock
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set

/-- R4's exposure threshold, with its complete noise remainder. -/
def valueDiscountExposure (η τ ζ pp p0 v0 xp bar γ bN : ℝ) : ℝ :=
  (τ/η)*Real.log (|ζ| *Real.exp (η*(pp^2-p0^2)/2)*|v0| /
    (bar-γ-xp-|ζ| *(2*Real.exp (η*pp^2/2)*bN)))

/-- R3 and accumulated exposure imply R4's attention bound, for either
sign of v0 and any later sign changes. -/
theorem value_discount_score {η τ ζ pp p0 v0 xp bar γ bN exposure x v : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hsign : 0 < ζ*v0)
    (hmargin : xp < bar-γ-|ζ| *(2*Real.exp (η*pp^2/2)*bN))
    (hx : x ≤ xp)
    (hvalue : |v| ≤ Real.exp (η*(pp^2-p0^2)/2)*|v0| *Real.exp (-(η/τ)*exposure)+
      2*Real.exp (η*pp^2/2)*bN)
    (hexposure : valueDiscountExposure η τ ζ pp p0 v0 xp bar γ bN ≤ exposure) :
    x+ζ*v ≤ bar-γ := by
  have hζ : ζ ≠ 0 := by intro he; rw [he,zero_mul] at hsign; exact lt_irrefl _ hsign
  have hv0 : v0 ≠ 0 := by intro he; rw [he,mul_zero] at hsign; exact lt_irrefl _ hsign
  have hD : 0 < bar-γ-xp-|ζ| *(2*Real.exp (η*pp^2/2)*bN) := by linarith
  have hthreshold := discount_threshold_identity hη hτ (abs_pos.mpr hζ)
    (Real.exp_pos (η*(pp^2-p0^2)/2)) (abs_pos.mpr hv0) hD
  have he : Real.exp (-(η/τ)*exposure) ≤
      Real.exp (-(η/τ)*valueDiscountExposure η τ ζ pp p0 v0 xp bar γ bN) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hexposure (neg_nonpos.mpr (div_pos hη hτ).le))
  have hv := hvalue.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (mul_nonneg (Real.exp_pos _).le (abs_nonneg v0))) le_rfl)
  have hzv : ζ*v ≤ |ζ| *|v| := by rw [← abs_mul]; exact le_abs_self _
  have hh := mul_le_mul_of_nonneg_left hv (abs_nonneg ζ)
  change |ζ| *Real.exp (η*(pp^2-p0^2)/2)*|v0| *
    Real.exp (-(η/τ)*valueDiscountExposure η τ ζ pp p0 v0 xp bar γ bN)=_ at hthreshold
  nlinarith

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A negative actual attention margin excludes every native focus slot
on the finite horizon. It is the constructed schedule's attained guard. -/
theorem PhysicalGlobalData.focus_excluded_from_score
    (G : PhysicalGlobalData N n T Λ) (H finish : ℝ) (i : Fin N)
    (hscore : ∀ t ∈ Icc finish H,
      G.reads.attention (physicalReadState i (G.realPath t)) < G.reads.attentionBar) :
    ∀ k t, finish ≤ t → ((G.native H true).search k).event ≠ some (t,i) := by
  intro k t ht he
  have ha := ((G.native H true).search k).attained t i he
  have hn : 0 ≤ G.reads.guards true (G.realPath t) i := ha.2.2
  have hm : G.reads.attentionBar ≤ G.reads.attention (physicalReadState i (G.realPath t)) := by
    have hl := (le_min_iff.mp hn).2
    exact sub_nonneg.mp hl
  exact (not_lt_of_ge hm) (hscore t ⟨ht,ha.2.1⟩)

/-- A half-open native pulse from an act before finish has expired by
finish plus its own pause, regardless of the preceding focus history. -/
theorem PhysicalGlobalData.pulse_expires_from_score
    (G : PhysicalGlobalData N n T Λ) (H finish : ℝ) (i : Fin N)
    (hscore : ∀ t ∈ Icc finish H,
      G.reads.attention (physicalReadState i (G.realPath t)) < G.reads.attentionBar) :
    ∀ t ∈ Icc 0 H, finish+G.pause true ≤ t → G.pulse t i=0 := by
  intro t ht hend
  rw [physicalGlobal_native_focus_field G H t ht i]
  unfold nativeFocusPulse
  apply ite_eq_right
  rintro ⟨k,s,he,hs,hpulse⟩
  exact G.focus_excluded_from_score H finish i hscore k s (by linarith) he

end
end MindFormal
