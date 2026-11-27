import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch08.ValueCurves
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The exact installed 13.13(9) contract, evaluated for constant delivery
and a zero bank. Presences and presence rates have precisely the named
held-comparison scope; this is not a native acquisition certificate. -/
theorem held_value_curve {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {a : T} (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (F : Fin N → ℝ) (b : Fin n) {t K : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : 0 < ∑ j, F j^2) (hzero : ∀ j, mindValue (C.path 0) j b a = 0)
    (hK : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b = K) :
    ∀ i, mindValue (C.path t) i b a = I.τ a*F i*K/(∑ j, F j^2)*
      (1-Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*t)) := by
  have hKi : IntervalIntegrable (fun w ↦ I.drift.reward (C.input w) b) volume 0 t :=
    (intervalIntegrable_const (c := K)).congr (fun w hw ↦ by
      rw [uIoc_of_le ht] at hw
      exact (hK w ⟨hw.1.le, hw.2⟩).symm)
  obtain ⟨h1,h2⟩ := C.held hk F b ht hC hD hΩ.ne' hKi
  have hP0 : C.forecast F b 0 = 0 := by simp [ValueComparison.forecast, hzero]
  have hγ : I.η b*(∑ j, F j^2)/I.τ a ≠ 0 :=
    (div_pos (mul_pos (A.learning_positive b) hΩ) (A.horizon_positive a)).ne'
  have hi : (∫ w in (0:ℝ)..t, Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*(t-w))*
      I.drift.reward (C.input w) b) =
      ((1-Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*t))/(I.η b*(∑ j, F j^2)/I.τ a))*K := by
    rw [← integral_exp_decay hγ, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro w hw
    dsimp only
    rw [uIcc_of_le ht] at hw
    rw [hK w hw]
  intro i
  rw [h1 i, hzero i, hP0, h2, hP0, hi]
  simp only [mul_zero, zero_add, sub_zero]
  field_simp [(A.learning_positive b).ne', (A.horizon_positive a).ne', hΩ.ne']

theorem held_curve_limit {η Ω τ B : ℝ} (hη : 0 < η) (hΩ : 0 < Ω) (hτ : 0 < τ) :
    Tendsto (fun t : ℝ ↦ B*(1-Real.exp (-(η*Ω/τ)*t))) atTop (𝓝 B) := by
  have hγ : 0 < η*Ω/τ := by positivity
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_const_mul_atTop_of_pos hγ).mpr tendsto_id)
  have hh : Tendsto (fun t : ℝ ↦ B*(1-Real.exp (-(η*Ω/τ*t)))) atTop (𝓝 (B*(1-0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub he)
  simpa only [Function.comp_def, neg_mul, sub_zero, mul_one] using (hh :
    Tendsto (fun t : ℝ ↦ B*(1-Real.exp (-(η*Ω/τ*t)))) atTop (𝓝 (B*(1-0))))

/-- MS1.5: all elements have their own learning rate. The solved contrast
and common evaluated limit belong only to the held-presence comparison. -/
@[clause "19.64" 7]
theorem result_19_64_7_L646 {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    {a : T} (C : ValueComparison I a) (hk : ∀ z, I.response z = z)
    (F : Fin N → ℝ) {t K : ℝ} (ht : 0 ≤ t)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hΩ : 0 < ∑ j, F j^2) (hzero : ∀ j b, mindValue (C.path 0) j b a = 0)
    (hK : ∀ w ∈ Icc 0 t, ∀ b, I.drift.reward (C.input w) b = K) :
    (∀ i b, mindValue (C.path t) i b a = I.τ a*F i*K/(∑ j, F j^2)*
      (1-Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*t))) ∧
    (∀ i bp bm, mindValue (C.path t) i bp a-mindValue (C.path t) i bm a =
      I.τ a*F i*K/(∑ j, F j^2)*
        (Real.exp (-(I.η bm*(∑ j, F j^2)/I.τ a)*t)-
          Real.exp (-(I.η bp*(∑ j, F j^2)/I.τ a)*t))) ∧
    (∀ i b, Tendsto (fun H : ℝ ↦ I.τ a*F i*K/(∑ j, F j^2)*
      (1-Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*H))) atTop
        (𝓝 (I.τ a*F i*K/(∑ j, F j^2)))) := by
  have hc (i : Fin N) (b : Fin n) := held_value_curve A C hk F b ht hC hD hΩ
    (fun j ↦ hzero j b) (fun w hw ↦ hK w hw b) i
  refine ⟨hc, ?_, ?_⟩
  · intro i bp bm; rw [hc i bp, hc i bm]; ring
  · intro i b
    exact held_curve_limit (A.learning_positive b) hΩ (A.horizon_positive a)

end
end MindFormal.A640Settings
