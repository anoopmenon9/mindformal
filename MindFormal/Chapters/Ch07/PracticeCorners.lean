import MindFormal.Chapters.Ch07.LogarithmicPractice
import MindFormal.Chapters.Ch07.ExtinctionWriter
import MindFormal.Chapters.Ch07.PracticeThresholds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Derive the held-pattern scalar clock from the full verified II row.
The logarithmic readings and threshold inversions are comparisons only. -/
namespace MindFormal.PracticeCorners
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem scalar {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i j : Fin N) (C x : Fin N → ℝ)
    (e m : ℝ) (z : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hCj : C j ≠ 0)
    (h_presence : ∀ w ∈ Icc 0 t, ∀ k, d.presence (mindTrace (R.realPath w).val k)=C k)
    (h_activity : ∀ w ∈ Icc 0 t, ∀ k, mindActivity (R.realPath w).val k=x k)
    (h_drive : ∀ w ∈ Icc 0 t, d.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)=e)
    (h_gain : ∀ w ∈ Icc 0 t, currentGain d (R.input w) (R.realPath w).val=m)
    (h_projection : ∀ w ∈ Icc 0 t, ∀ k, mindRelation (R.realPath w).val i k=z w*C k)
    (h_rate : m*(d.β*x i+(1-d.β)*(∑ k, C k*x k)) ≠ 0) :
    let rate := m*(d.β*x i+(1-d.β)*(∑ k, C k*x k))
    let root := m*((1-d.β)*e+d.β*x i)/rate
    z t=root+(z 0-root)*Real.exp (-rate*t) := by
  intro rate root
  have hs0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht⟩
  have hcont : ContinuousOn z (Icc 0 t) := by
    have hc : ContinuousOn (fun w ↦ mindRelation (R.realPath w).val i j/C j) (Icc 0 t) :=
      (((continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous).div_const _).continuousOn
    apply hc.congr
    intro w hw
    change z w = mindRelation (R.realPath w).val i j/C j
    rw [h_projection w hw]
    field_simp
  have hform w (hw : w ∈ Icc 0 t) :
      assembledDrift d (R.input w) (R.mode w) (R.realPath w).val (.inl (i,j))=
        C j*(rate*root-rate*z w) := by
    rw [parallel_row_drift d (R.input w) (R.mode w) (R.realPath w).val i (z w)
      (fun k ↦ by rw [h_projection w hw k,h_presence w hw k]) j]
    simp only [h_presence w hw,h_activity w hw,h_drive w hw,h_gain w hw,presenceLoad]
    have hrr : rate*root=m*((1-d.β)*e+d.β*x i) := by
      dsimp only [root]
      calc rate*(m*((1-d.β)*e+d.β*x i)/rate) =
          (m*((1-d.β)*e+d.β*x i)/rate)*rate := mul_comm _ _
        _ = _ := div_mul_cancel₀ _ h_rate
    rw [hrr]
    dsimp [rate]
    ring
  have heq : ∀ s ∈ Icc 0 t, z s=z 0+∫ w in (0:ℝ)..s, rate*root-rate*z w := by
    intro s hs
    have h := learningReference_relation R i j hs.1 (hs.2.trans hH)
    change mindRelation (R.realPath s).val i j = mindRelation (R.realPath 0).val i j +
      ∫ w in (0:ℝ)..s, assembledDrift d (R.input w) (R.mode w) (R.realPath w).val (.inl (i,j)) at h
    rw [h_projection s hs j,h_projection 0 hs0 j] at h
    have he : (∫ w in (0:ℝ)..s, assembledDrift d (R.input w) (R.mode w)
        (R.realPath w).val (.inl (i,j)))=
      C j*(∫ w in (0:ℝ)..s, rate*root-rate*z w) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro w hw
      exact hform w ⟨(uIcc_of_le hs.1 ▸ hw).1,
        (uIcc_of_le hs.1 ▸ hw).2.trans hs.2⟩
    rw [he] at h
    apply (mul_right_inj' hCj).mp
    nlinarith [h]
  have hsol := segment_linear ht z (fun _ ↦ rate) (fun _ ↦ rate*root) hcont
    (intervalIntegrable_const) (intervalIntegrable_const) heq
  have hexp (s : ℝ) : (∫ w in (0:ℝ)..s, rate)=rate*s := by simp;ring
  simp only [hexp] at hsol
  have hi : (∫ w in (0:ℝ)..t, Real.exp (rate*w)*(rate*root))=
      root*(Real.exp (rate*t)-1) := by
    have hd w : HasDerivAt (fun w ↦ root*Real.exp (rate*w))
        (Real.exp (rate*w)*(rate*root)) w := by
      convert (((hasDerivAt_id w).const_mul rate).exp.const_mul root) using 1 <;> first | rfl | (dsimp;ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hd w)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp;ring
  rw [hi] at hsol
  have hm : Real.exp (-(rate*t))*Real.exp (rate*t)=1 := by
    rw [← Real.exp_add]; simp
  calc z t = _ := hsol
    _ = root+(z 0-root)*Real.exp (-rate*t) := by
      rw [show -rate*t= -(rate*t) by ring]
      calc Real.exp (-(rate*t))*(z 0+root*(Real.exp (rate*t)-1)) =
          (z 0-root)*Real.exp (-(rate*t))+root*(Real.exp (-(rate*t))*Real.exp (rate*t)) := by ring
        _ = root+(z 0-root)*Real.exp (-(rate*t)) := by rw [hm];ring

end
end MindFormal.PracticeCorners
