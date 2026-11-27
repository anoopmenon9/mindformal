import MindFormal.Example.A595Carried.OmissionCalendar

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

def Calendar.K (C : Calendar) (P : Parameters) : ℝ := 4*P.m*C.ceiling
def Calendar.d (C : Calendar) : ℝ := (1+4*C.R)*Real.exp (-3*C.R)

theorem Calendar.K_pos (C : Calendar) (P : Parameters) : 0<C.K P := by
  have hN : (0 : ℝ)≤C.N := Nat.cast_nonneg _
  dsimp only [Calendar.K,Calendar.ceiling]
  nlinarith [P.m_pos,C.R_pos]

theorem Calendar.weights (C : Calendar) (P : Parameters) (hsmall : 3 * C.K P ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) C.ceiling, ∀ i j,
      |mindRelation ((reference P C.display).state t) i j| ≤ C.K P := by
  have hH : 0<C.ceiling := by
    have hN : (0 : ℝ)≤C.N := Nat.cast_nonneg _
    dsimp only [Calendar.ceiling]
    linarith [C.R_pos]
  have hh := reference_relation_cap P C.display ⟨C.ceiling,hH.le⟩ hH
    (by norm_num only [Nat.cast_ofNat,NNReal.coe_mk]; exact hsmall)
  exact fun t ht i j ↦ (hh t ht i j).le

theorem Calendar.practice_bounds (C : Calendar) (P : Parameters)
    (hsmall : 3 * C.K P ≤ 1) (hblank : 2 * C.K P ≤ 1 / 4) :
    PracticeBounds P C.display C.enter C.duration (C.K P) C.d (C.N*C.γ) := by
  have hK := C.K_pos P
  have ha : 0 ≤ C.enter := by linarith [C.enter_gt_one]
  have htotal : C.enter+C.duration ≤ C.ceiling := by
    dsimp only [Calendar.enter,Calendar.ceiling]
    linarith [C.duration_le]
  have hblank' := reference_blank_tail P C.display (a := 1) (t := 4*C.R)
    (by norm_num) (by linarith [C.R_pos]) hK.le
    (by simpa only [Nat.cast_ofNat] using hblank)
    (fun s hs ↦ C.blank (by simpa only [Calendar.enter] using hs))
    (fun s hs ↦ C.weights P hsmall s ⟨by linarith [hs.1],by
      dsimp only [Calendar.ceiling]
      linarith [hs.2,(Nat.cast_nonneg C.N : (0 : ℝ) ≤ C.N)]⟩)
  have hgap_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) C.duration) :
      1-C.display.input (C.enter+t) 0=FiniteGaps.frontMask C.N C.γ t := by
    rw [(C.practice ht).1]
    ring
  refine ⟨ha,C.duration_pos.le,⟨hK.le,by linarith⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [Calendar.d]
    positivity
  · exact mul_nonneg (Nat.cast_nonneg _) C.γ_pos.le
  · intro s hs i j
    exact C.weights P hsmall s ⟨ha.trans hs.1,hs.2.trans htotal⟩ i j
  · intro i
    have he : Real.exp (-(3/4)*(4*C.R))=Real.exp (-3*C.R) := by congr 1; ring
    have h := (hblank' i).1
    rw [he] at h
    change mindActivity ((reference P C.display).state (1+4*C.R)) i ≤ _
    dsimp only [Calendar.d]
    have hp := Real.exp_pos (-3*C.R)
    nlinarith [C.R_pos]
  · intro i
    have he : Real.exp (-(3/4)*(4*C.R))=Real.exp (-3*C.R) := by congr 1; ring
    simpa only [he,Calendar.enter,Calendar.d] using (hblank' i).2
  · intro t ht
    exact (C.practice ht).2
  · intro t ht
    apply (intervalIntegrable_congr (μ := volume) (f := FiniteGaps.frontMask C.N C.γ)
      (g := fun s ↦ 1-C.display.input (C.enter+s) 0) (by
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        exact (hgap_eq ⟨hs.1.le,hs.2.trans ht.2⟩).symm)).mp
    exact FiniteGaps.frontMask_interval C.N C.γ 0 t
  · intro t ht
    have he : (∫ s in (0 : ℝ)..t,1-C.display.input (C.enter+s) 0)=
        ∫ s in (0 : ℝ)..t,FiniteGaps.frontMask C.N C.γ s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hgap_eq ⟨hs.1,hs.2.trans ht.2⟩
    rw [he]
    exact FiniteGaps.integral_frontMask_le C.N C.γ_pos.le ht.1

end
end MindFormal.A595Carried.Omission
