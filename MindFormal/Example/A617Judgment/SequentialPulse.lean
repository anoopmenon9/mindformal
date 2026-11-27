import MindFormal.Example.A617Judgment.SequentialPath
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate

section General
variable {different boost : Bool} {r : Native different boost hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem convolution_error (i : Fin 5) {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    |mindActivity (C.path.state t) i - expConv 1 (mindActivity start i) (C.path.target i) t| ≤
      2 / 1000000000 := by
  have he := C.path.activity_near_targetConv i
    (fun s hs ↦ C.noise _ _ (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2))) t ⟨ht.1,le_rfl⟩
  unfold SharpPath.targetConv at he
  rw [C.nu,C.initial] at he
  convert he using 1 ; ring

theorem scalar_upper (i : Fin 5) (hi : i ≠ 4) {t : ℝ}
    (ht : t ∈ Icc 0 (11 / 5 : ℝ)) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 t)
    (hc : ∀ s ∈ Icc 0 t, C.path.target i s ≤ f s) :
    mindActivity (C.path.state t) i ≤ expConv 1 0 f t + 2 / 1000000000 := by
  have he := C.convolution_error i ht
  have hz : mindActivity start i = 0 := by simp [mindActivity,start,hi]
  rw [hz] at he
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) ht.1 (le_refl (0 : ℝ))
    (C.path.target_integrable i ht.1) hf hc
  linarith [(abs_le.mp he).2]

theorem scalar_lower (i : Fin 5) (hi : i ≠ 4) {t : ℝ}
    (ht : t ∈ Icc 0 (11 / 5 : ℝ)) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 t)
    (hc : ∀ s ∈ Icc 0 t, f s ≤ C.path.target i s) :
    expConv 1 0 f t - 2 / 1000000000 ≤ mindActivity (C.path.state t) i := by
  have he := C.convolution_error i ht
  have hz : mindActivity start i = 0 := by simp [mindActivity,start,hi]
  rw [hz] at he
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) ht.1 (le_refl (0 : ℝ))
    hf (C.path.target_integrable i ht.1) hc
  linarith [(abs_le.mp he).1]
end General

section Baseline
variable {different : Bool} {r : Native different false hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem first_slot3 {t : ℝ} (ht : t ∈ Icc 0 (11 / 10 : ℝ)) :
    mindActivity (C.path.state t) 3 ≤ 1 / 100000000 := by
  have htH : t ∈ Icc 0 (11 / 5 : ℝ) := ⟨ht.1,by linarith [ht.2]⟩
  have hh := C.zero_start_upper 3 (by decide) htH (cap:=0) (le_refl 0) (by
    intro s hs
    have hsH : s ∈ Icc 0 (11 / 5 : ℝ) := ⟨hs.1,hs.2.trans htH.2⟩
    have hb := C.slot3_target hsH
    have hk : stage s = 0 ∨ stage s = 1 := by
      unfold stage
      split_ifs <;> norm_num <;> linarith [hs.2,ht.2]
    rcases hk with hk | hk <;> simpa [slot3Cap,hk] using hb)
  linarith

end Baseline

section Same
variable {r : Native false false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem same_slot2 {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    mindActivity (C.path.state t) 2 ≤ 157 / 50000 := by
  have hh := C.scalar_upper 2 (by decide) ht (pulse 1 (47 / 10000))
    (pulse_integrable _ _ _) (by
      intro s hs
      have hb := C.slot2_target ⟨hs.1,hs.2.trans ht.2⟩
      by_cases hs1 : (1 : ℝ) < s
      · have hk : stage s ≠ 0 := by
          unfold stage
          split_ifs <;> (solve | norm_num | linarith)
        simpa [pulse,Page.stepJump,hs1,slot2Cap,hk] using hb
      · have hk : (slot2Cap false false (stage s) : ℝ) ≤ 47 / 10000 := by
          unfold slot2Cap; split_ifs <;> norm_num
        simpa [pulse,Page.stepJump,hs1] using hb.trans hk)
  have hb := pulse_convolution_le (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 47 / 10000) ht.1
  nlinarith [exp_neg_one_lower]

end Same

section Different
variable {r : Native true false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem retained_slot2 {t : ℝ} (ht : t ∈ Icc (11 / 10) (11 / 5 : ℝ)) :
    31 / 2500 ≤ mindActivity (C.path.state t) 2 := by
  have htH : t ∈ Icc 0 (11 / 5 : ℝ) := ⟨by linarith [ht.1],ht.2⟩
  have hh := C.scalar_lower 2 (by decide) htH (pulse (9 / 10) (1 / 10))
    (pulse_integrable _ _ _) (by
      intro s hs
      by_cases hs9 : (9 / 10 : ℝ) < s
      · simpa [pulse,Page.stepJump,hs9] using (C.path.target_bounds 2 s).1
      · have hs1 : s < 1 := by linarith
        have hk : stage s = 0 := by simp [stage,hs1]
        have hf := fine_checked.1
        rw [← hk] at hf
        have hb := (C.fine_target ⟨hs.1,hs.2.trans ht.2⟩ hf).1
        simpa [pulse,Page.stepJump,hs9] using hb)
  rw [pulse_convolution (by norm_num) htH.1,ite_eq_left (by linarith [ht.1] : (9 / 10 : ℝ) < t)]
      at hh
  have he : Real.exp (-t) = Real.exp (-(t-9 / 10)) * Real.exp (-(9 / 10 : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he] at hh
  have htail : (1 / 4 : ℝ) ≤ Real.exp (-(t-9 / 10)) :=
    exp_neg_thirteen_tenths.trans (Real.exp_le_exp.mpr (by linarith [ht.2]))
  have hsettle : 1 / 2 ≤ 1 - Real.exp (-(9 / 10 : ℝ)) := by
    linarith [exp_neg_nine_tenths]
  nlinarith [mul_le_mul htail hsettle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Real.exp_pos (-(t-9 / 10))).le]

end Different

end PathCertificate

end
end MindFormal.A617Judgment.Sequential
