import MindFormal.Example.A617Judgment.SequentialContrast
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open RetellingSeparation
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate

section General
variable {different boost : Bool} {r : Native different boost hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem contrast_error {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    |mindActivity (C.path.state t) 0 - mindActivity (C.path.state t) 1 -
      expConv 1 0 (fun s ↦ C.path.target 0 s - C.path.target 1 s) t| ≤ 4 / 1000000000 := by
  have h0 := C.convolution_error 0 ht
  have h1 := C.convolution_error 1 ht
  norm_num [mindActivity,start] at h0 h1
  change |mindActivity (C.path.state t) 0 - expConv 1 0 (C.path.target 0) t| ≤ _ at h0
  change |mindActivity (C.path.state t) 1 - expConv 1 0 (C.path.target 1) t| ≤ _ at h1
  have he := expConv_sub_exact (ν:=1) (x:=0) (y:=0)
    (C.path.target_integrable 0 ht.1) (C.path.target_integrable 1 ht.1)
  norm_num only [sub_zero] at he
  rw [← he]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,
    (abs_le.mp h1).1,(abs_le.mp h1).2]

theorem output_activity (i : Fin 5) (hi : i = 0 ∨ i = 1) :
    1 / 100000 ≤ mindActivity (C.path.state (11 / 5)) i := by
  have he := sharp_activity_bounds C.path i (by norm_num : (0 : ℝ) ≤ 11 / 5)
    (fun s hs ↦ C.noise _ _ (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (a:=1 / 10000) (b:=1) (fun s hs ↦ ⟨C.output_positive hs i hi,by
      have hb := (C.path.target_bounds i s).2
      rw [C.path_data] at hb
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,FiveContent.data] at hb
      linarith⟩)
  rw [C.nu,C.initial] at he
  have hz : mindActivity start i = 0 := by rcases hi with rfl | rfl <;> norm_num
      [mindActivity,start]
  rw [hz] at he
  norm_num [RedundantPrice.held] at he
  have hb : Real.exp (-(11 / 5 : ℝ)) ≤ 2 / 5 :=
    (Real.exp_le_exp.mpr (by norm_num : -(11 / 5 : ℝ) ≤ -1)).trans exp_neg_one_upper
  linarith [he.1]

theorem negative_margin {c : ℝ} (hc : c ≤ -1 / 200000)
    (ht : ∀ t ∈ Icc 0 (11 / 5 : ℝ), C.path.target 0 t - C.path.target 1 t ≤ c) :
    mindActivity (C.path.state (11 / 5)) 0 - mindActivity (C.path.state (11 / 5)) 1 <
      -1 / 1000000 := by
  have he := C.contrast_error (by norm_num : (11 / 5 : ℝ) ∈ Icc 0 (11 / 5 : ℝ))
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 11 / 5)
    (le_refl (0 : ℝ)) ((C.path.target_integrable 0 (by norm_num)).sub
      (C.path.target_integrable 1 (by norm_num))) (T':=fun _ ↦ c)
    intervalIntegrable_const ht
  rw [RedundantPrice.convolution_held (by norm_num)] at hm
  norm_num [RedundantPrice.held] at hm
  have hb : Real.exp (-(11 / 5 : ℝ)) ≤ 2 / 5 :=
    (Real.exp_le_exp.mpr (by norm_num : -(11 / 5 : ℝ) ≤ -1)).trans exp_neg_one_upper
  have h0 := (Real.exp_pos (-(11 / 5 : ℝ))).le
  nlinarith [(abs_le.mp he).2,mul_nonneg (sub_nonneg.mpr hc)
    (by linarith : 0 ≤ 1-Real.exp (-(11 / 5 : ℝ)))]
end General

section Different
variable {r : Native true false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem different_margin :
    1 / 10000 < mindActivity (C.path.state (11 / 5)) 0 -
      mindActivity (C.path.state (11 / 5)) 1 := by
  let f : ℝ → ℝ := fun s ↦ -7 / 5000 + Page.stepJump (11 / 10) (3 / 1250) s
  have hf : IntervalIntegrable f volume 0 (11 / 5) :=
    intervalIntegrable_const.add (Page.stepJump_integrable _ _ _ _)
  have ht : ∀ s ∈ Icc 0 (11 / 5 : ℝ), f s ≤ C.path.target 0 s - C.path.target 1 s := by
    intro s hs
    by_cases hcut : (11 / 10 : ℝ) < s
    · have hb := C.second_contrast ⟨hcut.le,hs.2⟩
      dsimp [f,Page.stepJump]
      rw [ite_eq_left hcut]
      linarith
    · have hb := C.first_contrast ⟨hs.1,le_of_not_gt hcut⟩
      simpa [f,Page.stepJump,hcut] using hb
  have hm := expConv_mono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 11 / 5)
    (le_refl (0 : ℝ)) hf ((C.path.target_integrable 0 (by norm_num)).sub
      (C.path.target_integrable 1 (by norm_num))) ht
  have hadd := expConv_add_exact (ν:=1) (x:=0) (y:=0)
    (f:=fun _ : ℝ ↦ -7 / 5000) intervalIntegrable_const
    (Page.stepJump_integrable (11 / 10) (3 / 1250) 0 (11 / 5))
  norm_num only [add_zero] at hadd
  change expConv 1 0 (fun s ↦ -7 / 5000 + Page.stepJump (11 / 10) (3 / 1250) s) (11 / 5) ≤ _ at hm
  simp only [neg_div] at hm hadd
  rw [hadd,RedundantPrice.convolution_held (by norm_num),
    Page.expConv_stepJump (by norm_num) (by norm_num) (by norm_num)] at hm
  norm_num [RedundantPrice.held] at hm
  have h2 : Real.exp (-(11 / 5 : ℝ)) = Real.exp (-(11 / 10 : ℝ))^2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h2] at hm
  have hb : Real.exp (-(11 / 10 : ℝ)) ≤ 2 / 5 :=
    (Real.exp_le_exp.mpr (by norm_num : -(11 / 10 : ℝ) ≤ -1)).trans exp_neg_one_upper
  have he := C.contrast_error (by norm_num : (11 / 5 : ℝ) ∈ Icc 0 (11 / 5 : ℝ))
  nlinarith [(abs_le.mp he).1,sq_nonneg (Real.exp (-(11 / 10 : ℝ))-2 / 5)]
end Different

section Same
variable {r : Native false false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem same_margin :
    1 / 1000000 < mindActivity (C.path.state (11 / 5)) 1 -
      mindActivity (C.path.state (11 / 5)) 0 := by
  have hh := C.negative_margin (c:= -1 / 10000) (by norm_num)
    (fun t ht ↦ C.same_contrast ht)
  linarith
end Same

section Boosted
variable {r : Native true true hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem boosted_margin :
    1 / 1000000 < mindActivity (C.path.state (11 / 5)) 1 -
      mindActivity (C.path.state (11 / 5)) 0 := by
  have hh := C.negative_margin (c:= -1 / 200000) (le_refl _)
    (fun t ht ↦ C.boosted_contrast ht)
  linarith
end Boosted

end PathCertificate

end
end MindFormal.A617Judgment.Sequential
