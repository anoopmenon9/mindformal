import MindFormal.Chapters.Ch20.OmissionTests.L84.StoppedTailTargets

set_option linter.style.header false

/-! The stopped enclosure improves its own link budget. All six source
presences and all receiver activities, including the transient instruction,
pay the two complete writers. The value-dependent gain is constant in this
particular admitted family, but no actual value coordinate is frozen. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem stopped_write_improvement (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) {t b : ℝ}
    (hTt : instructionWindow ≤ t) (ht3 : t ≤ 3)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc 0 t, G.input u = instructionOnly u)
    (hnoise : ∀ u ∈ Icc 0 t, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hW : ∀ u ∈ Icc instructionWindow t, ∀ i j,
      |mindRelation (G.state u) i j - mindRelation omissionStart i j| ≤ 1)
    (hsmall : ∀ u ∈ Icc instructionWindow t, ∀ i : Fin 6,
      i ≠ 4 → G.x u i ≤ 1/100000) :
    ∀ i j, |mindRelation (G.state t) i j - mindRelation omissionStart i j| < 1/100 := by
  have ht : 0 ≤ t := instruction_window_positive.le.trans hTt
  have hbn : 0 ≤ b := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,ht⟩ (.inl (0,0)))
  have hb0 : b ≤ 1/1000000 := by norm_num at hb ⊢; linarith
  have hn0 := fun u hu j ↦ (hnoise u hu j).trans hb0
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ hn0 u hu (.inr (.inl i)))
  have hcap : (lam:ℝ) ≤ 10 ^ 15 := hLam.le
  obtain ⟨hq,hq4⟩ := stopped_tail_quiet hν hlam noise G hdata hstart hTt hcap
    hinput hn0 hW hsmall
  have hx0 (i : Fin 6) : G.x 0 i ≤ 1 := by
    change mindActivity (G.state 0) i ≤ 1
    rw [hstart]
    fin_cases i <;> norm_num [omissionStart,exposureState,mindActivity,exposureLevel]
  have hνeq : G.data.activity.ν = (ν:ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  have hrate : G.data.rate () = (10 ^ 15 : ℝ) := by
    rw [hdata]
    simpa [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift] using hLam
  have hβ : G.data.β = exposureBeta := by rw [hdata]; exact omission_beta hν hlam noise
  have hβ01 : G.data.β ∈ Icc (0:ℝ) 1 := by rw [hβ]; norm_num [exposureBeta]
  have hA := stopped_activity_integrals G ht ht3 hbn
    (fun u hu i ↦ (hphys u hu).1 i |>.2) hx0
    (fun u hu i ↦ hnoise u hu _) hq hq4
  have hνinv : 2/G.data.activity.ν ≤ 2/(10 ^ 60 : ℝ) := by
    rw [hνeq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hνlarge
  have hAi (i : Fin 6) : (∫ u in (0:ℝ)..t, G.x u i) ≤ 1 / 10 ^ 24 := by
    have h := hA i
    norm_num [instructionTail] at h hνinv hb ⊢
    linarith
  have hRj (j : Fin 6) :
      (∫ u in (0:ℝ)..t, mindTrace (G.state u) j ()) ≤ 3/(10 ^ 15 : ℝ) := by
    have hr := trace_integral_upper G j () le_rfl ht (by rw [hrate]; norm_num)
    have hr0 : mindTrace (G.state 0) j () ≤ 2 := by
      rw [hstart]
      fin_cases j <;> norm_num [omissionStart,exposureState,mindTrace,exposureLevel]
    have hrdiv := div_le_div_of_nonneg_right hr0 (show (0:ℝ) ≤ 10 ^ 15 by norm_num)
    rw [hrate] at hr
    have ha := hAi j
    norm_num at hrdiv ha ⊢
    linarith
  have hiBox := initial_instruction_box hν hlam noise G hdata hstart hcap
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTt⟩)
    (fun u hu j ↦ hn0 u ⟨hu.1,hu.2.trans hTt⟩ j)
  have hWabs (u : ℝ) (hu : u ∈ Icc 0 t) (i j : Fin 6) :
      |mindRelation (G.state u) i j| ≤ 10001 := by
    by_cases hp : u ≤ instructionWindow
    · exact (initial_box_rows _ (hiBox u ⟨hu.1,hp⟩)).1 i j
    · have hd := hW u ⟨le_of_not_ge hp,hu.2⟩ i j
      have hs := omission_start_relation i j
      have hadd := abs_add_le (mindRelation (G.state u) i j - mindRelation omissionStart i j)
        (mindRelation omissionStart i j)
      rw [sub_add_cancel] at hadd
      linarith
  have hdrive (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin 6) :
      |G.data.drive (G.input u i) (G.pulse u i) (mindValue (G.state u) i)| ≤
        (10 ^ 12 : ℝ) + 1 := by
    rw [hdata,omission_drive,hinput u hu]
    have hU := instruction_only_bounds hu.1 i
    rcases G.pulse_mem u i with h | h
    · rw [h,add_zero,abs_of_nonneg hU.1]
      linarith
    · simp only [Set.mem_singleton_iff] at h
      rw [h,abs_of_nonneg (by linarith : 0 ≤ instructionOnly u i + 1)]
      linarith
  have hgain (u : ℝ) : actualGain G u = 100000 := by
    unfold actualGain
    rw [hdata]
    exact omission_gain hν hlam noise _
  have hpres (u : ℝ) (j : Fin 6) : actualPresence G j u = mindTrace (G.state u) j () := by
    unfold actualPresence
    rw [hdata]
    exact omission_presence hν hlam noise _
  have hS (u : ℝ) (hu : u ∈ Icc 0 t) : ∑ k, G.x u k ≤ 12 := by
    calc
      _ ≤ ∑ _ : Fin 6, (2:ℝ) := Finset.sum_le_sum (fun i _ ↦ (hphys u hu).1 i |>.2)
      _ = _ := by norm_num
  intro i j
  let B := fun u ↦ 100000*((1-G.data.β)*((10 ^ 12 : ℝ)+1+10001*12)*
    mindTrace (G.state u) j ()+G.data.β*(2+10001)*G.x u i)
  have hB : IntervalIntegrable B volume 0 t :=
    (((trace_interval_integrable G j () 0 t).const_mul _).add
      ((activity_interval_integrable G i 0 t).const_mul _)).const_mul _
  have hbound (u : ℝ) (hu : u ∈ Icc 0 t) :
      |assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i,j))| ≤ B u :=
    actual_writer_abs_bill G i j () hβ01 (by norm_num) (hgain u) (hpres u j)
      (by norm_num) (hWabs u hu i) (hS u hu) (hdrive u hu i) ((hphys u hu).2 j).2
  have hno := hnoise t ⟨ht,le_rfl⟩ (.inl (i,j))
  have hno' : |G.driver t.toNNReal (.inl (i,j))-G.driver (0:ℝ).toNNReal (.inl (i,j))| ≤ b := by
    simpa only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] using hno
  have hm := actual_relation_integral_bill G i j B le_rfl ht hB hbound hno'
  have hI := integrated_writer_bill G i j () hβ01 (by norm_num : (0:ℝ) ≤ 100000)
    (by norm_num : (0:ℝ) ≤ (10 ^ 12 : ℝ)+1+10001*12)
    (by norm_num : (0:ℝ) ≤ 2+10001) (hRj j) (hAi i)
  change (∫ u in (0:ℝ)..t, B u) ≤ _ at hI
  rw [hβ] at hI
  rw [hstart] at hm
  norm_num [exposureBeta] at hI hb ⊢
  linarith

end
end MindFormal.OmissionTests.L84
