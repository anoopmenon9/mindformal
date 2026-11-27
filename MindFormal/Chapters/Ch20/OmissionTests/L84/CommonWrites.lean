import MindFormal.Chapters.Ch20.OmissionTests.L84.CommonIntegrals

set_option linter.style.header false

/-! Both full writers preserve the cut-time learned separation across
the common rest. Every receiver activity and source presence is integrated
from the original carried state at time three. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem common_write_improvement (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (B : Fin 6 → Fin 6 → ℝ) (hB : ∀ i j, |B i j| ≤ 10000)
    (hcol : ∀ i, B i 4 = 0)
    (hB3 : ∀ i j, |mindRelation (G.state 3) i j - B i j| ≤ 1 / 100)
    {t b : ℝ} (hTt : 3 + instructionWindow ≤ t) (ht4 : t ≤ 4)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15)
    (hb : b ≤ 1 / 10 ^ 60)
    (hinput : ∀ u ∈ Icc (3 : ℝ) t, G.input u = instructionOnly (u - 3))
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t, ∀ j, |G.driver u.toNNReal j| ≤ b)
    (hW : ∀ u ∈ Icc (3 + instructionWindow) t, ∀ i j,
      |mindRelation (G.state u) i j - B i j| ≤ 1)
    (hsmall : ∀ u ∈ Icc (3 + instructionWindow) t, ∀ i : Fin 6,
      i ≠ 4 → G.x u i ≤ 1 / 100000) :
    ∀ i j, |mindRelation (G.state t) i j - B i j| < 1 / 50 := by
  have ht3 : 3 ≤ t := by linarith [instruction_window_positive]
  have ht : 0 ≤ t := by linarith
  have hbn : 0 ≤ b := (abs_nonneg _).trans (hnoise 0 ⟨le_rfl,ht⟩ (.inl (0,0)))
  have hb0 : b ≤ 1 / 1000000 := by norm_num at hb ⊢; linarith
  have hphys := omission_activity_trace_box hν hlam noise G hdata hstart
    (fun u hu i ↦ (hnoise u hu _).trans hb0)
  obtain ⟨hq,hq4⟩ := common_tail_targets hν hlam noise G hdata hstart B hB hcol hB3 hTt hb
    hinput hnoise hW hsmall
  have hνeq : G.data.activity.ν = (ν : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  have hrate : G.data.rate () = (10 ^ 15 : ℝ) := by
    rw [hdata]
    simpa [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift] using hLam
  have hβ : G.data.β = exposureBeta := by rw [hdata]; exact omission_beta hν hlam noise
  have hβ01 : G.data.β ∈ Icc (0 : ℝ) 1 := by rw [hβ]; norm_num [exposureBeta]
  have hA := common_activity_integrals G ht3 ht4 hbn
    (fun u hu i ↦ (hphys u ⟨by linarith [hu.1],hu.2⟩).1 i |>.2)
    (fun u hu i ↦ hnoise u hu _) hq hq4
  have hνinv : 2/G.data.activity.ν ≤ 2/(10 ^ 60 : ℝ) := by
    rw [hνeq]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hνlarge
  have hAi (i : Fin 6) : (∫ u in (3 : ℝ)..t, G.x u i) ≤ 1/10^24 := by
    have h := hA i
    norm_num [instructionTail] at h hνinv hb ⊢
    linarith
  have hRj (j : Fin 6) :
      (∫ u in (3 : ℝ)..t, mindTrace (G.state u) j ()) ≤ 3/(10 ^ 15 : ℝ) := by
    have hr := trace_integral_upper G j () (by norm_num) ht3 (by rw [hrate]; norm_num)
    have hr0 := (hphys 3 ⟨by norm_num,ht3⟩).2 j |>.2
    have hrdiv := div_le_div_of_nonneg_right hr0 (show (0 : ℝ) ≤ 10 ^ 15 by norm_num)
    rw [hrate] at hr
    have ha := hAi j
    norm_num at hrdiv ha ⊢
    linarith
  have hinit := common_window_closed hν hlam noise G hdata B hB hB3 hb
    (fun u hu ↦ hphys u ⟨by linarith [hu.1],hu.2.trans hTt⟩)
    (fun u hu ↦ hinput u ⟨hu.1,hu.2.trans hTt⟩)
    (fun u hu j ↦ hnoise u ⟨hu.1,hu.2.trans hTt⟩ j)
  have hWabs (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) (i j : Fin 6) :
      |mindRelation (G.state u) i j| ≤ 10001 := by
    have hd : |mindRelation (G.state u) i j - B i j| ≤ 1 := by
      by_cases hp : u ≤ 3 + instructionWindow
      · exact (hinit u ⟨hu.1,hp⟩ i j).trans (by norm_num)
      · exact hW u ⟨le_of_not_ge hp,hu.2⟩ i j
    have ha := abs_add_le (mindRelation (G.state u) i j - B i j) (B i j)
    rw [sub_add_cancel] at ha
    linarith [hB i j]
  have hdrive (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) (i : Fin 6) :
      |G.data.drive (G.input u i) (G.pulse u i) (mindValue (G.state u) i)| ≤
        (10 ^ 12 : ℝ)+1 := by
    rw [hdata,omission_drive,hinput u hu]
    have hU := instruction_only_bounds (show 0 ≤ u-3 by linarith [hu.1]) i
    rcases G.pulse_mem u i with h | h
    · rw [h,add_zero,abs_of_nonneg hU.1]
      linarith
    · simp only [Set.mem_singleton_iff] at h
      rw [h,abs_of_nonneg (by linarith : 0 ≤ instructionOnly (u - 3) i+1)]
      linarith
  have hgain (u : ℝ) : actualGain G u = 100000 := by
    unfold actualGain
    rw [hdata]
    exact omission_gain hν hlam noise _
  have hpres (u : ℝ) (j : Fin 6) : actualPresence G j u = mindTrace (G.state u) j () := by
    unfold actualPresence
    rw [hdata]
    exact omission_presence hν hlam noise _
  have hS (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) : ∑ k, G.x u k ≤ 12 := by
    calc
      _ ≤ ∑ _ : Fin 6, (2 : ℝ) := Finset.sum_le_sum (fun i _ ↦
        (hphys u ⟨by linarith [hu.1],hu.2⟩).1 i |>.2)
      _ = _ := by norm_num
  intro i j
  let F := fun u ↦ 100000*((1-G.data.β)*((10 ^ 12 : ℝ)+1+10001*12)*
    mindTrace (G.state u) j ()+G.data.β*(2+10001)*G.x u i)
  have hF : IntervalIntegrable F volume 3 t :=
    (((trace_interval_integrable G j () 3 t).const_mul _).add
      ((activity_interval_integrable G i 3 t).const_mul _)).const_mul _
  have hbound (u : ℝ) (hu : u ∈ Icc (3 : ℝ) t) :
      |assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inl (i,j))| ≤ F u :=
    actual_writer_abs_bill G i j () hβ01 (by norm_num) (hgain u) (hpres u j)
      (by norm_num) (hWabs u hu i) (hS u hu) (hdrive u hu i)
      ((hphys u ⟨by linarith [hu.1],hu.2⟩).2 j).2
  have hno' : |G.driver t.toNNReal (.inl (i,j))-
      G.driver (3 : ℝ).toNNReal (.inl (i,j))| ≤ 2*b := by
    have hn := hnoise t ⟨ht,le_rfl⟩ (.inl (i,j))
    have hn3 := hnoise 3 ⟨by norm_num,ht3⟩ (.inl (i,j))
    linarith [abs_sub (G.driver t.toNNReal (.inl (i,j)))
      (G.driver (3 : ℝ).toNNReal (.inl (i,j)))]
  have hm := actual_relation_integral_bill G i j F (by norm_num) ht3 hF hbound hno'
  have hI := integrated_writer_bill G i j () hβ01 (by norm_num : (0 : ℝ) ≤ 100000)
    (by norm_num : (0 : ℝ) ≤ (10 ^ 12 : ℝ)+1+10001*12)
    (by norm_num : (0 : ℝ) ≤ 2+10001) (hRj j) (hAi i)
  change (∫ u in (3 : ℝ)..t, F u) ≤ _ at hI
  rw [hβ] at hI
  have ha := abs_add_le (mindRelation (G.state t) i j-mindRelation (G.state 3) i j)
    (mindRelation (G.state 3) i j - B i j)
  rw [sub_add_sub_cancel] at ha
  have hs := hB3 i j
  norm_num [exposureBeta] at hI hb hs ⊢
  linarith

end
end MindFormal.OmissionTests.L84
