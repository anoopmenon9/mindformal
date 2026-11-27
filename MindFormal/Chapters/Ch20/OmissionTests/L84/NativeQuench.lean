import MindFormal.Chapters.Ch20.OmissionTests.L84.PairedWorlds

set_option linter.style.header false

/-! Native initial quenching in the stopping world. The zero target is
derived from the whole pool and the actual binary pulse, rather than
postulated as a quiet trajectory. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

theorem initial_instruction_target (s : MindState (Fin 6) 1 Unit Unit)
    (hs : InCorridorBox omissionStart 2 2 1 1 s)
    (q : Fin 6 → ℝ) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 instructionWindow) (i : Fin 6) (hi : i ≠ 4) :
    normalizedTarget (exposureInstance hν hlam noise).drift.activity.σ
      (exposureInstance hν hlam noise).drift.activity.g
      (assembledInputs (exposureInstance hν hlam noise).drift (instructionOnly t) q s) i = 0 := by
  obtain ⟨hW,hS,_⟩ := initial_box_rows s hs
  have hq01 (j : Fin 6) : 0 ≤ q j ∧ q j ≤ 1 := by
    rcases hq j with h | h
    · rw [h]; norm_num
    · simp only [Set.mem_singleton_iff] at h
      rw [h]; norm_num
  have he4 : instructionOnly t 4 + q 4 = maskedQuestion t + q 4 := by
    simp [instructionOnly]
  have he : instructionOnly t i + q i ≤ 1 := by
    simpa only [instructionOnly,hi,ite_false,zero_add] using (hq01 i).2
  have hr (j : Fin 6) : 0 ≤ (1/100000:ℝ) * mindTrace s j () :=
    mul_nonneg (by norm_num) (hs.2.1 j ()).1
  have hri : (1/100000:ℝ) * mindTrace s i () ≤ 1 := by
    linarith [(hs.2.1 i ()).2]
  have hQ : 2000000 ≤ maskedQuestion t + q 4 := by
    linarith [instruction_window_load ht,(hq01 4).1]
  rw [omission_inputs]
  have hσ : (exposureInstance hν hlam noise).drift.activity.σ = 100 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  have hg : (exposureInstance hν hlam noise).drift.activity.g = 1/10 := by
    norm_num [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift]
  rw [hσ,hg]
  apply instruction_quench_from_rows (mindRelation s) (mindActivity s)
    (fun j ↦ instructionOnly t j + q j) (fun j ↦ (1/100000:ℝ) * mindTrace s j ()) i
    (M := 10001) (S := 12) (E := 1) (R := 1)
    (Q := maskedQuestion t + q 4) (by norm_num) (by norm_num) (by norm_num)
    hW (fun j ↦ (hs.1 j).1) hS he4 (hr 4) he hri (by norm_num)
  exact instruction_initial_margin hQ

/-- The initial full-box certificate actually implies suppression of
all five contents other than the instruction on the native run. -/
theorem native_instruction_quench (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    (hinput : ∀ t ∈ Icc 0 instructionWindow, G.input t = instructionOnly t)
    (hnoise : ∀ t ∈ Icc 0 instructionWindow, ∀ j,
      |G.driver t.toNNReal j| ≤ 1 / 1000000) :
    ∀ t ∈ Icc 0 instructionWindow, ∀ i : Fin 6, i ≠ 4 → G.target i t = 0 := by
  have hb := initial_instruction_box hν hlam noise G hdata hstart hlamCap hinput hnoise
  intro t ht i hi
  unfold PhysicalGlobalData.target
  rw [hdata,hinput t ht]
  exact initial_instruction_target hν hlam noise _ (hb t ht) _ (G.pulse_mem t) ht i hi

/-- A finite, explicitly large activity rate has time to remove the
entering cue inside the short instruction window. -/
theorem instruction_window_exp_bound (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) :
    Real.exp (-(ν:ℝ) * instructionWindow) ≤ 1 / 10 ^ 20 := by
  have hpos : 0 < (ν:ℝ) * instructionWindow :=
    mul_pos (by linarith) instruction_window_positive
  have he := Real.add_one_le_exp ((ν:ℝ) * instructionWindow)
  have hden : (10 ^ 20 : ℝ) ≤ Real.exp ((ν:ℝ) * instructionWindow) := by
    norm_num [instructionWindow,maskRate] at hpos he ⊢
    nlinarith
  rw [neg_mul,Real.exp_neg]
  simpa only [one_div] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10 ^ 20) hden)

/-- Every suppressed content is small at the end, with its original
innovation allowance still present. No activity coordinate is frozen. -/
theorem native_instruction_end (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart) (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ))
    (hinput : ∀ t ∈ Icc 0 instructionWindow, G.input t = instructionOnly t)
    (hnoise : ∀ t ∈ Icc 0 instructionWindow, ∀ j,
      |G.driver t.toNNReal j| ≤ 1 / 1000000) :
    ∀ i : Fin 6, i ≠ 4 → G.x instructionWindow i ≤ 1 / 100000 := by
  have hq := native_instruction_quench hν hlam noise G hdata hstart hlamCap hinput hnoise
  intro i hi
  have hb := (omission_activity_read_bounds G i le_rfl instruction_window_positive.le
    (fun t ht ↦ hnoise t ht _)
    (fun t ht ↦ by rw [hq t ht i hi]; exact ⟨le_rfl,le_rfl⟩)).2
  have hx0 : G.x 0 i ≤ 1 := by
    change mindActivity (G.state 0) i ≤ 1
    rw [hstart]
    fin_cases i <;> norm_num [omissionStart,exposureState,mindActivity,exposureLevel]
  have hm := referenceActivity_start_mono (ν := (ν:ℝ)) (c := 0)
    (t := instructionWindow) hx0
  have hνeq : G.data.activity.ν = (ν:ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  rw [hνeq] at hb
  have he := instruction_window_exp_bound hνlarge
  simp only [referenceActivity,sub_zero,zero_add,one_mul,neg_mul] at hm hb
  rw [neg_mul] at he
  norm_num at hb ⊢
  linarith

end
end MindFormal.OmissionTests.L84
