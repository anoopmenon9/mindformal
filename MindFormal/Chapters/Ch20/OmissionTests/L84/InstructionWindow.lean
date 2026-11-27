import MindFormal.Chapters.Ch20.OmissionTests.L84.InitialBox
import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedCase

set_option linter.style.header false

/-! The initial short instruction window on an actual physical native
run. Full writer bounds close its box; the native mode is never assigned. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def instructionWindow : ℝ := 1 / maskRate
def instructionOnly (t : ℝ) (i : Fin 6) : ℝ := if i = 4 then maskedQuestion t else 0

theorem instruction_window_positive : 0 < instructionWindow := by
  norm_num [instructionWindow,maskRate]

theorem instruction_only_bounds {t : ℝ} (ht : 0 ≤ t) (i : Fin 6) :
    0 ≤ instructionOnly t i ∧ instructionOnly t i ≤ 10 ^ 12 := by
  by_cases hi : i = 4
  · subst i
    simpa only [instructionOnly,ite_true,maskPeak] using
      ⟨(masked_question_bounds ht).1.le,(masked_question_bounds ht).2⟩
  · simp [instructionOnly,hi]

/-- During the whole first instruction window its competing load has
ample strict budget, despite its fast finite decay. -/
theorem instruction_window_load {t : ℝ} (ht : t ∈ Icc 0 instructionWindow) :
    2000000 ≤ maskedQuestion t := by
  have hv : 0 < maskRate := by norm_num [maskRate]
  have hvt : maskRate * t ≤ 1 := by
    have := (le_div_iff₀ hv).mp ht.2
    simpa [instructionWindow,mul_comm] using this
  have he : Real.exp (-1) ≤ Real.exp (-maskRate*t) := Real.exp_le_exp.mpr (by linarith)
  have hi : (1/3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three)
  have hQ : maskedQuestion t = maskPeak * Real.exp (-maskRate*t) := rfl
  rw [hQ]
  have hmul := mul_le_mul_of_nonneg_left (hi.le.trans he)
    (show 0 ≤ maskPeak by norm_num [maskPeak])
  norm_num [maskPeak] at hmul ⊢
  linarith

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (noise : ℝ)

/-- Primitive start/input identities and a priced innovation allowance
give the entire initial native-run box, at all closed-window times. The
trace rate is finite and positive; its contribution to III is retained. -/
theorem initial_instruction_box (G : PhysicalGlobalData 6 1 Unit Unit)
    (hdata : G.data = (exposureInstance hν hlam noise).drift)
    (hstart : G.state 0 = omissionStart)
    (hlamCap : (lam : ℝ) ≤ 10 ^ 15)
    (hinput : ∀ t ∈ Icc 0 instructionWindow, G.input t = instructionOnly t)
    (hnoise : ∀ t ∈ Icc 0 instructionWindow, ∀ j,
      |G.driver t.toNNReal j| ≤ 1 / 1000000) :
    ∀ t ∈ Icc 0 instructionWindow,
      InCorridorBox omissionStart 2 2 1 1 (G.state t) := by
  have hLam : 0 ≤ (lam : ℝ) := by exact_mod_cast hlam.le
  have hR (i : Fin 6) (l : Unit) : mindTrace (G.state 0) i l ≤ 2 := by
    rw [hstart]
    fin_cases i <;> norm_num [mindTrace,omissionStart,exposureState,exposureLevel]
  have hmodeRate (l : Unit) : G.data.rate l ≤ (lam : ℝ) := by
    rw [hdata]
    simp [exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  let Ureg : Set (Fin 6 → ℝ) := {u | (∀ i, 0 ≤ u i ∧ u i ≤ 10 ^ 12) ∧ u 5 = 0}
  have hU (t : ℝ) (ht : t ∈ Icc 0 instructionWindow) : G.input t ∈ Ureg := by
    rw [hinput t ht]
    exact ⟨instruction_only_bounds ht.1,by norm_num [instructionOnly]⟩
  have hKW (s : MindState (Fin 6) 1 Unit Unit)
      (hs : InCorridorBox (G.state 0) 2 2 1 1 s) (u q : Fin 6 → ℝ)
      (_hu : 0 ≤ u) (hreg : u ∈ Ureg) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i j : Fin 6) :
      |assembledDrift G.data u q s (.inl (i,j))| ≤ 10 ^ 15 := by
    rw [hdata]
    rw [hstart] at hs
    exact initial_writer_bound hν hlam noise s hs u q hreg.1 hq i j
  have hKv (s : MindState (Fin 6) 1 Unit Unit)
      (hs : InCorridorBox (G.state 0) 2 2 1 1 s) (u q : Fin 6 → ℝ)
      (_hu : 0 ≤ u) (hreg : u ∈ Ureg) (_hq : ∀ i, q i ∈ ({0,1} : Set ℝ))
      (i : Fin 6) (b : Fin 1) (a : Unit) :
      |assembledDrift G.data u q s (.inr (.inr (.inl (i,b,a))))| ≤ 24 * (lam : ℝ) + 24 := by
    rw [hdata]
    rw [hstart] at hs
    exact initial_value_bound hν hlam noise s hs u q hreg.2 i b a
  have hcW : (10 ^ 15 : ℝ) * instructionWindow + 1/1000000 < 1 := by
    norm_num [instructionWindow,maskRate]
  have hcv : (24 * (lam : ℝ) + 24) * instructionWindow + 1/1000000 < 1 := by
    norm_num [instructionWindow,maskRate]
    nlinarith
  have hcx (i : Fin 6) :
      max (mindActivity (G.state 0) i) (1-G.data.activity.g) + 2 * (1/1000000) ≤ 2 := by
    rw [hstart,hdata]
    fin_cases i <;> norm_num [mindActivity,omissionStart,exposureState,exposureLevel,
      exposureInstance,exposureData,omissionData,RationalMind.toInstance,EquationInstance.drift]
  have hb := G.box_closure (t1 := instructionWindow) (H := instructionWindow)
    (X := 2) (Xr := 2) (ρW := 1) (ρv := 1) (KW := 10 ^ 15)
    (Kv := 24 * (lam : ℝ) + 24) (ϖx := 1/1000000) (ϖW := 1/1000000) (ϖv := 1/1000000)
    (lam := (lam : ℝ)) (Ureg := Ureg) le_rfl le_rfl hR hmodeRate
    (by norm_num) (by positivity) hU hKW hKv
    (fun t ht i ↦ hnoise t ht _) (fun t ht i j ↦ hnoise t ht _)
    (fun t ht i b a ↦ hnoise t ht _) hcW hcv hcx
  intro t ht
  simpa only [hstart] using (hb t ht).1

end
end MindFormal.OmissionTests.L84
