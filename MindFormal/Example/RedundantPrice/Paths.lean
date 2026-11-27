import MindFormal.Example.RedundantPrice.Certificate
import MindFormal.Example.RedundantPrice.Targets
import MindFormal.Run.RedundantPrice.Convolution

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The full box is established before the cue bound is derived. The comparison
retains its live cue feedback and every native pulse, link and value writer. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {ε : ℝ} (hε : 0 < ε) (expanded : Bool)
  (R : PhysicalGlobalData 13 2 Unit Unit)
  (hdata : R.data=(mind ε).drift) (hstart : R.state 0=start.val)
  (hb : ∀ t ∈ Icc (0:ℝ) horizon,InCorridorBox start.val 1 1 (30*ε) (4/5) (R.state t))
  (hn : ∀ t ∈ Icc (0:ℝ) horizon,∀ c,|R.driver t.toNNReal c| ≤ ε)
  (hu : ∀ t ∈ Icc (0:ℝ) horizon,R.input t=presentation expanded none)

include hε hdata hstart hb hn hu in
/-- All 26 value coordinates continue moving; pre-test surprise is at most 105/4. -/
theorem values_refined (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) (b : Fin 2) :
    |mindValue (R.state t) i b ()-mindValue start.val i b ()| ≤ 159*ε := by
  have hc := R.coord_bound (.inr (.inr (.inl (i,b,())))) rfl ht.1
    (K := (105/2)*ε) (by
      intro s hs
      have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1.le,hs.2.le.trans ht.2⟩
      obtain ⟨hx,hr,_,hv⟩ := box_coefficients ε _ (hb s hsH)
      rw [hdata]
      have hp (c : Fin 2) : |R.input s (if c=0 then 11 else 12)| ≤ 1/4 := by
        rw [hu s hsH]
        fin_cases c <;> norm_num [presentation]
      have hh := value_bound hε _ hx hr hv (R.input s) (R.pulse s) (1/4) hp i b
      linarith)
  rw [hstart] at hc
  change |mindValue (R.state t) i b ()-mindValue start.val i b ()| ≤ _ at hc
  have hh := hn t ht (.inr (.inr (.inl (i,b,()))))
  have ht3 : t < 3 := ht.2.trans_lt horizon_lt_three
  nlinarith

include hε hdata hb hu in
theorem actual_target_error (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) :
    |R.target i t-baseTarget expanded (mindActivity (R.state t) 2) i| ≤ 11032*ε := by
  obtain ⟨hx,hr,hW,_⟩ := box_coefficients ε _ (hb t ht)
  have he := target_error hε _ hx hr hW (R.input t) (R.pulse t)
    (R.input_nonneg t) (R.pulse_mem t) i
  change |normalizedTarget _ _ (assembledInputs _ _ _ _) _ - _| ≤ _
  rw [hdata]
  rw [show (mind ε).drift.activity.σ=(1/2:ℝ) by
    norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data],
    show (mind ε).drift.activity.g=(1/20:ℝ) by
      norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]]
  simpa only [hu t ht,baseTarget] using he

include hdata in
theorem actual_rate : R.data.activity.ν=1 := by
  rw [hdata]; norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]

include hε hdata hstart hb hn hu in
/-- No cue corridor is assumed. Its strict faces follow from the already closed box. -/
theorem cue_interval (hsmall : ε ≤ 1/10000000) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) horizon) :
    mindActivity (R.state t) 2 ∈ Icc (17/100:ℝ) (31/100) := by
  have he := activity_bounds R (2:Fin 13) ht.1
    (δ := ε) (a := 2/9-1/20-11032*ε) (b := 2/6-1/20+11032*ε)
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans ht.2⟩ _) (by
      intro s hs
      have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1,hs.2.trans ht.2⟩
      have hc := coarse_cue expanded ((box_coefficients ε _ (hb s hsH)).1 2)
      have hh := actual_target_error hε expanded R hdata hb hu s hsH 2
      exact ⟨by linarith [(abs_le.mp hh).1,hc.1],by linarith [(abs_le.mp hh).2,hc.2]⟩)
  rw [actual_rate R hdata,hstart] at he
  norm_num [start,mindActivity,held] at he
  have hp := (Real.exp_pos (-t)).le
  have hq : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  change (17/100:ℝ) ≤ R.state t (.inr (.inl 2)) ∧
    R.state t (.inr (.inl 2)) ≤ 31/100
  constructor <;> nlinarith [he.1,he.2]

include hε hdata hstart hb hn hu in
/-- Both output paths stay strictly above the reflecting floor. -/
theorem output_positive (hsmall : ε ≤ 1/10000000) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) horizon) (i : Fin 13) (hi : i=0 ∨ i=1) :
    0 < mindActivity (R.state t) i := by
  have he := activity_bounds R i ht.1 (δ := ε) (a := 1/9-1/20-11032*ε) (b := 1)
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans ht.2⟩ _) (by
      intro s hs
      have hsH : s ∈ Icc (0:ℝ) horizon := ⟨hs.1,hs.2.trans ht.2⟩
      have hx := (box_coefficients ε _ (hb s hsH)).1 2
      have hf := base_formula expanded hx
      have hp := base_pool_bounds expanded hx
      have hp0 : 0 < basePool expanded (mindActivity (R.state s) 2) := by linarith [hp.1]
      have hl : 1/9 ≤ 1/basePool expanded (mindActivity (R.state s) 2) :=
        (le_div_iff₀ hp0).mpr (by linarith [hp.2])
      have hh := actual_target_error hε expanded R hdata hb hu s hsH i
      have hlow : 1/9-1/20 ≤ baseTarget expanded (mindActivity (R.state s) 2) i := by
        rcases hi with rfl | rfl
        · rw [hf.1]; linarith
        · rw [hf.2.1]
          have hm : 1/basePool expanded (mindActivity (R.state s) 2) ≤
              (2+mindActivity (R.state s) 2)/basePool expanded (mindActivity (R.state s) 2) :=
            div_le_div_of_nonneg_right (by linarith [hx.1]) hp0.le
          linarith
      exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(R.target_bounds i s).2,
        R.data.activity.g_pos]⟩)
  rw [actual_rate R hdata,hstart] at he
  have hx0 : mindActivity start.val i=1/5 := by
    rcases hi with rfl | rfl <;> norm_num [start,mindActivity]
  rw [hx0] at he
  dsimp [held] at he
  norm_num at he
  have hp := (Real.exp_pos (-t)).le
  have hq : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  nlinarith [he.1]

end
end MindFormal.RedundantPrice
