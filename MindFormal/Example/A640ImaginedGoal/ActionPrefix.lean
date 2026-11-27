import MindFormal.Example.A640ImaginedGoal.Clocks
import MindFormal.Example.A640ImaginedGoal.Signals
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native false hε hs hh hh1 hB}

theorem preact_field (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial false h)
    (H : ℝ≥0) (hH1 : (H : ℝ) < 1) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hu : (complete L).observed.input t.toNNReal ω () = before false) :
    assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t) =
      field false strength (before false) (onlyPulse 0) (R.path.state t) := by
  rw [sharp_field L R t, R.input, hu, R.mode]
  have hm := mode_during_focus L H ω (initial_focus L H ω R he)
    (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    (show (0 : ℝ) ≤ (t.toNNReal : ℝ) from t.toNNReal.coe_nonneg)
    (by
      change (t.toNNReal : ℝ) < (0 : ℝ) + 1
      rw [Real.toNNReal_of_nonneg ht.1]
      change t < (0 : ℝ) + 1
      linarith [ht.2])
  rw [hm]
  simp only [Bool.false_eq_true, ite_false]

theorem actual_slope_bound (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (H : ℝ≥0) (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) : |actualSlope R t| ≤ 240 := by
  have hx := abs_le.mp (sharp_bound L R hs3 H hbox t ht (.inr (.inl 1)))
  have hv := abs_le.mp (sharp_bound L R hs3 H hbox t ht
    (.inr (.inr (.inl (1, 0, ())))))
  have hw := abs_le.mp (sharp_bound L R hs3 H hbox t ht
    (.inr (.inr (.inl (1, 1, ())))))
  dsimp only [actualSlope, outputScore, mindActivity, mindValue]
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hv.1, hv.2, hw.1, hw.2]

def scoreLo (k : Fin 2) : ℝ := if k = 0 then 65 / 1000 else -1000
def scoreHi (k : Fin 2) : ℝ := if k = 0 then 76 / 1000 else -(3 / 100)
def goalLo (k : Fin 2) : ℝ := if k = 0 then -200 else 1 / 50
def goalHi (k : Fin 2) : ℝ := if k = 0 then -(1 / 5) else 200

theorem preact_scores {k : Fin 2}
    {r : Native false hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) {ω : Ω} (R : SharpRealization (complete L) () ω)
    (he : r.path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), ActionSafe (R.path.state t))
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hu : ∀ s ∈ Ioo 0 t, (complete L).observed.input s.toNNReal ω () = before false) :
    3 / 20 + scoreLo k * t - 6 / 5 * b ≤ outputScore (R.path.state t) 1 ∧
      outputScore (R.path.state t) 1 ≤ 3 / 20 + scoreHi k * t + 6 / 5 * b := by
  have hbnd := score_between L R (arm_bounds k).2 he H hH b hb1 hbox hn ht
    (lo := scoreLo k) (hi := scoreHi k) (by
      intro s hs'
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
      have hs0 := hsafe s hsH
      have hsl : actualSlope R s = outputSlope (arm k) (R.path.state s) := by
        unfold actualSlope outputSlope
        rw [preact_field L R he H (by linarith) hsH (hu s hs')]
      have hcoarse := abs_le.mp (actual_slope_bound L R (arm_bounds k).2 H hbox hsH)
      fin_cases k
      · rw [hsl]
        exact ⟨hs0.1.le, hs0.2.1.le⟩
      · exact ⟨by norm_num [scoreLo]; linarith [hcoarse.1], by
          rw [hsl]
          exact hs0.2.2.1.le⟩)
  rw [sharp_initial L R he] at hbnd
  have hz : outputScore (initial false h) 1 = 3 / 20 := by
    norm_num [outputScore, mindActivity, mindValue, initial]
  simpa only [hz] using hbnd

theorem preact_goals {k : Fin 2}
    {r : Native false hε (arm_bounds k).1 hh hh1 hB}
    (L : r.Regulator) {ω : Ω} (R : SharpRealization (complete L) () ω)
    (he : r.path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), ActionSafe (R.path.state t))
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hu : ∀ s ∈ Ioo 0 t, (complete L).observed.input s.toNNReal ω () = before false) :
    2 / 5 + goalLo k * t - b ≤ mindActivity (R.path.state t) 0 ∧
      mindActivity (R.path.state t) 0 ≤ 2 / 5 + goalHi k * t + b := by
  have hbnd := coordinate_between L R (arm_bounds k).2 he H hH b hb1 hbox hn ht
    (.inr (.inl 0)) (lo := goalLo k) (hi := goalHi k) (by
      intro s hs'
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
      have hs0 := hsafe s hsH
      have hcoarse := abs_le.mp (sharp_bound L R (arm_bounds k).2 H hbox s hsH
        (.inr (.inl 0)))
      rw [preact_field L R he H (by linarith) hsH (hu s hs')] at hcoarse ⊢
      fin_cases k
      · exact ⟨by simpa [goalLo] using hcoarse.1, hs0.2.2.2.1.le⟩
      · exact ⟨hs0.2.2.2.2.1.le, by simpa [goalHi] using hcoarse.2⟩)
  rw [sharp_initial L R he] at hbnd
  simpa [mindActivity, initial] using hbnd

end
end MindFormal.A640ImaginedGoal
