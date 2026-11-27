import MindFormal.Example.A640ImaginedGoal.Parameters
import MindFormal.Example.A640ImaginedGoal.Neighborhood
import MindFormal.Run.A640ImaginedGoal.Interior
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

theorem choose_window {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 20000 ∧ 402 * h < δ := by
  refine ⟨min (1 / 40000) (δ / 1000), lt_min (by norm_num) (by positivity), ?_, ?_⟩
  · exact (min_le_left _ _).trans (by norm_num)
  · have hm := min_le_right (1 / 40000 : ℝ) (δ / 1000)
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

theorem sharp_initial (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (he : r.path () 0 ω = initial access h) :
    R.path.state 0 = initial access h := by
  rw [R.state, Real.toNNReal_zero]
  exact he

theorem sharp_field (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (t : ℝ) :
    assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t) =
      field access strength (R.path.input t) (R.path.pulse t) (R.path.state t) := by
  rw [R.data]
  exact field_eq access ε strength h _ _ _ (R.path.physical t)

theorem sharp_bound (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (H : ℝ≥0) (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box) :
    ∀ t ∈ Icc 0 (H : ℝ), ∀ c,
      |assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t) c| ≤ 200 := by
  intro t ht c
  rw [sharp_field L R t]
  have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
  apply complete_field_bound access hs.le hs3 _ (R.path.pulse_mem t)
    (by rw [R.state]; exact hbox _ htH) c
  intro i
  rw [R.input]
  change 0 ≤ returned access _ i ∧ returned access _ i ≤ 1
  exact returned_bounds access _ i

theorem initial_interior {access : Bool} {h H b : ℝ} (hh1 : h ≤ 1)
    (hH : H ≤ 1 / 10000) (hb : b ≤ 1 / 10000) (i : Fin 3) :
    200 * H + b < mindActivity (initial access h) i := by
  cases access <;> fin_cases i <;> norm_num [mindActivity, initial] <;> linarith

theorem source_tube (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (he : r.path () 0 ω = initial access h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb : 0 ≤ b)
    (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    ‖R.path.state t - initial access 0‖ ≤ 200 * (H : ℝ) + b + h / 100 := by
  have hstart (i : Fin 3) : 200 * (H : ℝ) + b < mindActivity (R.path.state 0) i := by
    rw [sharp_initial L R he]
    exact initial_interior hh1 hH hb1 i
  have htube := sharp_interior_tube R.path H.coe_nonneg (by norm_num) hb
    (sharp_bound L R hs3 H hbox)
    (fun c s hs ↦ hn c s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) hstart ht
  rw [sharp_initial L R he] at htube
  have hinit := initial_change access h
  rw [abs_of_pos hh] at hinit
  calc
    _ = ‖(R.path.state t - initial access h) + (initial access h - initial access 0)‖ := by
      congr 1
      abel
    _ ≤ ‖R.path.state t - initial access h‖ + ‖initial access h - initial access 0‖ :=
      norm_add_le _ _
    _ ≤ _ := add_le_add htube hinit

theorem source_increment (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (he : r.path () 0 ω = initial access h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ)
    (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (c : Coord) :
    R.path.state t c - R.path.state 0 c =
      (∫ s in (0 : ℝ)..t,
        assembledDrift R.path.data (R.path.input s) (R.path.pulse s) (R.path.state s) c) +
      R.path.driver t.toNNReal c := by
  apply sharp_interior_increment R.path (by norm_num) (sharp_bound L R hs3 H hbox)
    (fun c s hs ↦ hn c s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) _ ht c
  intro i
  rw [sharp_initial L R he]
  exact initial_interior hh1 hH hb1 i

end
end MindFormal.A640ImaginedGoal
