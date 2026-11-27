import MindFormal.Example.A640ImaginedGoal.Enclosure
import MindFormal.Tools.A640ImaginedGoal.Window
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
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

def actualSlope {L : r.Regulator} {ω : Ω}
    (R : SharpRealization (complete L) () ω) (t : ℝ) : ℝ :=
  outputScore (assembledDrift R.path.data (R.path.input t) (R.path.pulse t) (R.path.state t)) 1

theorem score_integrable (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (actualSlope R) volume 0 t := by
  exact (R.path.drift_integrable (.inr (.inl 1)) le_rfl ht).add
    (((R.path.drift_integrable (.inr (.inr (.inl (1, 0, ())))) le_rfl ht).sub
      (R.path.drift_integrable (.inr (.inr (.inl (1, 1, ())))) le_rfl ht)).div_const 10)

theorem score_noise (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) {H : ℝ≥0} {b : ℝ}
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    |outputScore (R.path.driver t.toNNReal) 1| ≤ 6 / 5 * b := by
  have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hx := hn (.inr (.inl 1)) _ htH
  have hv := hn (.inr (.inr (.inl (1, 0, ())))) _ htH
  have hw := hn (.inr (.inr (.inl (1, 1, ())))) _ htH
  change |R.path.driver t.toNNReal (.inr (.inl 1)) +
    (R.path.driver t.toNNReal (.inr (.inr (.inl (1, 0, ())))) -
      R.path.driver t.toNNReal (.inr (.inr (.inl (1, 1, ()))))) / 10| ≤ _
  have hh := abs_add_le (R.path.driver t.toNNReal (.inr (.inl 1)))
    ((R.path.driver t.toNNReal (.inr (.inr (.inl (1, 0, ())))) -
      R.path.driver t.toNNReal (.inr (.inr (.inl (1, 1, ()))))) / 10)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hh
  linarith [abs_sub (R.path.driver t.toNNReal (.inr (.inr (.inl (1, 0, ())))))
    (R.path.driver t.toNNReal (.inr (.inr (.inl (1, 1, ())))))]

theorem score_increment (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (he : r.path () 0 ω = initial access h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    outputScore (R.path.state t) 1 - outputScore (R.path.state 0) 1 =
      (∫ s in (0 : ℝ)..t, actualSlope R s) + outputScore (R.path.driver t.toNNReal) 1 := by
  have hx := source_increment L R hs3 he H hH b hb1 hbox hn ht (.inr (.inl 1))
  have hv := source_increment L R hs3 he H hH b hb1 hbox hn ht
    (.inr (.inr (.inl (1, 0, ()))))
  have hw := source_increment L R hs3 he H hH b hb1 hbox hn ht
    (.inr (.inr (.inl (1, 1, ()))))
  have hix := R.path.drift_integrable (.inr (.inl 1)) le_rfl ht.1
  have hiv := R.path.drift_integrable (.inr (.inr (.inl (1, 0, ())))) le_rfl ht.1
  have hiw := R.path.drift_integrable (.inr (.inr (.inl (1, 1, ())))) le_rfl ht.1
  unfold actualSlope outputScore mindActivity mindValue
  rw [intervalIntegral.integral_add hix ((hiv.sub hiw).div_const 10),
    intervalIntegral.integral_div, intervalIntegral.integral_sub hiv hiw]
  linarith

theorem score_between (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (he : r.path () 0 ω = initial access h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t lo hi : ℝ} (ht : t ∈ Icc 0 (H : ℝ))
    (hslope : ∀ s ∈ Ioo 0 t, lo ≤ actualSlope R s ∧ actualSlope R s ≤ hi) :
    outputScore (R.path.state 0) 1 + lo * t - 6 / 5 * b ≤ outputScore (R.path.state t) 1 ∧
      outputScore (R.path.state t) 1 ≤ outputScore (R.path.state 0) 1 + hi * t + 6 / 5 * b := by
  have hi := integral_between ht.1 (score_integrable L R ht.1) hslope
  have hn' := abs_le.mp (score_noise L R hn ht)
  have heq := score_increment L R hs3 he H hH b hb1 hbox hn ht
  constructor <;> linarith [hi.1, hi.2, hn'.1, hn'.2]

theorem coordinate_between (L : r.Regulator) {ω : Ω}
    (R : SharpRealization (complete L) () ω) (hs3 : strength ≤ 3)
    (he : r.path () 0 ω = initial access h)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 10000) (b : ℝ) (hb1 : b ≤ 1 / 10000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b)
    {t lo hi : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (c : Coord)
    (hslope : ∀ s ∈ Ioo 0 t, lo ≤
        assembledDrift R.path.data (R.path.input s) (R.path.pulse s) (R.path.state s) c ∧
      assembledDrift R.path.data (R.path.input s) (R.path.pulse s) (R.path.state s) c ≤ hi) :
    R.path.state 0 c + lo * t - b ≤ R.path.state t c ∧
      R.path.state t c ≤ R.path.state 0 c + hi * t + b := by
  have hi := integral_between ht.1 (R.path.drift_integrable c le_rfl ht.1) hslope
  have hn' := abs_le.mp (hn c t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2))
  have heq := source_increment L R hs3 he H hH b hb1 hbox hn ht c
  constructor <;> linarith [hi.1, hi.2, hn'.1, hn'.2]

end
end MindFormal.A640ImaginedGoal
