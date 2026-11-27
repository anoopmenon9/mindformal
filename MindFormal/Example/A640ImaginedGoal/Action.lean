import MindFormal.Example.A640ImaginedGoal.ActionPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The first-act proof stops the common-input calculation at the actual
first native act. The continuing world then supplies the sensed consequence. -/
namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {ε h : ℝ} {hε : 0 < ε} {hh : 0 < h} {hh1 : h ≤ 1}

theorem weak_native_act
    {r : Native false hε (arm_bounds 0).1 hh hh1 hB}
    (L : r.Regulator) {ω : Ω} (R : SharpRealization (complete L) () ω)
    (he : r.path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) = h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ h / 10000)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), ActionSafe (R.path.state t)) :
    ∃ a ∈ Ioo (h / 3) (2 * h / 3),
      ((complete L).observed.nativeSearch H ω () false 0).event = some (a, 1) := by
  have hH' : (H : ℝ) ≤ 1 / 10000 := by linarith
  have hb : h / 10000 ≤ 1 / 10000 := by linarith
  have hU : 3 * h / 5 ∈ Icc 0 (H : ℝ) := by constructor <;> linarith
  let S := (complete L).observed.nativeSearch H ω () false 0
  have positive (hu : ∀ s ∈ Ioo 0 (3 * h / 5),
      (complete L).observed.input s.toNNReal ω () = before false) :
      3 / 20 + h / 30 < outputScore (R.path.state (3 * h / 5)) 1 := by
    have hbnd := preact_scores (k := 0) L R he H hH' (h / 10000) hb hbox hn hsafe hU hu
    norm_num [scoreLo] at hbnd
    linarith [hbnd.1]
  cases ha : S.event with
  | none =>
    have hu : ∀ s ∈ Ioo 0 (3 * h / 5),
        (complete L).observed.input s.toNNReal ω () = before false := by
      intro s hs
      exact input_without_action L H ω ha
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans hU.2))
    have hneg := S.deferred ha (3 * h / 5) ⟨by rw [initial_release]; exact hU.1, hU.2⟩ 1
    rw [native_action_guard L H ω R hU] at hneg
    norm_num [outputIndex, actualOutput] at hneg
    exact False.elim (by linarith [positive hu])
  | some p =>
    rcases p with ⟨a, i⟩
    have hi : i = 1 := by simpa [outputIndex] using action_label L H ω 0 a i ha
    subst i
    have hat := S.attained a 1 ha
    rw [initial_release] at hat
    have ht : a ∈ Icc 0 (H : ℝ) := ⟨hat.1, hat.2.1⟩
    have hu (t : ℝ) (hta : t ≤ a) : ∀ s ∈ Ioo 0 t,
        (complete L).observed.input s.toNNReal ω () = before false := by
      intro s hs
      apply input_before_action L H ω ha
        (Real.toNNReal_le_iff_le_coe.mpr ((hs.2.le.trans hta).trans ht.2))
      rw [Real.toNNReal_of_nonneg hs.1.le]
      exact hs.2.le.trans hta
    have hqual := hat.2.2
    rw [native_action_guard L H ω R ht] at hqual
    norm_num [outputIndex, actualOutput] at hqual
    have hbnd := preact_scores (k := 0) L R he H hH' (h / 10000) hb hbox hn hsafe ht (hu a le_rfl)
    norm_num [scoreHi] at hbnd
    have hl : h / 3 < a := by
      by_contra h
      have hle := not_lt.mp h
      linarith [hbnd.2]
    have hupper : a ≤ 3 * h / 5 := by
      by_contra hcontra
      have hlt := lt_of_not_ge hcontra
      have hneg := S.earliest a 1 ha (3 * h / 5)
        (by rw [initial_release]; exact hU.1) hlt 1
      rw [native_action_guard L H ω R hU] at hneg
      norm_num [outputIndex, actualOutput] at hneg
      exact (not_lt_of_ge (by linarith [positive (hu _ hlt.le)])) hneg
    exact ⟨a, ⟨hl, by linarith⟩, rfl⟩

theorem strong_native_quiet
    {r : Native false hε (arm_bounds 1).1 hh hh1 hB}
    (L : r.Regulator) {ω : Ω} (R : SharpRealization (complete L) () ω)
    (he : r.path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) = h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ t ≤ H, (complete L).observed.path () t ω ∈ box)
    (hn : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ h / 10000)
    (hsafe : ∀ t ∈ Icc 0 (H : ℝ), ActionSafe (R.path.state t)) :
    ((complete L).observed.nativeSearch H ω () false 0).event = none := by
  have hH' : (H : ℝ) ≤ 1 / 10000 := by linarith
  have hb : h / 10000 ≤ 1 / 10000 := by linarith
  let S := (complete L).observed.nativeSearch H ω () false 0
  cases ha : S.event with
  | none => rfl
  | some p =>
    rcases p with ⟨a, i⟩
    have hi : i = 1 := by simpa [outputIndex] using action_label L H ω 0 a i ha
    subst i
    have hat := S.attained a 1 ha
    rw [initial_release] at hat
    have ht : a ∈ Icc 0 (H : ℝ) := ⟨hat.1, hat.2.1⟩
    have hu : ∀ s ∈ Ioo 0 a, (complete L).observed.input s.toNNReal ω () = before false := by
      intro s hs
      apply input_before_action L H ω ha
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans ht.2))
      rw [Real.toNNReal_of_nonneg hs.1.le]
      exact hs.2.le
    have hbnd := preact_scores (k := 1) L R he H hH' (h / 10000) hb hbox hn hsafe ht hu
    norm_num [scoreHi] at hbnd
    have hqual := hat.2.2
    rw [native_action_guard L H ω R ht] at hqual
    norm_num [outputIndex, actualOutput] at hqual
    exact False.elim (by linarith [hbnd.2])

theorem brighter_before_act
    (r : (k : Fin 2) → Native false hε (arm_bounds k).1 hh hh1 hB)
    (L : (k : Fin 2) → (r k).Regulator) {ω : Ω}
    (R : (k : Fin 2) → SharpRealization (complete (L k)) () ω)
    (he : ∀ k, (r k).path () 0 ω = initial false h)
    (H : ℝ≥0) (hH : (H : ℝ) = h) (hsmall : h ≤ 1 / 20000)
    (hbox : ∀ k t, t ≤ H → (complete (L k)).observed.path () t ω ∈ box)
    (hn : ∀ k c (t : ℝ≥0), t ≤ H → |(R k).path.driver t c| ≤ h / 10000)
    (hsafe : ∀ k t, t ∈ Icc 0 (H : ℝ) → ActionSafe ((R k).path.state t))
    {a : ℝ} (ha : a < 2 * h / 3)
    (hact : ((complete (L 0)).observed.nativeSearch H ω () false 0).event = some (a, 1))
    (hquiet : ((complete (L 1)).observed.nativeSearch H ω () false 0).event = none)
    {t : ℝ} (ht : h / 3 ≤ t) (hta : t ≤ a) :
    mindActivity ((R 0).path.state t) 0 < mindActivity ((R 1).path.state t) 0 := by
  have hH' : (H : ℝ) ≤ 1 / 10000 := by linarith
  have hb : h / 10000 ≤ 1 / 10000 := by linarith
  have htH : t ∈ Icc 0 (H : ℝ) := by constructor <;> linarith
  have hl := preact_goals (k := 0) (L 0) (R 0) (he 0) H hH' (h / 10000) hb
    (hbox 0) (hn 0) (hsafe 0) htH (by
      intro s hs
      apply input_before_action (L 0) H ω hact
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans htH.2))
      rw [Real.toNNReal_of_nonneg hs.1.le]
      change s ≤ a
      linarith [hs.2])
  have hh' := preact_goals (k := 1) (L 1) (R 1) (he 1) H hH' (h / 10000) hb
    (hbox 1) (hn 1) (hsafe 1) htH (by
      intro s hs
      exact input_without_action (L 1) H ω hquiet
        (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans htH.2)))
  norm_num [goalHi] at hl
  norm_num [goalLo] at hh'
  linarith [hl.2, hh'.1]

end
end MindFormal.A640ImaginedGoal
